module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralBase

/-!
# Formal étale pullback and its projection on models
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

/-- Postcompose a model over the source of a formal morphism with the morphism. -/
@[expose] def modelsOver : AsSmall.{u+1} (Over Y) ⥤ AsSmall.{u+1} (Over X) where
  obj Z := ULift.up (Over.mk ((forgetBase a).map (ULift.down Z).hom ≫ g))
  map f := ULift.up (Over.homMk ((forgetBase a).map f.down.left)
    (by erw [← assoc, ← CategoryTheory.Functor.map_comp, Over.w f.down]; rfl))
  map_id _ := ULift.ext (Over.OverMorphism.ext rfl)
  map_comp _ _ := ULift.ext (Over.OverMorphism.ext rfl)

variable (V : FormalEt X)

/-- Transition of the levelwise pullbacks of a formal étale chart. -/
@[expose] def chartStep (n : ℕ) :
    pullback (V.hom.app n) (g.app n) ⟶ pullback (V.hom.app (n+1)) (g.app (n+1)) :=
  pullback.lift (pullback.fst _ _ ≫ V.obj.step n)
    (pullback.snd _ _ ≫ ((forgetBase a).obj Y).step n)
    (by rw [assoc, V.hom.naturality, ← assoc, pullback.condition, assoc, ← g.naturality, assoc])

theorem chart_cartesian (n : ℕ) :
    IsPullback (chartStep a g V n) (pullback.snd _ _) (pullback.snd _ _)
      (((forgetBase a).obj Y).step n) := by
  apply IsPullback.of_right _ (show chartStep a g V n ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ ((forgetBase a).obj Y).step n from pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
  rw [chartStep, pullback.lift_fst, g.naturality]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (V.cartesian n)

/-- Pullback of a formal étale chart over the changed base. -/
@[expose] def changeChart : FormalEt Y where
  obj :=
    { level := fun n => pullback (V.hom.app n) (g.app n)
      proj := fun n => pullback.snd _ _ ≫ Y.proj n
      step := chartStep a g V
      cartesian := fun n => (chart_cartesian a g V n).paste_vert (Y.cartesian n) }
  hom :=
    { app := fun _ => pullback.snd _ _
      «over» := fun _ => rfl
      naturality := fun n => (chart_cartesian a g V n).w }
  etale n := by
    have := V.etale n
    exact inferInstanceAs (Etale (pullback.snd (V.hom.app n) (g.app n)))

@[expose] def chartProjection :
    (forgetBase a).obj (changeChart a g V).obj ⟶ V.obj where
  app _ := pullback.fst _ _
  «over» n := by
    change pullback.fst _ _ ≫ V.obj.proj n = (pullback.snd _ _ ≫ Y.proj n) ≫ baseChangeLevel a n
    erw [← V.hom.over, ← assoc, pullback.condition, assoc, g.over]
    exact (assoc _ _ _).symm
  naturality _ := pullback.lift_fst _ _ _

variable {V} {U Z : FormalEt X}

@[expose] def chartMapLevel (f : U ⟶ V) (n : ℕ) :
    pullback (U.hom.app n) (g.app n) ⟶ pullback (V.hom.app n) (g.app n) :=
  pullback.lift (pullback.fst _ _ ≫ f.left.app n) (pullback.snd _ _)
    (by rw [assoc, show f.left.app n ≫ V.hom.app n = U.hom.app n from
      congrArg (fun l => l.app n) f.w, pullback.condition])

@[reassoc] theorem chartMap_fst (f : U ⟶ V) (n : ℕ) :
    chartMapLevel a g f n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left.app n :=
  pullback.lift_fst _ _ _

@[reassoc] theorem chartMap_snd (f : U ⟶ V) (n : ℕ) :
    chartMapLevel a g f n ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

@[expose] def chartMap (f : U ⟶ V) : changeChart a g U ⟶ changeChart a g V where
  left :=
    { app := chartMapLevel a g f
      «over» := fun n => chartMap_snd_assoc a g f n (Y.proj n)
      naturality := fun n => by
        change chartStep a g U n ≫ _ = _ ≫ chartStep a g V n
        apply pullback.hom_ext
        · rw [assoc, assoc, chartMap_fst, chartStep, chartStep, pullback.lift_fst,
            pullback.lift_fst_assoc, chartMap_fst_assoc, assoc, f.left.naturality]
        · rw [assoc, assoc, chartMap_snd, chartStep, chartStep, pullback.lift_snd,
            pullback.lift_snd, chartMap_snd_assoc] }
  w := PadicFormalTarget.Hom.ext (funext (chartMap_snd a g f))

/-- Base change on the actual formal étale sites. -/
@[expose] def etale : FormalEt X ⥤ FormalEt Y where
  obj := changeChart a g
  map f := chartMap a g f
  map_id V := by
    apply FormalEt.Hom.ext
    apply PadicFormalTarget.Hom.ext
    funext n
    change chartMapLevel a g (𝟙 V) n = 𝟙 _
    apply pullback.hom_ext
    · rw [chartMap_fst, id_comp]
      exact comp_id _
    · rw [chartMap_snd, id_comp]
  map_comp f l := by
    apply FormalEt.Hom.ext
    apply PadicFormalTarget.Hom.ext
    funext n
    change chartMapLevel a g (f ≫ l) n = chartMapLevel a g f n ≫ chartMapLevel a g l n
    apply pullback.hom_ext
    · rw [chartMap_fst, assoc, chartMap_fst, chartMap_fst_assoc]; rfl
    · rw [chartMap_snd, assoc, chartMap_snd, chartMap_snd]

/-- The natural map of models relating pullback of charts to postcomposition. -/
@[expose] def projectCharts :
    etale a g ⋙ formalModel Y ⋙ modelsOver a g ⟶ formalModel X where
  app V := ULift.up (Over.homMk (chartProjection a g V)
    (PadicFormalTarget.Hom.ext (funext fun n => pullback.condition (f := V.hom.app n) (g := g.app n))))
  naturality _ _ f := ULift.ext (Over.OverMorphism.ext
    (PadicFormalTarget.Hom.ext (funext (chartMap_fst a g f))))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
