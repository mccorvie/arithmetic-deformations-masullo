module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeEt
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeModel
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeLocal

/-!
# Lifting punctured arc covers across a formal morphism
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

variable {A B : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal)}
local notation:max "mP" D:arg => Functor.obj (models P) (op D)
local notation:max "mQ" D:arg => Functor.obj (models Q) (op D)
local notation:max "pMap" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
local notation:max "qMap" f:arg => CategoryTheory.Functor.map (models Q) (Quiver.Hom.op f)

section Factor

private theorem sieve_factor {Z D E : AsSmall.{u+1} (Over X)} {W : Sieve Z} {f : E ⟶ Z}
    (hf : W f) (l : D ⟶ Z) (k : (ULift.down D).left ⟶ (ULift.down E).left)
    (h : k ≫ f.down.left = l.down.left) : W l := by
  have hw : k ≫ (ULift.down E).hom = (ULift.down D).hom := by
    rw [← Over.w f.down, ← assoc, h, Over.w l.down]
  let i : D ⟶ E := ULift.up (Over.homMk k hw)
  have e : i ≫ f = l := ULift.ext (Over.OverMorphism.ext h)
  rw [← e]
  exact W.downward_closed hf i

private theorem commutes {D : CommAlgCat.{u} R} (f : restrictAlg a A ⟶ D)
    (l : D ⟶ restrictAlg a (extendAlg a f)) (e : f ≫ l = restrictMap a (extendMap a f))
    {Z : PadicFormalTarget Q} (t : mQ A ⟶ Z) :
    ((affineIso a (extendAlg a f)).hom ≫ pMap l) ≫ pMap f ≫
        (affineIso a A).inv ≫ (forgetBase a).map t =
      (forgetBase a).map (qMap (extendMap a f) ≫ t) := by
  rw [assoc, ← assoc (pMap l), ← (models P).map_comp, ← op_comp, e, ← assoc,
    ← affineIso_natural, assoc, Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_comp]

end Factor

/-- A finite family refining an affine test acquires the changed algebra
structure from that test. This lifts covers, including the empty family. -/
theorem models_cocontinuous :
    (modelsOver a g).IsCocontinuous (nearbyArc Y) (nearbyArc X) where
  cover_lift {U W} h := by
    rw [mem_nearbyArc_iff] at h ⊢
    intro A ha t
    obtain ⟨ι, hi, D, hd, f, hf, hj⟩ :=
      h (restrictAlg a A) ha ((affineIso a A).inv ≫ (forgetBase a).map t)
    refine ⟨ι, hi, fun i => extendAlg a (f i), hd, fun i => extendMap a (f i), ?_, ?_⟩
    · intro i
      obtain ⟨l, e⟩ := restrict_extend a (f i)
      exact sieve_factor (hf i) ((modelsOver a g).map
        (overArrow Y (qMap (extendMap a (f i)) ≫ t))) ((affineIso a _).hom ≫ pMap l)
          (commutes a (f i) l e t)
    · rw [jointlyLifts_iff] at hj ⊢
      exact hj

open DerivedCategory NearbyCriterion NearbyCoverage
attribute [local instance] HasDerivedCategory.standard

/-- Restriction along the change of models preserves punctured arc equivalences. -/
theorem arc_local {U V : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})}
    (f : U ⟶ V) (h : IsIso ((arcSections X).map f)) :
    IsIso ((arcSections Y).map ((restrictPresheaf (modelsOver a g)).mapDerivedCategory.map f)) := by
  have := models_cocontinuous a g
  exact (arcSections_isIso_iff Y _).mpr (local_derived _ _ ((arcSections_isIso_iff X _).mp h))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
