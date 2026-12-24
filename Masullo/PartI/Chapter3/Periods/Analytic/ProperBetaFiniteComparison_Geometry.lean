module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Composition

/-!
# Transport of finite cohomology across the proper generic fibre isomorphism

The two presentations of a topology and the two chosen terminal objects can
be different. Composition is proved using the cartesian squares of the
actual base change functors.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite ProperBeta
open Masullo.Foundations.PrismaticSite.AnalyticSite AnalyticEtale TauCeti

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive
local notation "Ab₁" => (AddCommGrpCat : Type 2)

private theorem id_ext {B : Type 2} [Category.{1} B] [Abelian B] [HasExt.{2} B]
    {F : B ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (l : F ≅ 𝟭 B) {X Y : B} {n : ℕ} (x : Ext.{2} X Y n) (a : X ⟶ F.obj X)
    (h : a ≫ l.hom.app X = 𝟙 X) :
    (Ext.mk₀ a).comp ((Ext.mapExactFunctor.{2,2} F x).comp
      (Ext.mk₀ (l.hom.app Y)) (add_zero n)) (zero_add n) = x := by
  rw [Ext.mapExactFunctor_comp_mk₀_natTransApp x l.hom, Ext.id_mapExactFunctor,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.mk₀_id_comp]

section
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
  (J : GrothendieckTopology C) {T : C} (t : IsTerminal T)

private theorem id_map (n : ℕ) : siteMap J J (𝟭 C) t t n = 𝟙 _ := by
  let p := (𝟭 C).sheafAdjunctionContinuous Ab₁ J J
  let i := Functor.sheafPushforwardContinuousId Ab₁ J
  let a := constantSheafAdj J Ab₁ t
  have h : sectionsIso J J (𝟭 C) t t =
      Functor.isoWhiskerRight i ((sheafSections J Ab₁).obj (op T)) ≪≫ Functor.leftUnitor _ := by
    refine Iso.ext (NatTrans.ext (funext fun M => ?_))
    change M.obj.map ((t.isTerminalObj (𝟭 C) _).from T).op = 𝟙 _ ≫ 𝟙 _
    erw [show (t.isTerminalObj (𝟭 C) _).from T = 𝟙 T from t.hom_ext _ _,
      op_id, M.obj.map_id, Category.id_comp]
  have e := Adjunction.leftAdjointCompIso_comp_id a p _ i h
  let l := Adjunction.leftAdjointIdIso p i
  have he (A : Ab₁) : (constantIso J J (𝟭 C) t t).hom.app A =
      l.hom.app ((constantSheaf J Ab₁).obj A) := by
    exact (congrArg (fun r => r.hom.app A) e).trans (Category.comp_id _)
  refine NatTrans.ext (funext fun A => AddCommGrpCat.ext fun x => ?_)
  erw [siteMap_apply, he A]
  exact id_ext l x _ ((congrArg (fun b => (constantIso J J (𝟭 C) t t).inv.app
    (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ b) (he _).symm).trans (Iso.inv_hom_id_app _ _))
end

variable {X Y Z : AdicSpace.{0}}
  (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
  (hZ : Z.IsLocallyNoetherianAnalytic)

private def cartIso (f : Y ⟶ X) (R : AnalyticEtale X ⥤ AnalyticEtale Y)
    (p : ∀ U, (toAdic Y).obj (R.obj U) ⟶ (toAdic X).obj U)
    (s : ∀ U, IsPullback (R.obj U).π (p U) f U.π)
    (w : ∀ {U V} (a : U ⟶ V), (toAdic Y).map (R.map a) ≫ p V = p U ≫ (toAdic X).map a) :
    R ≅ baseChange f hY := by
  let e (U : AnalyticEtale X) := (s U).isoIsPullback _ _ (changeSquare f hY U)
  let i (U : AnalyticEtale X) : R.obj U ≅ changeObj f hY U :=
    { hom := homMk (e U).hom ((s U).isoIsPullback_hom_fst _ _ (changeSquare f hY U))
      inv := homMk (e U).inv ((s U).isoIsPullback_inv_fst _ _ (changeSquare f hY U))
      hom_inv_id := by
        apply (toAdic Y).map_injective
        rw [Functor.map_comp, map_homMk, map_homMk, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        apply (toAdic Y).map_injective
        rw [Functor.map_comp, map_homMk, map_homMk, Iso.inv_hom_id, CategoryTheory.Functor.map_id] }
  refine NatIso.ofComponents i ?_
  intro U V a
  apply (toAdic Y).map_injective
  apply (changeSquare f hY V).hom_ext
  · exact (AnalyticEtale.w _).trans (AnalyticEtale.w _).symm
  · have hp (B : AnalyticEtale X) : (toAdic Y).map (i B).hom ≫ proj f hY B = p B :=
      (s B).isoIsPullback_hom_snd _ _ (changeSquare f hY B)
    erw [Functor.map_comp, Functor.map_comp, Category.assoc, hp, w a,
      Category.assoc, baseChange_proj, ← Category.assoc, hp]

private def bcComp (f : Z ⟶ Y) (g : Y ⟶ X) :
    baseChange g hY ⋙ baseChange f hZ ≅ baseChange (f ≫ g) hZ :=
  cartIso hZ _ _ (fun U => proj f hZ (changeObj g hY U) ≫ proj g hY U)
    (fun U => (changeSquare f hZ _).paste_vert (changeSquare g hY U)) (by
      intro U V a
      change (toAdic Z).map ((baseChange f hZ).map ((baseChange g hY).map a)) ≫ _ = _
      erw [baseChange_proj_assoc, Category.assoc, baseChange_proj, Category.assoc]
      rfl)

/-- An analytic site with a specified presentation of its topology. -/
structure Chart (X : AdicSpace.{0}) where
  analytic : X.IsLocallyNoetherianAnalytic
  J : GrothendieckTopology (AnalyticEtale X)
  eq : J = topology X
  T : AnalyticEtale X
  terminal : IsTerminal T

namespace Chart
variable (A : Chart X) (B : Chart Y) (D : Chart Z)

theorem continuous (f : Y ⟶ X) : (baseChange f B.analytic).IsContinuous A.J B.J := by
  rw [A.eq, B.eq]
  exact baseChange_continuous f A.analytic B.analytic

/-- The cohomological pullback for the given presentations. -/
@[expose] def pull (f : Y ⟶ X) (n : ℕ) : siteH A.J n ⟶ siteH B.J n :=
  have := finiteLimits A.analytic
  have := A.continuous B f
  have := baseChange_preservesFiniteLimits f A.analytic B.analytic
  siteMap A.J B.J (baseChange f B.analytic) A.terminal B.terminal n

theorem comp (f : Z ⟶ Y) (g : Y ⟶ X) (n : ℕ) :
    A.pull B g n ≫ B.pull D f n = A.pull D (f ≫ g) n := by
  have := finiteLimits A.analytic
  have := finiteLimits B.analytic
  have := A.continuous B g
  have := B.continuous D f
  have := A.continuous D (f ≫ g)
  have := baseChange_preservesFiniteLimits g A.analytic B.analytic
  have := baseChange_preservesFiniteLimits f B.analytic D.analytic
  have := baseChange_preservesFiniteLimits (f ≫ g) A.analytic D.analytic
  exact (siteMap_comp A.J B.J D.J (bcComp B.analytic D.analytic f g)
    A.terminal B.terminal D.terminal n).symm

theorem identity (n : ℕ) : A.pull A (𝟙 X) n = 𝟙 _ := by
  have := finiteLimits A.analytic
  have := A.continuous A (𝟙 X)
  have := baseChange_preservesFiniteLimits (𝟙 X) A.analytic A.analytic
  let i := cartIso A.analytic (𝟙 X) (𝟭 _) (fun U => 𝟙 _)
    (fun U => IsPullback.id_vert U.π) (by intro U V a; simp)
  exact (siteMap_comp A.J A.J A.J ((Functor.leftUnitor (𝟭 _)).trans i)
    A.terminal A.terminal A.terminal n).trans (by rw [id_map, Category.id_comp])

/-- The map to the second chart is pullback by the inverse isomorphism. -/
@[expose] def transport (e : X ≅ Y) (n : ℕ) : siteH A.J n ≅ siteH B.J n where
  hom := A.pull B e.inv n
  inv := B.pull A e.hom n
  hom_inv_id := by rw [comp, e.hom_inv_id, identity]
  inv_hom_id := by rw [comp, e.inv_hom_id, identity]

end Chart
end Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage
