module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Complete
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# Recognition on the actual unit

Paper: Complete I.3.5.3.1, p. 102. The generators determine the
adjoint map on normalized cochains. Derived completion is a reflection,
and passage to the universe of the site is fully faithful.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "R₀" => restrictAlgebras B

open Masullo.Foundations.ChartSite NormalizedLimit BlockEvaluation
attribute [local instance] blockEvalNonunit blockEvalComplete

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "Ext" => extension c
local notation "C₀" => derivedCompletionFunctor W J
local notation "N(" X ")" => Affine.normalize X
local notation "T₀" => (Qh ⋙ Ext ⋙ C₀ ⋙ L)

section

private theorem by_generators {R D : Type} [CommRing R] [CommRing D] (f : R →+* D)
    {X : ModuleCat.{0} R} {Y : ModuleCat.{0} D}
    {v w : (ModuleCat.extendScalars f).obj X ⟶ Y}
    (h : ∀ x : X, v.hom (((ModuleCat.extendRestrictScalarsAdj f).unit.app X).hom x) =
      w.hom (((ModuleCat.extendRestrictScalarsAdj f).unit.app X).hom x)) : v = w := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

private theorem cancellation {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (hf : F.FullyFaithful) {X Y : C} (u : X ⟶ Y)
    (hu : Function.Injective (fun a : Y ⟶ Y => u ≫ a)) {Z : D}
    (v w : F.obj Y ⟶ Z) (hv : IsIso v) (h : F.map u ≫ v = F.map u ≫ w) : v = w := by
  let l := hf.preimage (w ≫ inv v)
  have hl : 𝟙 Y = l := by
    apply hu
    apply hf.map_injective
    dsimp only [l]
    rw [Category.comp_id, F.map_comp, hf.map_preimage, ← Category.assoc, ← h,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (inv v)).mp
  exact (IsIso.hom_inv_id v).trans ((F.map_id _).symm.trans
    ((congrArg F.map hl).trans (hf.map_preimage _)))

/-- Cancellation against the raised completion unit with one invertible comparison. -/
theorem completion_cancel (R : Type) [CommRing R] {n : ℕ} (b : Fin n → R)
    (X : DerivedCategory (ModuleCat.{0} R)) {Z : DerivedCategory (ModuleCat.{1} R)}
    (v w : (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj
      ((derivedCompletionFunctor R b).obj X) ⟶ Z) (hv : IsIso v)
    (h : (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map
        ((derivedCompletionUnit R b).app X) ≫ v =
      (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map
        ((derivedCompletionUnit R b).app X) ≫ w) : v = w := by
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection R b
  exact cancellation _ (Masullo.ADIV.SmallModel.raiseFullyFaithful R)
    ((derivedCompletionUnit R b).app X) (he X _ (hc X)).injective v w hv h

end

/-- Any adjoint comparison on the same generators is the prescribed
one. Only one of the two maps is assumed to be invertible. -/
theorem ReadsUnit.unique {X : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    {Y : SimplexCategory ⥤ CommAlgCat.{0} W} {u : X ⟶ Y ⋙ R₀}
    {d e : (T₀).obj N(X) ⟶ liftNormalized Y}
    (a : ReadsUnit c u d) (b : ReadsUnit c u e) (h : IsIso d) : d = e := by
  obtain ⟨v, hv, he⟩ := a
  obtain ⟨w, hw, hf⟩ := b
  have vw : v = w := by
    ext n : 1
    exact by_generators B (X := (Affine.normalize X).X n)
      (Y := (normComplex (levelModules Y)).X n)
      (fun x => Subtype.ext ((hv n x).trans (hw n x).symm))
  subst w
  exact completion_cancel W J ((Ext).obj ((Qh).obj N(X))) d e h (he.trans hf.symm)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
