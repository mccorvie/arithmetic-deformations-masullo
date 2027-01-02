module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredRegularLift
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison

/-!
# Restriction of the Taylor comparison on a stabilized chart

Paper: Complete, I.3.5.3.1, p. 102. The map to the small nerve is the
inclusion of the labels followed by the regular finite comparison.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Stabilized

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze
open Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange Scholze.ToricNerve
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local instance stabilizedValuationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance stabilizedValuationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
variable {E : smoothZ.FullSubcategory} {F : VerySmallFrame E.obj} (D : Stabilized F)

local notation "U" => presentation F
local notation "φ" => JacksonLog.fibre E
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "fib" => finitePeriodComparison p c.C c.ε D.q c.roots

theorem labelled_hom :
    (labelledComparison c D.q E φ).hom =
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        (((totalDerivedExtensionScalars.{0,0,0} PB).functor ⋙
          derivedCompletionFunctor W J).map (liftIso U E φ).inv ≫
        ((totalDerivedExtensionScalars.{0,0,0} PB).functor ⋙
          derivedCompletionFunctor W J).map ((Qh).map (normalizeMap D.inclusion)) ≫
          (fib).hom) := by
  refine (congrArg (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
    (commonPeriodComparison_hom p c.C c.ε D.q c.roots E φ)).trans ?_
  rw [D.inv_factor, ((totalDerivedExtensionScalars.{0,0,0} PB).functor ⋙ derivedCompletionFunctor W J).map_comp,
    Category.assoc]
  rfl

/-- Restriction of the global comparison along the stabilized small nerve. -/
theorem restriction :
    (taylorQ c).hom.app E ≫
      @smallRes _ _ (.period c) E (present c D.q E φ) (periodEnvelopes c D.q E φ) =
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        (((totalDerivedExtensionScalars.{0,0,0} PB).functor ⋙
          derivedCompletionFunctor W J).map (liftIso U E φ).inv ≫
        ((totalDerivedExtensionScalars.{0,0,0} PB).functor ⋙
          derivedCompletionFunctor W J).map ((Qh).map (normalizeMap D.inclusion)) ≫
          (fib).hom) ≫
          (periodLabelledN c D.q E φ).hom := by
  rw [← D.labelled_hom c]
  exact taylorQ_restrict_period c D.basis

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Stabilized
