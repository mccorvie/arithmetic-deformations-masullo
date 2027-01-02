module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Units

/-!
# Projection and site restriction

Paper: Complete I.3.5.3.1, p. 102. Restrict the global Taylor comparison
to the regular presentation and then project. The result after the
finite-stage inclusion is the specific extension of the algebra unit.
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

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)

open DirectComparison.Starred.Frame
open scoped Classical
variable {A A₂ : smoothZ.FullSubcategory} (F : VerySmallFrame A.obj) (G : VerySmallFrame A₂.obj)
local notation "φ(" A ")" => JacksonLog.fibre A
local notation "q(" F ")" => Stabilized.q (padded F)

open Masullo.Foundations.ChartSite NormalizedLimit PeriodChart Opposite TauCeti
open BlockEvaluation Principal
attribute [local instance] blockEvalNonunit blockEvalComplete
  SplitEnvelope.frameEnvelopes periodEnvelopes

local notation "b₀" => QBase.period c
local notation "P(" F ")" => framePolynomial b₀ F
local notation "Q(" F "," A ")" => present c q(F) A φ(A)
local notation "X(" F "," A ")" => smallNerve b₀ A P(F)

local notation "I₀(" F "," A ")" => periodBlockNerveIso c q(F) A φ(A)
theorem restriction_factor :
    (taylorQ c).hom.app A ≫ smallRes b₀ A P(F) ≫ (normalizationLimit X(F,A)).inv =
      (labelledComparison c q(F) A φ(A)).hom ≫ liftNormalizedMap (toFrame c F) := by
  have h : (taylorQ c).hom.app A ≫ smallRes b₀ A Q(F,A) =
      (labelledComparison c q(F) A φ(A)).hom ≫ (periodLabelledN c q(F) A φ(A)).hom :=
    taylorQ_restrict_period c (padded F).basis
  refine (cancel_mono (normalizationLimit X(F,A)).hom).mp ?_
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← project_res c F, ← Category.assoc, h, periodLabelledN_hom,
    Category.assoc, Category.assoc, ← normalizationLimit_natural, Category.assoc,
    ← Category.assoc (liftNormalizedMap (I₀(F,A)).hom)]
  exact congrArg (fun k => (labelledComparison c q(F) A φ(A)).hom ≫
    k ≫ (normalizationLimit X(F,A)).hom)
    ((liftNormalizedFunctor W).map_comp (I₀(F,A)).hom (project c F)).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
