module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Stage
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Site

/-!
# The named completed comparison on the atlas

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

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open DirectComparison.Starred.Frame
open scoped Classical
variable {A A₂ : smoothZ.FullSubcategory} (F : VerySmallFrame A.obj) (G : VerySmallFrame A₂.obj)
local notation "q(" F ")" => Stabilized.q (padded F)

open Masullo.Foundations.ChartSite NormalizedLimit PeriodChart Opposite TauCeti
open BlockEvaluation Principal
attribute [local instance] blockEvalNonunit blockEvalComplete
  SplitEnvelope.frameEnvelopes periodEnvelopes

local notation "b₀" => QBase.period c
local notation "P(" F ")" => framePolynomial b₀ F
local notation "X(" F "," A ")" => smallNerve b₀ A P(F)

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "Ext" => extension c
local notation "C₀" => derivedCompletionFunctor W J
local notation "T₀" => (Qh ⋙ Ext ⋙ C₀ ⋙ L)

local notation "ι(" F "," A ")" => colimit.ι (Affine.stages A) (generators F)
/-- The particular module comparison reads off the semilinear algebra map
on the completion unit in every normalization degree. -/
theorem frame_onUnit :
    ReadsUnit c (frameUnit c F) ((T₀).map (normalizeMap ι(F,A)) ≫
      (taylorQ c).hom.app A ≫ smallRes b₀ A P(F) ≫ (normalizationLimit X(F,A)).inv) := by
  erw [restriction_factor c F, ← Category.assoc, labelled_factor c F]
  exact ReadsUnit.post c (ReadsUnit.pre c (finite_onUnit c q(F)) (enlarge F)) (toFrame c F)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
