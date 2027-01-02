module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Unpadded
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Arbitrary

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly

/-!
# The integral map on every very small frame

Paper: Complete I.3.5.3.1–2, pp. 102–104. All three envelope families for a change of charts are constructed. No regular lift or envelope hypothesis is needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped Classical

open CategoryTheory Masullo.Complete.EInfinity.BEPeriods
open TauCeti EnlargedKummer IntegralQPeriod
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
local notation "B" => QBase.period c

open DirectComparison GlobalComparison PullbackClosure FormalLeg.PushComposition
attribute [local instance] IntegralQPeriod.modelNonunit
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "basePull" => formalSections_pullback c (D') (D)
  (smoothModelMap c f) (smoothModelMap_over c f)

open SplitEnvelope

/-- The integral comparison for an arbitrary frame.
On an empty completed chart take the unique map. -/
@[expose] def chartMap :
    (qSections B).obj E ⟶ formalSections c (D) :=
  if hE : Nontrivial ((qTarget B).obj E) then
    toFormal c F ⊥ (d := frameEnvelopes c F)
  else
    letI := not_nontrivial_iff_subsingleton.mp hE
    (FixedAssembly.zeroComparison c E (D)).hom

theorem chartMap_eq [Nontrivial ((qTarget (.period c)).obj E)]
    (s : Set.Ici (F.completedUnits (.period c))) :
    chartMap c F = toFormal c F s (d := frameEnvelopes c F) := by
  unfold chartMap
  erw [dif_pos (inferInstance : Nontrivial ((qTarget B).obj E))]
  exact toFormal_independent c F ⊥ s (d := frameEnvelopes c F)

theorem chartMap_change [Nontrivial ((qTarget (.period c)).obj E)]
    [Nontrivial ((qTarget (.period c)).obj E')] :
    (qSections B).map f ≫ chartMap c G = chartMap c F ≫ basePull := by
  letI := frameEnvelopes c F
  letI := frameEnvelopes c G
  letI := frameEnvelopes c (jointFrame f F G)
  rw [chartMap_eq c F ⊥, chartMap_eq c G ⊥]
  exact toFormal_joint c f F G ⊥ ⊥

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
