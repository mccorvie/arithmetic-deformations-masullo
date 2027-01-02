module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRegularChange_Envelopes

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly

/-!
# Comparison at regularly lifted frames

Paper: Complete I.3.5.3.1–2, pp. 102–104. All three envelope families for a change of charts are constructed. The chosen lift never needs to respect a change of charts.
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

/-- The integral comparison for a chart carrying a regular lift of the frame.
On an empty completed chart take the unique map. -/
@[expose] def regularToFormal (L : FrameLiftData F) :
    (qSections B).obj E ⟶ formalSections c (D) :=
  if hE : Nontrivial ((qTarget B).obj E) then
    toFormal c F ⊥ (d := regularEnvelopes c F L)
  else
    letI := not_nontrivial_iff_subsingleton.mp hE
    (FixedAssembly.zeroComparison c E (D)).hom

theorem regularToFormal_eq [Nontrivial ((qTarget (.period c)).obj E)]
    (L : FrameLiftData F) (s : Set.Ici (F.completedUnits (.period c))) :
    regularToFormal c F L = toFormal c F s (d := regularEnvelopes c F L) := by
  unfold regularToFormal
  erw [dif_pos (inferInstance : Nontrivial ((qTarget B).obj E))]
  exact toFormal_independent c F ⊥ s (d := regularEnvelopes c F L)

theorem regularToFormal_change [Nontrivial ((qTarget (.period c)).obj E)]
    [Nontrivial ((qTarget (.period c)).obj E')] (L : FrameLiftData F) (L' : FrameLiftData G) :
    (qSections B).map f ≫ regularToFormal c G L' = regularToFormal c F L ≫ basePull := by
  letI := regularEnvelopes c F L
  letI := regularEnvelopes c G L'
  letI := jointEnvelopes c f F G L'
  rw [regularToFormal_eq c F L ⊥, regularToFormal_eq c G L' ⊥]
  exact toFormal_joint c f F G ⊥ ⊥

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
