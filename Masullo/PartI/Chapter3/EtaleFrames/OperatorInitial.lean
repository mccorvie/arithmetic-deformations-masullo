module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Marked
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial

/-!
# The covering criterion for marked charts

Paper: Complete I.3.5.3.1, pp. 102–103.
The initial passage applies to the affine generic fibre and its specified
map to the ground field.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Marked

open CategoryTheory TauCeti AnalyticSite Analytification
open AlmostCech AlmostCech.TowerGeometry
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Only the Čech data at the marked
generic fibres are needed to verify the covering criterion for every marking. -/
theorem coverCriterion_of_perfectoidCharts
    (data : ∀ X : Marked c,
      PerfectoidCechData c (affineGeneric_isLocallyNoetherianAnalytic c X.base)
        (FixedCech.affineGenericBase c X.base)
        (perfectoidCharts (affineGeneric_isLocallyNoetherianAnalytic c X.base) p.val)) :
    ∀ X, CoverCriterion c X :=
  fun X => obligation_of_perfectoidCharts c _ _ (data X)

/-- Specialize uniform Čech data over analytic bases to all marked charts. -/
theorem coverCriterion_of_data
    (data : ∀ {Y : AdicSpace.{0}} (hY : Y.IsLocallyNoetherianAnalytic)
      (u : Y ⟶ (Analytification.ground c.C).space),
      PerfectoidCechData c hY u (perfectoidCharts hY p.val)) :
    ∀ X, CoverCriterion c X :=
  coverCriterion_of_perfectoidCharts c (fun _ => data _ _)

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Marked
