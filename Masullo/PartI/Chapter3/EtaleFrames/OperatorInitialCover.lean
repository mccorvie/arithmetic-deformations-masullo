module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitial
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeCover

/-!
# The perfectoid covering criterion on every marked chart

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the analytic theorem at
the specified generic fibre and its geometric base map for every marking.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Marked

open AlmostCech
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: Complete I.3.5.3.1, pp. 102–103. No further covering input is
needed for the marked diagram, for any enlarged list of units. -/
theorem coverCriterion {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    ∀ M : Marked c, CoverCriterion c M :=
  coverCriterion_of_data c (perfectoidChartData c)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Marked
