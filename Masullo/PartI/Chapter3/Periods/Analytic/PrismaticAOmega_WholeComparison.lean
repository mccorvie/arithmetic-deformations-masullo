module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeCover
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Evaluation

/-!
# The analytic covering theorem and tilted acyclicity

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemma 5.6, p. 47,
and Sch1 Lemma 4.10. Membership retains the original admissible tower.
Only the evaluation assertion uses the nonunit hypothesis.
-/

public section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory TauCeti AnalyticSite AlmostCech AlmostCech.TowerGeometry
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection (specialMap_unfolded)
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: Sch1 Lemma 4.10. Every covering sieve of a member of the
perfectoid chart collection is reached by almost exact covers of
members of that same collection. -/
theorem AlmostCech.perfectoidCharts_reached
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) :
    ∀ Y ∈ perfectoidCharts hX p.val, ∀ R ∈ ProEtale.analyticTopology X hX Y,
      Reached (exactCovers c hX u (perfectoidCharts hX p.val)) Y R :=
  (perfectoidChartData c hX u).reached

/-- Paper: BMS Lemma 5.6, p. 47, via Sch1 Lemma 4.10. The collection of
strong perfectoid charts witnesses the covering obligation and contains
every admissible affinoid perfectoid object. -/
theorem AlmostCech.perfectoidCechObligation
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) :
    PerfectoidCechObligation c hX u :=
  obligation_of_perfectoidCharts c hX u (perfectoidChartData c hX u)

/-- Paper: BMS Lemma 5.6, p. 47. The canonical tilted evaluation is
bijective under its nonunit premise, and all nonunits of the tilted
integers annihilate higher cohomology on every admissible object. -/
theorem bms_5_6_tilted_acyclicity
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Masullo.Foundations.PrismaticSite.Analytification.ground c.C).space) :
    AdmissibleTiltedAcyclicity c hX u := by
  obtain ⟨B, mem, data⟩ := perfectoidCechObligation c hX u
  exact ⟨fun Y hY hN ↦ data.evaluation (mem Y hY) (specialMap_unfolded hX Y hN) (hN := ⟨hN⟩),
    fun Y hY i hi a ha ↦ data.higher (mem Y hY) i hi a ha⟩

end Masullo.Foundations.PrismaticSite.AOmega
