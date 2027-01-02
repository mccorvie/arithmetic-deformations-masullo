module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Strong

/-!
# Admissible affinoid perfectoids lie in the strong chart collection

Paper: Complete I.3.5.3.1, pp. 102–103.
Every ordinary stage in the given presentation is étale over the locally
Noetherian analytic base. Laurent descent applies to the entire Tate chart
of that stage.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry

open CategoryTheory ProEtale TauCeti AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {X : AdicSpace.{0}}

/-- The same stages, with the same transition maps, witness membership in the
strong chart collection. The completed plus ring is unchanged. -/
theorem admissible_mem_perfectoidCharts (hX : X.IsLocallyNoetherianAnalytic)
    (Y : AnalyticProEtale X hX) (hY : AdmissibleAffinoidPerfectoid hX p.val Y) :
    Y ∈ perfectoidCharts hX p.val := by
  let _ := AnalyticEtale.finiteLimits hX
  refine ⟨?_, admissible_perfectoid hY⟩
  obtain ⟨I, _, _, W, hW, hA⟩ := hY.1
  refine ⟨I, inferInstance, inferInstance, W, hW, fun i => ?_⟩
  obtain ⟨A, ⟨e⟩⟩ := hA i
  exact ⟨A, Initial.strongOfLocal A (AdicSpace.IsLocallyNoetherianAnalytic.of_iso e
    ((W.F.obj i).etale.isLocallyNoetherianAnalytic_source hX)), ⟨e⟩⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemma 5.6, p. 47.
The Čech data on strongly Noetherian stages suffice for all admissible objects. -/
theorem obligation_of_perfectoidCharts (c : Cyclo p) (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space)
    (data : PerfectoidCechData c hX u (perfectoidCharts hX p.val)) :
    PerfectoidCechObligation c hX u :=
  ⟨_, admissible_mem_perfectoidCharts hX, data⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry
