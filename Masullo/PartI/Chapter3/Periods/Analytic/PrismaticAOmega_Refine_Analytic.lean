module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Separate
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity

/-!
# The two refinement questions for tilted acyclicity

Paper: Complete I.3.5.3.1, pp. 102–103. In the actual pro-étale topology, it suffices to treat pointwise covering families of relative étale arrows and single finite étale towers. The starting collection may contain objects with zero completed integral functions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale TauCeti TauCeti.Perfectoid AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {X : AdicSpace.{0}}

/-- Separate the two geometric arguments needed for the mod-p Čech criterion. -/
theorem obligation_of_separate
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    (B : Set (AnalyticProEtale X hX))
    (hB : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y → Y ∈ B)
    (hz : ∀ Y ∈ B, AdmissibleAffinoidPerfectoid hX p.val Y ∨
      Subsingleton (analyticPlusRing hX p.val Y))
    (relative : ∀ U ∈ B, ∀ R : Sieve U, RelativeFamily (ProEtale.analyticData X hX) R →
      Reached (exactCovers c hX u B) U R)
    (finite : ∀ U ∈ B, ∀ R : Sieve U,
      (∃ (V : AnalyticProEtale X hX) (t : V ⟶ U), R t ∧ FiniteEtaleTower (ProEtale.analyticData X hX) t.hom) →
      Reached (exactCovers c hX u B) U R) :
    PerfectoidCechObligation c hX u := by
  let _ := AnalyticEtale.finiteLimits hX
  exact obligation_of_reached B hB hz
    (reached_of_separate (ProEtale.analyticData X hX) (analyticFibreProducts X hX) relative finite)


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
