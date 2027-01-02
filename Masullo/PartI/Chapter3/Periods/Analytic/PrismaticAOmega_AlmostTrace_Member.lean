module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Analytic
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_PerfectoidTest
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_Constants

/-!
# The analytic test via almost finite projectivity

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. On the pro-étale site the two tests are on the actual rings modulo p and their tensor products.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale TauCeti
open TauCeti.Perfectoid AnalyticSite Analytification
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}

/-- Every termwise algebra condition refers to the restriction
of the integral functions modulo p along the given covering arrow. -/
@[expose] def analyticFiniteTests
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} {U : AnalyticProEtale X hX}
    (E : CartanCover (ProEtale.analyticTopology X hX) B U)
    [Subsingleton E.family.I₀] (i : E.family.I₀) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  letI := E.products
  finiteTests E.family (modPresheaf (ProEtale.analyticData X hX) (analyticPlus X) p.val)
    (residueScalars (ProEtale.analyticData X hX) (analyticPlus X) c
      (analyticScalars c (geometricScalars c u) hX)) i (integerSetup c)

/-- A sufficient criterion for the given cover to be almost Čech exact. -/
theorem mem_exactCovers_of_finite
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} {U : AnalyticProEtale X hX}
    (E : CartanCover (ProEtale.analyticTopology X hX) B U)
    [Subsingleton E.family.I₀] (i : E.family.I₀)
    (h : analyticFiniteTests c hX u E i) : E ∈ exactCovers c hX u B U := by
  apply mem_exactCovers c hX u E i
  let := AnalyticEtale.finiteLimits hX
  exact @finiteTests_single _ _ _ E.family E.products
    (modPresheaf (ProEtale.analyticData X hX) (analyticPlus X) p.val) 𝒪[c.C] _
    (residueScalars (ProEtale.analyticData X hX) (analyticPlus X) c
      (analyticScalars c (geometricScalars c u) hX)) _ i (integerSetup c) (small_mem c) h

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
