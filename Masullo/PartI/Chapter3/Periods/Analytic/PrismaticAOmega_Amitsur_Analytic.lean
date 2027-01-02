module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_IntegralTest
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity

/-!
# Single-arrow criterion on the analytic pro-étale site

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Specialize to the integral presheaf modulo p and the constants from the actual ground field.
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

/-- The coefficient and tensor conditions use exactly the chosen
pro-étale chart, the indicated covering member and their fibre powers. -/
@[expose] def analyticTests
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} {U : AnalyticProEtale X hX}
    (E : CartanCover (ProEtale.analyticTopology X hX) B U)
    [Subsingleton E.family.I₀] (i : E.family.I₀) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  letI := E.products
  singleTests E.family (modPresheaf (ProEtale.analyticData X hX) (analyticPlus X) p.val)
    (residueScalars (ProEtale.analyticData X hX) (analyticPlus X) c
      (analyticScalars c (geometricScalars c u) hX)) i

theorem mem_exactCovers
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} {U : AnalyticProEtale X hX}
    (E : CartanCover (ProEtale.analyticTopology X hX) B U)
    [Subsingleton E.family.I₀] (i : E.family.I₀)
    (h : analyticTests c hX u E i) : E ∈ exactCovers c hX u B U := by
  let := AnalyticEtale.finiteLimits hX
  intro x hx
  exact @modExact_single _ _ (AnalyticEtale.finiteLimits hX)
    (ProEtale.analyticData X hX) (analyticPlus X) p hp c
    (analyticScalars c (geometricScalars c u) hX) U E.family E.products _ i h x hx

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
