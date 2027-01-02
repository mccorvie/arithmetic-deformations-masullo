module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Presheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Analytic

/-!
# A criterion for single pro-étale covers

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. The test has no projectivity or finiteness hypothesis on the extension of residue algebras.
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

attribute [local instance] memberAlgebra

/-- Almost faithful flatness and the comparison on the actual fibre powers. -/
@[expose] def analyticFaithfulTests
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} {U : AnalyticProEtale X hX}
    (E : CartanCover (ProEtale.analyticTopology X hX) B U)
    [Subsingleton E.family.I₀] (i : E.family.I₀) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  letI := E.products
  let F := modPresheaf (ProEtale.analyticData X hX) (analyticPlus X) p.val
  letI := memberAlgebra E.family F i
  faithfulTests E.family F (singletonAlgebra E.family F i)
    (residueScalars (ProEtale.analyticData X hX) (analyticPlus X) c
      (analyticScalars c (geometricScalars c u) hX)) i (integerSetup c)

theorem mem_exactCovers_of_faithful
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} {U : AnalyticProEtale X hX}
    (E : CartanCover (ProEtale.analyticTopology X hX) B U)
    [Subsingleton E.family.I₀] (i : E.family.I₀)
    (h : analyticFaithfulTests c hX u E i) : E ∈ exactCovers c hX u B U := by
  let := AnalyticEtale.finiteLimits hX
  intro x hx
  exact @modExact_faithful _ _ (AnalyticEtale.finiteLimits hX)
    (ProEtale.analyticData X hX) (analyticPlus X) p hp c
    (analyticScalars c (geometricScalars c u) hX) U E.family E.products _ i h x hx

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
