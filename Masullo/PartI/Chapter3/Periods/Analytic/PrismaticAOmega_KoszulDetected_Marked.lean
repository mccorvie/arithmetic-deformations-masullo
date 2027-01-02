module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Algebra
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulDetected

/-!
# The formal criterion on a marked chart

Paper: Complete Theorem I.3.5.3.1, pp. 102–103, BMS Proposition 9.14.
The same perfectoid Čech hypothesis used for the integral comparison also supplies
the Mayer–Vietoris hypothesis on the formal side.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Marked

open CategoryTheory Masullo.ADI.Scholze

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. On each marked chart the
perfectoid Čech obligation implies the formal criterion. -/
theorem formalCriterion_of_cover (X : Marked c) (h : CoverCriterion c X) :
    formalCriterion c X :=
  PrincipalCech.principalMayerVietoris_of_perfectoidCech c X.frame h

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The chart comparison is an
isomorphism given the perfectoid Čech obligation on every marked chart. -/
theorem chart_isIso_of_covers (h : ∀ X, CoverCriterion c X) :
    IsIso (chartComparison c) :=
  chart_isIso c h (fun X => formalCriterion_of_cover c X (h X))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Marked
