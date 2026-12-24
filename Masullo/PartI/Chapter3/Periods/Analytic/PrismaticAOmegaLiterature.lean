module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmegaLiterature
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison

/-!
# Bhatt–Scholze Theorem 17.2 (`PrismaticAOmegaComp`) Affine Specialization

Derives the affine specialization of B. Bhatt and P. Scholze, *Prisms and Prismatic
Cohomology* (Annals of Math. 196, 2022; arXiv:1905.08229v4), Theorem 17.2
(`PrismaticAOmegaComp`, pp. 117–120) directly from the single canonical combined
literature leaf `bs_17_2_combined_prismatic_aomega_comparison`, maintaining a single
BS Theorem 17.2 `standard_result` across the library with identical signature.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Standard result: B. Bhatt and P. Scholze, *Prisms and Prismatic Cohomology*
(Annals of Math. 196, 2022; arXiv:1905.08229v4), Theorem 17.2 (`PrismaticAOmegaComp`,
pp. 117–120; local `papers/bhatt-scholze/BS.pdf` p. 117, `BS/prisms.tex` lines 3646–3741).
For the period q-PD base `QBase.period c` over `(A_inf(𝒪_C), (ξ), [p]_q)`, there exists a
canonical functorial isomorphism `(qSections (.period c)).obj E ≅ formalSections c (smoothModel c E)`
in `DerivedCategory (ModuleCat.{1} (Ainf c))` on all smooth integral affines `E`, natural in
smooth algebra morphisms via `PullbackClosure.formalSections_pullback`, whose μ-inversion
through `formalToProEtaleLocalized` agrees on every very-small framed enlargement `(F, s)`
with the explicit q-crystalline → continuous Witt → pro-étale Čech arrow
`IntegralQPeriod.directContinuous c F s ≫ periodCechToModel c F s`. -/
public theorem bs_17_2_prismatic_aomega_comparison
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c] :
    PrismaticAOmegaComparison c := by
  refine (congrArg (@PrismaticAOmegaComparison p _ c)
    (periodPair_unique c (instPeriodPairCyclo c) _)).mp ?_
  exact (bs_17_2_combined_prismatic_aomega_comparison c).map
    CombinedPrismaticAOmegaComparisonData.affine

end Masullo.Foundations.PrismaticSite.AOmega
