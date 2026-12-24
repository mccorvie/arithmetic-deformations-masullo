module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Ready
import Masullo.Meta.StandardResult

/-!
# Coherent Bhatt–Scholze Theorem 17.2 (`PrismaticAOmegaComp`) Literature Leaf

Holds the single owner-approved and independently source-reviewed external literature
theorem from B. Bhatt and P. Scholze, *Prisms and Prismatic Cohomology* (Annals of Math.
196, 2022; arXiv:1905.08229v4), Theorem 17.2 (`PrismaticAOmegaComp`, pp. 117–120),
declared via `public standard_result` so kernel checks and `#print axioms` track it
separately from open proof obligations. The affine statement in
`PrismaticAOmegaLiterature` is proved as a theorem from this single leaf.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Standard result: B. Bhatt and P. Scholze, *Prisms and Prismatic Cohomology*
(Annals of Math. 196, 2022; arXiv:1905.08229v4), Theorem 17.2 (`PrismaticAOmegaComp`,
pp. 117–120; local `papers/bhatt-scholze/BS.pdf` pp. 117–120, `BS/prisms.tex` lines
3646–3741, Zariski gluing at lines 3659–3660). Supplies the single canonical BS
Theorem 17.2 comparison as both its coherent finite-cover diagram isomorphism
`qDiagram (.period c) Y U ≅ formalCoverDiagram c Y U D` and its affine specialization
`(qSections (.period c)).obj E ≅ formalSections c (smoothModel c E)`, explicitly
identifying `affine.iso E = affineIsoOfCoherent c coherent.iso E` on every smooth
integral algebra `E` and normalizing after `μ`-inversion against
`IntegralQPeriod.directContinuous c F s ≫ periodCechToModel c F s`. -/
public standard_result bs_17_2_combined_prismatic_aomega_comparison
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    CombinedPrismaticAOmegaComparison c

end Masullo.Foundations.PrismaticSite.AOmega
