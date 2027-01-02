module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Ready
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover

/-!
# Coherent Bhatt–Scholze comparison

The finite-cover construction supplies the common comparison and its affine
specialization. This module retains the original statement for consumers.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: BS Theorem 17.2, pp. 117–120, applied in Complete I.3.5.3.1–3, pp. 102–105.
The finite-cover construction supplies both the coherent diagram isomorphism
`qDiagram (.period c) Y U ≅ formalCoverDiagram c Y U D` and its affine specialization
`(qSections (.period c)).obj E ≅ formalSections c (smoothModel c E)`, explicitly
identifying `affine.iso E = affineIsoOfCoherent c coherent.iso E` on every smooth
integral algebra `E` and normalizing after `μ`-inversion against
`IntegralQPeriod.directContinuous c F s ≫ periodCechToModel c F s`. -/
public theorem bs_17_2_combined_prismatic_aomega_comparison
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    CombinedPrismaticAOmegaComparison c :=
  GlobalCover.combined c

end Masullo.Foundations.PrismaticSite.AOmega
