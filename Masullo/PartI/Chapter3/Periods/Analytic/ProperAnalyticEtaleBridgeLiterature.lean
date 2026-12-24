module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge
import Masullo.Meta.StandardResult

/-!
# Cited literature result for the proper algebraic-to-analytic étale comparison

Holds the owner-signed external literature theorem from P. Scholze,
*p-adic Hodge theory for rigid-analytic varieties*, Theorem 9.3, p. 75
(citing R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*,
Theorem 3.7.2), declared via `public standard_result` so kernel checks and
`#print axioms` track it separately from open proof obligations.

No other declaration belongs in this module.
-/

noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open AlgebraicGeometry (Scheme Spec)

/-- Standard result: P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*,
Theorem 9.3, p. 75 (local `papers/others/Scholze1 - p-adic Hodge theory for rigid-analytic varieties.pdf`,
citing R. Huber, Theorem 3.7.2). For any proper `ℂ_[p]`-scheme `s : X ⟶ Spec ℂ_[p]`
with finite affine presentation cover `D : SchemeCover s` and any `k, n : ℕ` (with `p^k`
invertible in `ℂ_[p]`), the canonical algebraic-to-analytic étale comparison morphism
`algToAnEtale D k n` on `ℤ/p^kℤ`-cohomology is an isomorphism. -/
public standard_result scholze1_9_3_proper_etale_comparison
    {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ_[p])) [AlgebraicGeometry.IsProper s]
    (D : Masullo.Foundations.PrismaticSite.Analytification.SchemeCover s)
    (k n : ℕ) :
    CategoryTheory.IsIso (algToAnEtale D k n)

end Masullo.Complete.BettiLattices.ProperBeta
