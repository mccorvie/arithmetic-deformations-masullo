module

public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.QCrystallineNerve
import Masullo.Meta.StandardResult
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Adjoin

/-!
# Cited literature results for prismatic and q-crystalline cohomology

Holds the owner-signed external literature theorems from Bhatt–Scholze,
*Prisms and prismatic cohomology*, arXiv:1905.08229v4, declared via
`public standard_result` so kernel checks and `#print axioms` track them
separately from open proof obligations.

The former source input for Remark 16.16 retains its signature here.
Its proof uses split descent for a block of δ-constant lifts.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Standard result: Bhargav Bhatt and Peter Scholze, *Prisms and prismatic cohomology*,
arXiv:1905.08229v4, Theorem 1.8(5), p. 4, in its use on smooth affines.
(Corollary 4.12, p. 40, alone is a sheaf statement and is not the source.)
For a morphism `f : P ⟶ Q` of bounded prisms whose induced site pullback is cocontinuous
and a smooth affine `p`-adic formal target `X` over `P`, the base-change morphism
`rawBC f X` becomes an isomorphism after derived `(p, J)`-completion.
Deviation: the Lean statement applies one further derived `(p, J)`-completion to both
sides of `rawBC f X` rather than stating only that the target is already `(p, J)`-complete. -/
public standard_result bs_4_12
    {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (f : P ⟶ Q)
    [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)]
    (X : PadicFormalTarget P) (hs : SmoothPadic P X) (ha : AffinePadic P X) :
    IsIso ((complete Q).map (rawBC f X))

/-- Standard result: Bhargav Bhatt and Peter Scholze, *Prisms and prismatic cohomology*,
arXiv:1905.08229v4, Remark 16.16, p. 113, together with Lemma 16.10(2), p. 110.
Over a `q`-crystalline base `b` whose underlying ring `b.V` is `p`-torsionfree and
classically `p`-adically complete, every presentation `t` of a smooth `ℤ`-algebra `R`
admits a small simplicial nerve of `q`-PD envelopes (pointed form, without any global
regularity hypothesis on `R`). -/
public standard_result bs_16_10_smallEnvelopes
    {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
    (hV_reg : IsLeftRegular (p.val : b.V))
    (hV_comp : IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V)
    (R : smoothZ.FullSubcategory) (t : QPresentation b R) :
    Nonempty (SmallEnvelopes b R t)

/-- Paper: BS Remark 16.16, pp. 112–113. The canonical restriction from derived
sections to the nerve of small pointed envelopes is an isomorphism. Once the
envelopes exist, the two additional hypotheses on the base can be dropped. -/
public theorem bs_16_16
    {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
    (hV_reg : IsLeftRegular (p.val : b.V))
    (hV_comp : IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V)
    (R : smoothZ.FullSubcategory) (t : QPresentation b R)
    [SmallEnvelopes b R t] :
    IsIso (smallRes b R t) := by
  -- Retain both hypotheses for compatibility with the original signature.
  have _ := hV_reg
  have _ := hV_comp
  exact smallRes_isIso b R t

end Masullo.Foundations.PrismaticSite

end
