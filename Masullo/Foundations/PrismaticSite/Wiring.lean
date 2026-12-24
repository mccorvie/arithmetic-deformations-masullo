module

public import Masullo.Foundations.PrismaticSite.Literature
public import Masullo.Foundations.PrismaticSite.FlatDescent.Pushout
public import Masullo.Foundations.PrismaticSite.FlatDescent.SheafBridge

/-!
# Safe Phase 5 wiring of signed prismatic citations and tree theorems

Wires only consumers whose inputs are the three owner-signed Bhatt–Scholze citations
(`bs_4_12`, `bs_16_10_smallEnvelopes`, `bs_16_16` in `Literature.lean`) or theorems in
the tree (`bs_3_12_flat_refinement`, `bs_3_12_sheaf_and_acyclic`).
Nothing is wired to `bs_9_1_fixedDescent`, `bs_9_1`, or `bs_17_2`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Paper: BS Theorem 1.8(5), p. 4, and Corollary 3.12, p. 33.
Completed base change for smooth affine `p`-adic formal targets, discharging the
cocontinuity hypothesis via `instCocontinuous_of_bs_3_12`. -/
theorem bs_4_12_unconditional
    {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (f : P ⟶ Q)
    (X : PadicFormalTarget P) (hs : SmoothPadic P X) (ha : AffinePadic P X) :
    letI := instCocontinuous_of_bs_3_12 f
    IsIso ((complete Q).map (rawBC f X)) := by
  let := instCocontinuous_of_bs_3_12 f
  exact bs_4_12 f X hs ha

/-- `ℤ_p` is `p`-torsionfree and classically `p`-adically complete, discharging the
base hypotheses of `bs_16_10_smallEnvelopes` and `bs_16_16` for `QBase.taylor p`. -/
theorem taylor_V_regular_and_complete (p : Nat.Primes) [Fact p.val.Prime] :
    IsLeftRegular (p.val : (QBase.taylor p).V) ∧
    IsAdicComplete (Ideal.span {(p.val : (QBase.taylor p).V)}) (QBase.taylor p).V := by
  refine ⟨?_, inferInstanceAs (IsAdicComplete (Ideal.span {(p.val : ℤ_[p.val])}) ℤ_[p.val])⟩
  have hne : (p.val : ℤ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  exact isRegular_iff_ne_zero.mpr hne |>.left

/-- The valuation ring `𝒪_C` of a cyclotomic field is `p`-torsionfree and classically
`p`-adically complete, discharging the base hypotheses of `bs_16_10_smallEnvelopes` and
`bs_16_16` for `QBase.period c`. -/
theorem period_V_regular_and_complete {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    IsLeftRegular (p.val : (QBase.period c).V) ∧
    IsAdicComplete (Ideal.span {(p.val : (QBase.period c).V)}) (QBase.period c).V := by
  let := c.fieldC; let := c.ultra; let := c.complete; let := c.closed
  let := c.extension; let := c.nonunit; let := c.adic
  refine ⟨?_, c.adic⟩
  intro x y h
  apply Subtype.ext
  have h1 : (p.val : c.C) * x.val = (p.val : c.C) * y.val := congrArg Subtype.val h
  have hp0 : (p.val : c.C) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] c.C)]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero))
  exact mul_left_cancel₀ hp0 h1

/-- Paper: BS Remark 16.16, p. 113, and Lemma 16.10(2), p. 110.
Existence of small `q`-PD envelopes over the Taylor base `QBase.taylor p`. -/
theorem smallEnvelopes_taylor (p : Nat.Primes) [Fact p.val.Prime]
    (R : smoothZ.FullSubcategory) (t : QPresentation (.taylor p) R) :
    Nonempty (SmallEnvelopes (.taylor p) R t) :=
  bs_16_10_smallEnvelopes (.taylor p) (taylor_V_regular_and_complete p).1
    (taylor_V_regular_and_complete p).2 R t

/-- Paper: BS Remark 16.16, p. 113, and Lemma 16.10(2), p. 110.
Existence of small `q`-PD envelopes over the period base `QBase.period c`. -/
theorem smallEnvelopes_period {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (R : smoothZ.FullSubcategory) (t : QPresentation (.period c) R) :
    Nonempty (SmallEnvelopes (.period c) R t) :=
  bs_16_10_smallEnvelopes (.period c) (period_V_regular_and_complete c).1
    (period_V_regular_and_complete c).2 R t

/-- Paper: BS Remark 16.16, p. 113.
Restriction to the small simplicial `q`-PD envelope nerve is an isomorphism over `QBase.taylor p`. -/
theorem smallRes_isIso_taylor (p : Nat.Primes) [Fact p.val.Prime]
    (R : smoothZ.FullSubcategory) (t : QPresentation (.taylor p) R)
    [SmallEnvelopes (.taylor p) R t] :
    IsIso (smallRes (.taylor p) R t) :=
  bs_16_16 (.taylor p) (taylor_V_regular_and_complete p).1
    (taylor_V_regular_and_complete p).2 R t

/-- Paper: BS Remark 16.16, p. 113.
Restriction to the small simplicial `q`-PD envelope nerve is an isomorphism over `QBase.period c`. -/
theorem smallRes_isIso_period {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (R : smoothZ.FullSubcategory) (t : QPresentation (.period c) R)
    [SmallEnvelopes (.period c) R t] :
    IsIso (smallRes (.period c) R t) :=
  bs_16_16 (.period c) (period_V_regular_and_complete c).1
    (period_V_regular_and_complete c).2 R t

/-- Paper: BS Theorem 16.18, p. 113, and Corollary 3.12, p. 33.
Unconditional restriction from twisted prismatic cohomology to `q`-crystalline cohomology,
discharging `IsIso (twistSheafification b)` via `twistSheafification_isIso_of_bs_3_12`. -/
@[expose] def prismToQ_wired {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) :
    twistedDeltaSections b ⟶ qSections b :=
  letI := twistSheafification_isIso_of_bs_3_12 b
  prismToQ b

theorem prismToQ_wired_restrict {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) :
    twistSheafification b ≫ prismToQ_wired b = prismDiagramToQ b := by
  let := twistSheafification_isIso_of_bs_3_12 b
  exact prismToQ_restrict b

end Masullo.Foundations.PrismaticSite

end
end
