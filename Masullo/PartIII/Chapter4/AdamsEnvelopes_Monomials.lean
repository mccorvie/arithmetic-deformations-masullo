module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Nat.Prime.Defs
import Masullo.PartIII.Chapter4.AdamsEnvelopes_Fibre
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Tactic.LinearCombination

/-! # Divided monomials for the line

Complete III.4.2.1.2, p. 310. The argument only uses the division factors,
the Frobenius action and the coprimality of the two transition coefficients.
-/

public section
noncomputable section
namespace Masullo.ADIII.AdamsFibre

section
variable {P L : Type} [CommRing P] [CommRing L] [Algebra P L]
  {Q p e : ℕ} {π : P} {φ : L →+* L} {δ : L → L}

local notation "i" => algebraMap P L

/-- To prove stability under divided Frobenius it suffices to check algebra generators. -/
theorem stable_adjoin (hπ : IsRegular (i π)) (hδ : ∀ x, i π * δ x = φ x - x ^ Q)
    (hp : p.Prime) (hQ : Q = p ^ e) (hk : π ∣ (p : P))
    (hbase : ∀ r, δ (i r) ∈ (i).range) (s : Set L)
    (hs : ∀ x ∈ s, δ x ∈ Algebra.adjoin P s) :
    ∀ x ∈ Algebra.adjoin P s, δ x ∈ Algebra.adjoin P s := by
  let A := Algebra.adjoin P s
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨y, hy⟩ := hbase r
    rw [← hy]
    exact A.algebraMap_mem _
  | add x y hx hy ih jh =>
    obtain ⟨k, hk⟩ := hk
    obtain ⟨r, hr, he⟩ := correction hp hQ A.toSubring hx hy
    have he' : δ (x + y) = δ x + δ y - i k * x * y * r := by
      apply hπ.left
      dsimp only
      rw [hδ, he, ← map_natCast i, hk, map_mul, map_add, mul_sub, mul_add, hδ, hδ]
      ring
    rw [he']
    exact A.sub_mem (A.add_mem ih jh)
      (A.mul_mem (A.mul_mem (A.mul_mem (A.algebraMap_mem _) hx) hy) hr)
  | mul x y hx hy ih jh =>
    have he : δ (x * y) = δ x * (y ^ Q + i π * δ y) + x ^ Q * δ y := by
      apply hπ.left
      dsimp only
      rw [hδ, map_mul, mul_pow, mul_add, ← mul_assoc, mul_left_comm (i π) (x ^ Q), hδ, hδ]
      ring
    rw [he]
    exact A.add_mem (A.mul_mem ih (A.add_mem (A.pow_mem hy _) (A.mul_mem (A.algebraMap_mem _) jh)))
      (A.mul_mem (A.pow_mem hx _) jh)

-- The first divided monomial is a defining fraction. Each later one can be
-- recovered from the preceding power and its divided Frobenius by Bézout.
private theorem generate_tower (hπ : IsRegular (i π)) (hδ : ∀ x, i π * δ x = φ x - x ^ Q)
    (hp : p.Prime) (hQ : Q = p ^ e) (hk : π ∣ (p : P))
    (hbase : ∀ r, δ (i r) ∈ (i).range) (d : ℕ → P)
    (hd : ∀ n, IsUnit (i (d (n + 1)))) (hφd : ∀ n, φ (i (d (n + 1))) = i (d (n + 2)))
    (ht : ∀ n, 0 < n → ∃ k, d 1 ^ (Q ^ n) - d (n + 1) = π * k ∧ IsCoprime (d (n + 1)) k)
    (h x : P) (hφh : φ (i h) = i h * i (d 1)) (hφx : φ (i x) = i x ^ Q)
    (b : P → L) (hb : ∀ y, φ (i y) = i (d 1) * b y)
    (A : Subalgebra P L) (hA : A = sInf {E | (∀ y ∈ Ideal.span {h, x}, b y ∈ E) ∧
      ∀ z ∈ E, δ z ∈ E}) (w : ℕ → L)
    (h0 : w 0 = i x) (hw : ∀ n, w n ^ Q = i (d (n + 1)) * w (n + 1)) :
    A = Algebra.adjoin P (Set.range w) := by
  have hφw (n : ℕ) : φ (w n) = i (d 1) ^ (Q ^ n) * w (n + 1) := by
    induction n with
    | zero => rw [h0, hφx, ← h0, hw, pow_zero, pow_one]
    | succ n ih =>
      have he := congrArg φ (hw n)
      rw [map_pow, ih, mul_pow, hw, map_mul, hφd] at he
      apply (hd (n + 1)).mul_left_cancel
      rw [← he, ← pow_mul, pow_succ, mul_left_comm]
  have hdw {n : ℕ} {k : P} (he : d 1 ^ (Q ^ n) - d (n + 1) = π * k) :
      δ (w n) = i k * w (n + 1) := by
    apply hπ.left
    dsimp only
    rw [hδ, hφw, hw, ← sub_mul, ← map_pow, ← map_sub, he, map_mul, mul_assoc]
  let B := Algebra.adjoin P (Set.range w)
  have hB (n) : w n ∈ B := Algebra.subset_adjoin ⟨n, rfl⟩
  have h1 : b x = w 1 := by
    apply (hd 0).mul_left_cancel
    rw [zero_add, ← hb, hφx, ← h0, hw]
  apply le_antisymm
  · apply hA.le.trans
    apply sInf_le
    refine ⟨?_, stable_adjoin hπ hδ hp hQ hk hbase _ ?_⟩
    · intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rcases hy with hy | hy <;> change y = _ at hy <;> subst y
        · have he : b h = i h := (hd 0).mul_left_cancel ((hb h).symm.trans
            (hφh.trans (mul_comm _ _)))
          rw [he]
          exact B.algebraMap_mem _
        · rw [h1]; exact hB _
      | zero =>
        have he : b 0 = 0 := by
          apply (hd 0).mul_left_cancel
          rw [zero_add, ← hb, map_zero, map_zero, mul_zero]
        rw [he]
        exact B.zero_mem
      | add y z _ _ ih jh =>
        have he : b (y + z) = b y + b z := by
          apply (hd 0).mul_left_cancel
          rw [zero_add, mul_add, ← hb, ← hb, ← hb, map_add, map_add]
        rw [he]
        exact B.add_mem ih jh
      | smul r y _ ih =>
        have he : b (r • y) = φ (i r) * b y := by
          apply (hd 0).mul_left_cancel
          rw [zero_add, ← hb, smul_eq_mul, map_mul, map_mul, mul_left_comm, hb y]
        obtain ⟨a, ha⟩ := hbase r
        have he' : φ (i r) = i (π * a + r ^ Q) := by
          rw [map_add, map_mul, ha, hδ, map_pow, sub_add_cancel]
        rw [he, he']
        exact B.mul_mem (B.algebraMap_mem _) ih
    · rintro _ ⟨n, rfl⟩
      have hex : ∃ k, d 1 ^ (Q ^ n) - d (n + 1) = π * k := by
        by_cases hn : n = 0
        · exact ⟨0, by rw [hn, pow_zero, pow_one, zero_add, sub_self, mul_zero]⟩
        obtain ⟨k, he, _⟩ := ht n (Nat.pos_of_ne_zero hn)
        exact ⟨k, he⟩
      obtain ⟨k, he⟩ := hex
      rw [hdw he]
      exact B.mul_mem (B.algebraMap_mem _) (hB _)
  · apply Algebra.adjoin_le
    rintro _ ⟨n, rfl⟩
    change w n ∈ A
    rw [hA, Algebra.mem_sInf]
    rintro E ⟨hbE, hδE⟩
    induction n with
    | zero => rw [h0]; exact E.algebraMap_mem _
    | succ n ih =>
      by_cases hn : n = 0
      · rw [hn, zero_add, ← h1]
        exact hbE _ (Ideal.subset_span (by simp))
      obtain ⟨k, he, u, v, hu⟩ := ht n (Nat.pos_of_ne_zero hn)
      have hmem := E.add_mem (E.mul_mem (E.algebraMap_mem u) (E.pow_mem ih Q))
        (E.mul_mem (E.algebraMap_mem v) (hδE _ ih))
      rwa [hw, hdw he, ← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add,
        hu, map_one, one_mul] at hmem
end

section
variable {P L : Type} [CommRing P] [CommRing L] [Algebra P L] {Q : ℕ}

private def den (Q : ℕ) (d : ℕ → P) (n : ℕ) :=
  ∏ j ∈ Finset.Icc 1 n, d j ^ (n / Q ^ j)

private theorem den_extend (hQ : 1 < Q) (d : ℕ → P) {n b : ℕ} (hn : n ≤ b) :
    den Q d n = ∏ j ∈ Finset.Icc 1 b, d j ^ (n / Q ^ j) := by
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hn) fun j hj hjn ↦ ?_
  have hnj : n < j := by simp only [Finset.mem_Icc] at hj hjn; omega
  rw [Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self hQ)), pow_zero]

private theorem den_step (hQ : 1 < Q) (d : ℕ → P) (n : ℕ) :
    den Q d n = d 1 ^ (n / Q) * den Q (fun j ↦ d (j + 1)) (n / Q) := by
  have hback (f : ℕ → P) (b : ℕ) :
      (∏ j ∈ Finset.range b, f (j + 1)) = ∏ j ∈ Finset.Icc 1 b, f j := by
    rw [← Nat.Ico_zero_eq_range, Finset.prod_Ico_add' f 0 b (c := 1), zero_add]
    exact congrArg (fun s : Finset ℕ ↦ ∏ j ∈ s, f j) (Finset.Ico_succ_right_eq_Icc 1 b)
  rw [den_extend hQ d (Nat.le_succ n), den_extend hQ _ (Nat.div_le_self n Q),
    ← hback (fun j ↦ d j ^ (n / Q ^ j)), ← hback (fun j ↦ d (j + 1) ^ (n / Q / Q ^ j)),
    Finset.prod_range_succ']
  simp only [Nat.div_div_eq_div_mul, pow_succ', pow_zero, mul_one, zero_add]
  rw [mul_comm]

private theorem den_pow (hQ : 1 < Q) (d : ℕ → P) (n : ℕ) :
    den Q d (Q ^ (n + 1)) = den Q d (Q ^ n) ^ Q * d (n + 1) := by
  have hm (f : ℕ → P) (k : ℕ) : den Q f (Q ^ (k + 1)) =
      f 1 ^ (Q ^ k) * den Q (fun j ↦ f (j + 1)) (Q ^ k) := by
    rw [den_step hQ, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < Q)]
  induction n generalizing d with
  | zero =>
    rw [hm, pow_zero]
    simp [den, Nat.div_eq_of_lt hQ]
  | succ n ih =>
    rw [hm, ih, hm d n, mul_pow, ← pow_mul, ← pow_succ, mul_assoc]

private theorem digits (hQ : 1 < Q) (d : ℕ → P) (w : ℕ → L)
    (hw : ∀ n, w n ^ Q = algebraMap P L (d (n + 1)) * w (n + 1))
    (U : Subalgebra P L) (hu : ∀ n, w n ∈ U) (n : ℕ) :
    ∃ y ∈ U, algebraMap P L (den Q d n) * y = w 0 ^ n := by
  induction n using Nat.strong_induction_on generalizing w d with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1, U.one_mem, by simp [den]⟩
    obtain ⟨y, hy, he⟩ := ih (n / Q) (Nat.div_lt_self (by omega) hQ)
      (fun j ↦ d (j + 1)) (fun j ↦ w (j + 1)) (fun j ↦ hw (j + 1)) (fun j ↦ hu _)
    refine ⟨_, U.mul_mem hy (U.pow_mem (hu 0) (n % Q)), ?_⟩
    rw [den_step hQ, map_mul, map_pow, ← mul_assoc, mul_assoc _ _ y, he, ← mul_pow,
      ← hw 0, ← pow_mul, ← pow_add, Nat.div_add_mod]

local notation "i" => algebraMap P L

/-- Paper: Complete III.4.2.1.2, p. 310. One-place monomials generate the
divided Frobenius closure of the two equations on the line. -/
theorem line_monomials {π : P} {φ : L →+* L} {δ : L → L} {p e : ℕ}
    (hπ : IsRegular (i π)) (hδ : ∀ x, i π * δ x = φ x - x ^ Q)
    (hp : p.Prime) (hQ : Q = p ^ e) (h2 : 1 < Q) (hk : π ∣ (p : P))
    (hbase : ∀ r, δ (i r) ∈ (i).range) (d : ℕ → P)
    (hd : ∀ n, IsUnit (i (d (n + 1)))) (hφd : ∀ n, φ (i (d (n + 1))) = i (d (n + 2)))
    (ht : ∀ n, 0 < n → ∃ k, d 1 ^ (Q ^ n) - d (n + 1) = π * k ∧ IsCoprime (d (n + 1)) k)
    (h x : P) (hφh : φ (i h) = i h * i (d 1)) (hφx : φ (i x) = i x ^ Q)
    (b : P → L) (hb : ∀ y, φ (i y) = i (d 1) * b y)
    (A : Subalgebra P L) (hA : A = sInf {E | (∀ y ∈ Ideal.span {h, x}, b y ∈ E) ∧
      ∀ z ∈ E, δ z ∈ E}) :
    ∃ z : ℕ → L, A = Algebra.adjoin P (Set.range z) ∧ ∀ n,
      i (∏ j ∈ Finset.Icc 1 n, d j ^ (n / Q ^ j)) * z n = i (x ^ n) := by
  have hunit (n : ℕ) : IsUnit (i (den Q d n)) := by
    rw [den, map_prod]
    change (∏ j ∈ Finset.Icc 1 n, i (d j ^ (n / Q ^ j))) ∈ IsUnit.submonoid L
    apply prod_mem
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    rw [map_pow]
    exact (hd m).pow _
  have hex (n) : ∃ y, i (den Q d n) * y = i (x ^ n) := by
    obtain ⟨y, hy⟩ : i (den Q d n) ∣ i (x ^ n) := (hunit n).dvd
    exact ⟨y, hy.symm⟩
  choose z hz using hex
  let w (n : ℕ) := z (Q ^ n)
  have hw' (n) : i (den Q d (Q ^ n)) * w n = i x ^ (Q ^ n) :=
    (hz _).trans (map_pow _ _ _)
  have h0 : w 0 = i x := by simpa [den, Nat.div_eq_of_lt h2] using hw' 0
  have hw (n) : w n ^ Q = i (d (n + 1)) * w (n + 1) := by
    apply ((hunit (Q ^ n)).pow Q).mul_left_cancel
    rw [← mul_pow, hw', ← pow_mul, ← pow_succ, ← hw' (n + 1), den_pow h2, map_mul,
      map_pow, mul_assoc]
  refine ⟨z, ?_, hz⟩
  rw [generate_tower hπ hδ hp hQ hk hbase d hd hφd ht h x hφh hφx b hb A hA w h0 hw]
  apply le_antisymm (Algebra.adjoin_mono (by rintro _ ⟨n, rfl⟩; exact ⟨Q ^ n, rfl⟩))
  apply Algebra.adjoin_le
  rintro _ ⟨n, rfl⟩
  obtain ⟨y, hy, he⟩ := digits h2 d w hw (Algebra.adjoin P (Set.range w))
    (fun j ↦ Algebra.subset_adjoin ⟨j, rfl⟩) n
  rw [h0, ← map_pow, ← hz] at he
  exact (hunit n).mul_left_cancel he ▸ hy

end
end Masullo.ADIII.AdamsFibre
