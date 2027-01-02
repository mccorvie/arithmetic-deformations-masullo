module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.Integral.IteratedFrobenius
import TauCeti.RingTheory.Perfectoid.Integral.PowerTorsion
import TauCeti.RingTheory.Perfectoid.Integral.Reduced
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Divisibility for idempotents in the generic fibre

Paper: Complete I.3.5.3.1, pp. 102–103. Algebra for the finite étale trace
argument (Sch1, Lemma 4.10, and SchPS, Theorem 7.9(iii), p. 42).

A root of p clears an idempotent's denominator if reduction at every
positive precision factors through an integral perfectoid ring. The ring
and the factorization may vary with the precision.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open Ideal TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors NormedField Valued

section Regular

variable {P : Type*} [CommRing P]

private theorem pow_of_scaled_idempotent {y a : P} (hy : y ^ 2 = a * y) (n : ℕ) :
    y ^ (n + 1) = a ^ n * y := by
  induction n with
  | zero => rw [pow_zero, pow_one, one_mul]
  | succ n ih =>
    rw [pow_succ y, ih, mul_assoc, ← sq, hy, pow_succ a, mul_assoc]

/-- Remove one factor of t whenever at least two powers remain in the equation. -/
private theorem root_dvd {p k : ℕ} [hp : Fact p.Prime] [IsIntegralPerfectoid p P]
    (hk : 1 ≤ k) {t y : P} (ht : t ^ (p ^ k) = p) {n : ℕ} (hn : 2 ≤ n)
    (hy : y ^ 2 = t ^ n * y) : t ∣ y := by
  have hq : 2 ≤ p ^ k := hp.out.two_le.trans (Nat.le_self_pow (by omega : k ≠ 0) p)
  apply (IsIntegralPerfectoid.dvd_iff_natCast_dvd_pow_pow
    (p := p) (π := t) (n := k) (by rw [ht])).mpr
  have hpow := pow_of_scaled_idempotent hy (p ^ k - 1)
  rw [Nat.sub_add_cancel (by omega), ← pow_mul] at hpow
  rw [hpow, ← ht]
  apply dvd_mul_of_dvd_left
  exact pow_dvd_pow t ((show p ^ k ≤ 2 * (p ^ k - 1) by omega).trans
    (Nat.mul_le_mul_right _ hn))

private theorem regular_dvd {p k : ℕ} [Fact p.Prime] [IsIntegralPerfectoid p P]
    (hk : 1 ≤ k) {t : P} (ht : t ^ (p ^ k) = p) (hr : t ∈ P⁰)
    (n : ℕ) {y : P} (hy : y ^ 2 = t ^ n * y) : t ^ n ∣ t * y := by
  induction n generalizing y with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    by_cases hn : n = 0
    · rw [hn, pow_one]
      exact dvd_mul_right _ _
    obtain ⟨z, rfl⟩ := root_dvd hk ht (by omega : 2 ≤ n + 1) hy
    have hz : z ^ 2 = t ^ n * z := by
      apply (isRegular_iff_mem_nonZeroDivisors.mpr (pow_mem hr 2)).left
      dsimp only
      rw [← mul_pow, hy, pow_succ' t n, sq t, mul_mul_mul_comm t (t ^ n) t z]
    rw [pow_succ']
    exact mul_dvd_mul_left t (ih hz)

end Regular

section Perfectoid

variable {p k : ℕ} [hp : Fact p.Prime] {P : Type*} [CommRing P] [IsIntegralPerfectoid p P]

private theorem kill_root_torsion {t x : P} (ht : t ^ (p ^ k) = p)
    (hx : x ∈ Submodule.torsion' P P (Submonoid.powers t)) : (p : P) * x = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (Submodule.mem_torsion'_iff _ _).mp hx
  obtain ⟨c, hc⟩ := (dvd_pow_self t (pow_ne_zero k hp.out.ne_zero)).trans ht.dvd
  apply IsIntegralPerfectoid.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero (n := n)
  rw [hc, mul_pow, mul_right_comm, show t ^ n * x = 0 from hn, zero_mul]

/-- In an integral perfectoid ring, a root of p clears the denominator of
a scaled idempotent up to p-torsion. Multiplication by p kills that torsion. -/
theorem perfectoid_dvd (hk : 1 ≤ k) {t : P} (ht : t ^ (p ^ k) = p)
    (N : ℕ) {y : P} (hy : y ^ 2 = (p : P) ^ N * y) :
    (p : P) ^ (N + 1) ∣ (p : P) * t * y := by
  -- Use t as the parameter for the quotient theorem, which requires t ^ p ∣ p.
  -- Its power torsion agrees with that of p since t ^ (p ^ k) = p.
  let T := Submodule.torsion' P P (Submonoid.powers t)
  let f := Ideal.Quotient.mk T
  have hd : t ^ p ∣ (p : P) :=
    (pow_dvd_pow t (Nat.le_self_pow (by omega : k ≠ 0) p)).trans ht.dvd
  have : IsAdicComplete (span {t}) P :=
    .of_span_singleton_pow_eq (a := (p : P)) (pow_ne_zero k hp.out.ne_zero) (by rw [ht])
  have : IsIntegralPerfectoid p (P ⧸ T) := isIntegralPerfectoid_quotient_torsion'_powers hd
  have hf : f t ^ (p ^ k) = p := by rw [← map_pow, ht, map_natCast]
  have hdiv : f ((p : P) ^ N) ∣ f t * f y := by
    rw [← ht, ← pow_mul, map_pow]
    apply regular_dvd hk hf (Submodule.mk_mem_nonZeroDivisors_quotient_torsion'_powers t)
    rw [← map_pow, hy, map_mul, ← ht, ← pow_mul, map_pow]
  obtain ⟨z, hz⟩ := hdiv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmod : f (t * y) = f ((p : P) ^ N * w) := by rw [map_mul, map_mul]; exact hz
  have h := kill_root_torsion ht (Ideal.Quotient.eq.mp hmod)
  rw [mul_sub, sub_eq_zero] at h
  exact ⟨w, by rw [mul_assoc, h, pow_succ', mul_assoc]⟩

end Perfectoid

section Descent

variable {D : Type*} [CommRing D] {p k : ℕ} [Fact p.Prime]

/-- Divisibility in D only requires a perfectoid factorization at precision N + 1. -/
theorem factored_dvd (hk : 1 ≤ k) {t : D} (ht : t ^ (p ^ k) = p)
    (N : ℕ) {y : D} (hy : y ^ 2 = (p : D) ^ N * y)
    {P : Type*} [CommRing P] [IsIntegralPerfectoid p P]
    (f : D →+* P) (g : P →+* D ⧸ span {(p : D) ^ (N + 1)})
    (hgf : g.comp f = Ideal.Quotient.mk _) :
    (p : D) ^ (N + 1) ∣ (p : D) * t * y := by
  have htP : f t ^ (p ^ k) = p := by rw [← map_pow, ht, map_natCast]
  have hyP : f y ^ 2 = (p : P) ^ N * f y := by
    rw [← map_pow, hy, map_mul, map_pow, map_natCast]
  obtain ⟨w, hw⟩ := perfectoid_dvd hk htP N hyP
  have hz : Ideal.Quotient.mk (span {(p : D) ^ (N + 1)}) ((p : D) ^ (N + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hgf, RingHom.comp_apply,
    map_mul f, map_mul f, map_natCast, hw, map_mul g, map_pow, map_natCast]
  rw [map_pow, map_natCast] at hz
  rw [hz, zero_mul]

variable {L : Type*} [CommRing L] [Algebra D L]

/-- Clear an idempotent's denominator, then absorb the power of r that kills
the error in the numerator equation. This works even when r is a zero divisor. -/
private theorem clear_idempotent (r : D) [IsLocalization.Away r L]
    {e : L} (he : IsIdempotentElem e) :
    ∃ (N : ℕ) (y : D), y ^ 2 = r ^ N * y ∧
      algebraMap D L y = algebraMap D L r ^ N * e := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r e
  rw [mul_comm] at ha
  have h : algebraMap D L (a ^ 2) = algebraMap D L (r ^ n * a) := by
    rw [map_pow, map_mul, map_pow, ← ha, mul_pow, sq e, he.eq, sq, mul_assoc]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq r h
  refine ⟨m + n, r ^ m * a, ?_, ?_⟩
  · rw [mul_pow, sq, mul_assoc, hm, pow_add, mul_mul_mul_comm (r ^ m) (r ^ n) (r ^ m) a,
      mul_assoc]
  · rw [map_mul, map_pow, ← ha, pow_add, mul_assoc]

/-- If all positive precision reductions factor through integral perfectoid rings,
multiplying any idempotent of D[1/p] by a p-power root of p puts it in the image of D. -/
theorem root_mul_idempotent_mem_range [IsLocalization.Away (p : D) L]
    (hk : 1 ≤ k) {t : D} (ht : t ^ (p ^ k) = p)
    (hfac : ∀ N : ℕ, ∃ (P : Type*) (_ : CommRing P) (_ : IsIntegralPerfectoid p P)
      (f : D →+* P) (g : P →+* D ⧸ span {(p : D) ^ (N + 1)}),
        g.comp f = Ideal.Quotient.mk _)
    {e : L} (he : IsIdempotentElem e) :
    algebraMap D L t * e ∈ (algebraMap D L).range := by
  obtain ⟨N, y, hy, hye⟩ := clear_idempotent (p : D) he
  obtain ⟨P, _, _, f, g, hgf⟩ := hfac N
  obtain ⟨w, hw⟩ := factored_dvd hk ht N hy f g hgf
  refine ⟨w, ?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := L) (p : D) (N + 1)).mul_left_cancel
  rw [← map_pow, ← map_mul, ← hw, map_mul, map_mul, hye, map_pow, pow_succ',
    mul_mul_mul_comm, mul_assoc]

end Descent

section Coefficients

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C]
  {p : ℕ} [hp : Fact p.Prime]

/-- Every nonunit of the valuation ring is divisible by some p-power root of p
when p is nonzero in the algebraically closed nonarchimedean field C. -/
theorem exists_root_dvd (hpC : (p : C) ≠ 0) {x : 𝒪[C]} (hx : ¬IsUnit x) :
    ∃ (k : ℕ) (t : 𝒪[C]), 1 ≤ k ∧ t ^ (p ^ k) = p ∧ t ∣ x := by
  have hxlt : ‖(x : C)‖ < 1 := by
    rw [isUnit_iff_dvd_one, Valued.integer.dvd_iff_norm_le, Subring.coe_one, norm_one,
      not_le] at hx
    exact hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hpC) hxlt
  have hq : n ≤ p ^ (n + 1) := (Nat.le_succ n).trans (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (p : C) (pow_pos hp.out.pos (n + 1))
  have hne := pow_ne_zero (n + 1) hp.out.ne_zero
  have hmem : NormedField.valuation t ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg zero_le hne).mp
    rw [← map_pow, ht]
    exact (p : 𝒪[C]).property
  refine ⟨n + 1, ⟨t, hmem⟩, Nat.succ_pos _, Subtype.ext ht, Valued.integer.dvd_iff_norm_le.mpr ?_⟩
  apply le_of_pow_le_pow_left₀ hne (norm_nonneg t)
  rw [← norm_pow t, ht]
  exact (pow_le_pow_of_le_one (norm_nonneg _) hxlt.le hq).trans hn.le

/-- With coefficients in the valuation ring, every nonunit clears the
denominator of every idempotent, for any coefficient map to D. -/
theorem nonunit_mul_idempotent_mem_range {D L : Type*} [CommRing D] [CommRing L]
    [Algebra D L] [IsLocalization.Away (p : D) L] (i : 𝒪[C] →+* D)
    (hpC : (p : C) ≠ 0) {x : 𝒪[C]} (hx : ¬IsUnit x)
    (hfac : ∀ N : ℕ, ∃ (P : Type*) (_ : CommRing P) (_ : IsIntegralPerfectoid p P)
      (f : D →+* P) (g : P →+* D ⧸ span {(p : D) ^ (N + 1)}),
        g.comp f = Ideal.Quotient.mk _)
    {e : L} (he : IsIdempotentElem e) :
    algebraMap D L (i x) * e ∈ (algebraMap D L).range := by
  obtain ⟨k, t, hk, ht, a, rfl⟩ := exists_root_dvd hpC hx
  have hit : i t ^ (p ^ k) = p := by rw [← map_pow, ht, map_natCast]
  obtain ⟨w, hw⟩ := root_mul_idempotent_mem_range hk hit hfac he
  exact ⟨i a * w, by rw [map_mul, hw, mul_comm t a, map_mul i, map_mul, mul_assoc]⟩

end Coefficients

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
