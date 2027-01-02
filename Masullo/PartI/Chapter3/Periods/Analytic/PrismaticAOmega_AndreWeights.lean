module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreApproximation
import TauCeti.RingTheory.Perfectoid.Integral.Tilt

/-!
# Diagonal weights for the explicit descent solution

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for §§2–3 of the
diagonal Frobenius argument. One factor of the localizing element clears
each equality in the reduced ring. Only powers of p are cancelled.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre.Weights

open Ideal TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {C : Type} [CommRing C] {r m : ℕ}

/-- After inverting h the weights satisfy D² = p^M D, sum to p^M,
and annihilate the differences of the corresponding p-th powers. -/
@[expose] def Relations (p M : ℕ) (h : C) (D v : Fin r → C) (u : C) : Prop :=
  let f := algebraMap C (Localization.Away h)
  (∀ j, f (D j) ^ 2 = (p : Localization.Away h) ^ M * f (D j)) ∧
  (∑ j, f (D j)) = (p : Localization.Away h) ^ M ∧
  ∀ j, f (D j) * (f (v j) ^ p - f u ^ p) = 0

section Clearing

private theorem mul_eq_of_away [IsReduced C] {h x y : C}
    (he : algebraMap C (Localization.Away h) x = algebraMap C (Localization.Away h) y) :
    h * x = h * y := by
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq h he
  rw [← sub_eq_zero, ← mul_sub]
  refine IsNilpotent.eq_zero ⟨n + 1, ?_⟩
  rw [mul_pow, pow_succ h, pow_succ' (x - y), mul_mul_mul_comm, mul_sub, hn, sub_self, zero_mul]

private theorem pow_succ_of_sq_eq {d s : C} (hd : d ^ 2 = s * d) (n : ℕ) :
    d ^ (n + 1) = s ^ n * d := by
  induction n with
  | zero => rw [pow_one, pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ d (n + 1), ih, mul_assoc, ← pow_two, hd, ← mul_assoc, ← pow_succ]

end Clearing

section Divisibility

variable {p M N : ℕ} [hp : Fact p.Prime] [IsIntegralPerfectoid p C] {π h : C}

/-- The scaled diagonal admits an exact division by p^M after multiplication
by h, even when the localization map has a kernel. -/
theorem pow_dvd_mul_of_sq_eq (hr : (p : C) ∈ C⁰) (hπ : π ^ p = p)
    (hh : (p : C) ∣ h ^ N) {d : C}
    (hd : let f := algebraMap C (Localization.Away h)
          f d ^ 2 = (p : Localization.Away h) ^ M * f d) :
    (p : C) ^ M ∣ h * d := by
  have : IsReduced C := isReduced hr hπ
  -- Choose q = p^(N*M) so h^(q-1) supplies the missing factor p^M.
  apply pow_dvd_of_pow_dvd_pow hr hπ (k := N * M)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (N * M) hp.out.ne_zero)
  have hlt : N * M < p ^ (N * M) := Nat.lt_pow_self hp.out.one_lt
  rw [hn] at hlt
  have hv : (p : C) ^ M ∣ h ^ n := by
    have hv₀ := pow_dvd_pow_of_dvd hh M
    rw [← pow_mul] at hv₀
    exact hv₀.trans (pow_dvd_pow h (Nat.lt_succ_iff.mp hlt))
  have he : h * d ^ (n + 1) = h * (((p : C) ^ M) ^ n * d) := by
    apply mul_eq_of_away
    rw [map_pow, map_mul, map_pow, map_pow, map_natCast]
    exact pow_succ_of_sq_eq hd n
  rw [hn, pow_mul, pow_succ ((p : C) ^ M), mul_pow, pow_succ h, mul_assoc, he,
    mul_left_comm h, mul_left_comm (h ^ n)]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hv _)

/-- Compare the p-th powers of the two products directly. This avoids
a parity assumption on p when passing to the difference of roots. -/
private theorem root_dvd_sub (hπ : π ^ p = p) {H v u : C}
    (he : H * (v ^ p - u ^ p) = 0) : π ∣ H * v - H * u := by
  have : IsAdicComplete (span {π} ^ p) C := by
    rw [span_singleton_pow, hπ]
    infer_instance
  have : IsAdicComplete (span {π}) C := .of_pow hp.out.ne_zero
  have hpow : (H * v) ^ p = (H * u) ^ p := by
    rw [mul_pow, mul_pow, ← sub_eq_zero, ← mul_sub]
    exact pow_mul_eq_zero_of_le hp.out.pos (by rw [pow_one, he])
  apply mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  apply IsIntegralPerfectoid.frobeniusModPow_injective hπ.dvd
  rw [frobeniusModPow_mk, frobeniusModPow_mk, hpow]

/-- After multiplication by h, the weighted sum of the roots agrees
with p^M times the selected root modulo p^M π. -/
theorem dvd_weighted_sum_sub (hr : (p : C) ∈ C⁰) (hπ : π ^ p = p)
    (hh : (p : C) ∣ h ^ N) {D v : Fin r → C} {u : C}
    (hD : Relations p M h D v u) :
    (p : C) ^ M * π ∣ h * (∑ j, D j * v j) - (p : C) ^ M * h * u := by
  have : IsReduced C := isReduced hr hπ
  obtain ⟨hsq, hs, he⟩ := hD
  have hsum : h * (∑ j, D j) = h * (p : C) ^ M := by
    apply mul_eq_of_away
    rw [map_sum, map_pow, map_natCast]
    exact hs
  -- Keep h on the sum and divide only the individual weights.
  rw [mul_comm _ h, ← hsum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  obtain ⟨H, hH⟩ := pow_dvd_mul_of_sq_eq hr hπ hh (hsq j)
  have hj : h * (D j * (v j ^ p - u ^ p)) = h * 0 := by
    apply mul_eq_of_away
    rw [map_mul, map_sub, map_pow, map_pow, map_zero]
    exact he j
  rw [← mul_assoc, hH, mul_assoc, mul_zero,
    mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hr M)] at hj
  rw [← mul_assoc, hH, mul_assoc, mul_assoc, ← mul_sub]
  exact mul_dvd_mul_left _ (root_dvd_sub hπ hj)

end Divisibility

variable {ι : Type} [Fintype ι]

/-- The common solution vector uses only one copy of the splitting data.
Each coefficient carries the full L-th power from the partition. -/
@[expose] def t (L : ℕ) (a : Fin m → Fin m → C) (α h : ι → C)
    (ν : ι → Fin r → Fin m → C) (u : ι → Fin r → C) (k : Fin m) : C :=
  ∑ j, α j * h j ^ L * ∑ b, (∑ l, a k l * ν j b l) * u j b

/-- The solution vector commutes with any ring map, in particular the
map into the second factor of the completed tensor square. -/
theorem map_t {B : Type} [CommRing B] (f : C →+* B) (L : ℕ)
    (a : Fin m → Fin m → C) (α h : ι → C)
    (ν : ι → Fin r → Fin m → C) (u : ι → Fin r → C) (k : Fin m) :
    f (t L a α h ν u k) =
      t L (fun k l ↦ f (a k l)) (fun j ↦ f (α j)) (fun j ↦ f (h j))
        (fun j b l ↦ f (ν j b l)) (fun j b ↦ f (u j b)) k := by
  simp only [t, map_sum, map_mul, map_pow]

section Regrouping

private theorem sum_mul_t (L : ℕ) (a : Fin m → Fin m → C) (α h : ι → C)
    (ν : ι → Fin r → Fin m → C) (u : ι → Fin r → C) (x : Fin m → C) :
    (∑ k, x k * t L a α h ν u k) =
      ∑ j, α j * h j ^ L * ∑ b, (∑ k, ∑ l, a k l * x k * ν j b l) * u j b := by
  simp only [t, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl

/-- Reserve one factor of h j for the overlap and weight its congruence
by the remaining L - 1 factors. -/
private theorem dvd_partition_sub {L : ℕ} (hL : 1 ≤ L) {α h : ι → C}
    {lam d w z u : C} (hlam : ∑ j, α j * h j ^ L = lam) (s : ι → C)
    (hs : ∀ j, d ∣ w * h j * s j - z * (w * h j) * u) :
    d ∣ w * (∑ j, α j * h j ^ L * s j) - z * w * lam * u := by
  rw [← hlam, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have hpow : h j ^ L = h j ^ (L - 1) * h j := by
    rw [← pow_succ, Nat.sub_add_cancel hL]
  calc
    _ ∣ α j * h j ^ (L - 1) * (w * h j * s j - z * (w * h j) * u) := (hs j).mul_left _
    _ = _ := by
      rw [mul_sub, hpow]
      congr 1 <;> ac_rfl

end Regrouping

/-- Every row in the first copy satisfies the required congruence with
the same vector t in the second copy. The matrix a is common to both. -/
theorem dvd_sum_mul_t_sub {p M L : ℕ} [Fact p.Prime] [IsIntegralPerfectoid p C]
    {π lam : C} (hr : (p : C) ∈ C⁰) (hπ : π ^ p = p) (hL : 1 ≤ L)
    (a : Fin m → Fin m → C) (h h₂ α₂ : ι → C)
    (ν ν₂ : ι → Fin r → Fin m → C) (u u₂ : ι → Fin r → C)
    (hlam : ∑ j, α₂ j * h₂ j ^ L = lam)
    (hh : ∀ i j, ∃ N : ℕ, (p : C) ∣ (h i * h₂ j) ^ N)
    (hD : ∀ i c j, Relations p M (h i * h₂ j)
      (fun b ↦ ∑ k, ∑ l, a k l * ν i c k * ν₂ j b l) (u₂ j) (u i c))
    (i : ι) (c : Fin r) :
    (p : C) ^ M * π ∣ h i * (∑ k, ν i c k * t L a α₂ h₂ ν₂ u₂ k) -
      (p : C) ^ M * h i * lam * u i c := by
  rw [sum_mul_t]
  apply dvd_partition_sub hL hlam
  intro j
  obtain ⟨_, hj⟩ := hh i j
  exact dvd_weighted_sum_sub hr hπ hj (hD i c j)

end Masullo.Foundations.PrismaticSite.AOmega.Andre.Weights
