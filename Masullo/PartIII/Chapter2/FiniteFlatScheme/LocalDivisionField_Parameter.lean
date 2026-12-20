/-
The Frobenius eigenvector lifting calculation is adapted from Tau Ceti.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Parameter_Imports

/-! Complete, Part III, Chapter 2, pp. 273 and 279.
Primary parameters for a relative Frobenius and for a unit multiple of its derivative.
The coefficient argument also gives uniqueness with prescribed linear term.
The polynomial and conjugacy calculations follow OrbitDescent/Uniformizer,
which depends on the local reciprocity theorem. Here the two linear coefficients
may differ by a unit, and the derivative of the conjugating series is prescribed.
-/

noncomputable section
namespace Masullo.ADIII.RelativeParameter
open IsLocalRing

section PrimaryPolynomial

variable {R : Type*} [CommRing R]

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279, with Appendix A, Definition A.1, (ADIII A.1.1). The
primary division polynomials in the relative Lubin–Tate parameter f(T) = πT + T^q:
P_0 = T and P_{j+1} = τ^j(π) P_j + P_j^q. -/
private def primaryDivisionPoly (π : R) (τ : R ≃+* R) (q : ℕ) : ℕ → Polynomial R
  | 0 => Polynomial.X
  | j + 1 => Polynomial.C ((τ ^ j) π) * primaryDivisionPoly π τ q j +
      primaryDivisionPoly π τ q j ^ q

/-- Paper: ADIII (A.1.1). P_0 = T. -/
private theorem primaryDivisionPoly_zero (π : R) (τ : R ≃+* R) (q : ℕ) :
    primaryDivisionPoly π τ q 0 = Polynomial.X :=
  rfl

/-- Paper: ADIII (A.1.1). P_{j+1} = τ^j(π) P_j + P_j^q. -/
private theorem primaryDivisionPoly_succ (π : R) (τ : R ≃+* R) (q j : ℕ) :
    primaryDivisionPoly π τ q (j + 1) =
      Polynomial.C ((τ ^ j) π) * primaryDivisionPoly π τ q j + primaryDivisionPoly π τ q j ^ q :=
  rfl

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. The quotient P_m/P_{m-1} =
σ_v^{m-1}(π_v) + P_{m-1}(T)^{q_v-1}, here with index n = m - 1. -/
private def primitiveDivisionPoly (π : R) (τ : R ≃+* R) (q n : ℕ) : Polynomial R :=
  Polynomial.C ((τ ^ n) π) + primaryDivisionPoly π τ q n ^ (q - 1)

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. P_m = P_{m-1} · (σ_v^{m-1}(π_v) + P_{m-1}^{q-1})
for q ≥ 1, i.e. (9.3.2) as an identity of polynomials. -/
private theorem primaryDivisionPoly_succ_eq_mul (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    primaryDivisionPoly π τ q (n + 1) =
      primaryDivisionPoly π τ q n * primitiveDivisionPoly π τ q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [primaryDivisionPoly_succ, primitiveDivisionPoly, Nat.add_sub_cancel_left, pow_add, pow_one,
    mul_add, mul_comm]

end PrimaryPolynomial

section PrimaryHelpers

variable {R : Type*} [CommRing R]

/-- P_n is monic of degree q^n for q ≥ 2. -/
private theorem primary_monic [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) :
    (primaryDivisionPoly π τ q n).Monic ∧ (primaryDivisionPoly π τ q n).natDegree = q ^ n := by
  induction n with
  | zero =>
    exact ⟨Polynomial.monic_X, by rw [primaryDivisionPoly_zero, Polynomial.natDegree_X, pow_zero]⟩
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have hpow : (primaryDivisionPoly π τ q n ^ q).Monic := hm.pow q
    have hpd : (primaryDivisionPoly π τ q n ^ q).natDegree = q ^ (n + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ']
    have hlt : (Polynomial.C ((τ ^ n) π) * primaryDivisionPoly π τ q n).degree <
        (primaryDivisionPoly π τ q n ^ q).degree := by
      apply Polynomial.degree_lt_degree
      rw [hpd]
      calc (Polynomial.C ((τ ^ n) π) * primaryDivisionPoly π τ q n).natDegree
          ≤ (primaryDivisionPoly π τ q n).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = q ^ n := hd
        _ < q ^ (n + 1) := Nat.pow_lt_pow_right hq (Nat.lt_succ_self n)
    rw [primaryDivisionPoly_succ]
    exact ⟨hpow.add_of_right hlt,
      by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hpd]⟩

/-- The quotient (9.3.2) is monic of degree q^n (q − 1) for q ≥ 2. -/
private theorem primitive_monic [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) :
    (primitiveDivisionPoly π τ q n).Monic ∧
      (primitiveDivisionPoly π τ q n).natDegree = q ^ n * (q - 1) := by
  obtain ⟨hm, hd⟩ := primary_monic π τ hq n
  have hpow : (primaryDivisionPoly π τ q n ^ (q - 1)).Monic := hm.pow _
  have hpd : (primaryDivisionPoly π τ q n ^ (q - 1)).natDegree = q ^ n * (q - 1) := by
    rw [hm.natDegree_pow, hd, mul_comm]
  have hlt : (Polynomial.C ((τ ^ n) π)).degree <
      (primaryDivisionPoly π τ q n ^ (q - 1)).degree := by
    apply Polynomial.degree_lt_degree
    rw [hpd, Polynomial.natDegree_C]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  rw [primitiveDivisionPoly]
  exact ⟨hpow.add_of_right hlt,
    by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hpd]⟩

/-- P_n(0) = 0 for q ≥ 1. -/
private theorem primary_eval_zero (π : R) (τ : R ≃+* R) {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (primaryDivisionPoly π τ q n).eval 0 = 0 := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, Polynomial.eval_X]
  | succ n ih =>
    rw [primaryDivisionPoly_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      ih, mul_zero, zero_pow hq, add_zero]

/-- P_n ≡ T^{q^n} modulo an ideal containing all conjugates τ^j(π). -/
private theorem primary_map_mk (π : R) (τ : R ≃+* R) (q : ℕ) (I : Ideal R)
    (hπ : ∀ j, (τ ^ j) π ∈ I) (n : ℕ) :
    (primaryDivisionPoly π τ q n).map (Ideal.Quotient.mk I) = Polynomial.X ^ (q ^ n) := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, Polynomial.map_X, pow_zero, pow_one]
  | succ n ih =>
    rw [primaryDivisionPoly_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, ih, Ideal.Quotient.eq_zero_iff_mem.mpr (hπ n), map_zero, zero_mul,
      zero_add, ← pow_mul, ← pow_succ]

/-- The quotient (9.3.2) is Eisenstein at an ideal containing the conjugates of π whose square
does not contain τ^n(π). -/
private theorem primitive_isEisensteinAt [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ}
    (hq : 2 ≤ q) (I : Ideal R) (hI : I ≠ ⊤) (hπ : ∀ j, (τ ^ j) π ∈ I) (n : ℕ)
    (hn : (τ ^ n) π ∉ I ^ 2) : (primitiveDivisionPoly π τ q n).IsEisensteinAt I := by
  obtain ⟨hm, hd⟩ := primitive_monic π τ hq n
  refine hm.isEisensteinAt_of_mem_of_notMem hI (fun {k} hk ↦ ?_) ?_
  · rw [hd] at hk
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, primitiveDivisionPoly,
      Polynomial.map_add, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (hπ n), map_zero,
      zero_add, Polynomial.map_pow, primary_map_mk π τ q I hπ n, ← pow_mul,
      Polynomial.coeff_X_pow]
    simp only [hk.ne, ↓reduceIte]
  · rw [Polynomial.coeff_zero_eq_eval_zero, primitiveDivisionPoly, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_pow, primary_eval_zero π τ (by omega) n,
      zero_pow (by omega), add_zero]
    exact hn

/-- An irreducible element of a discrete valuation ring is not in the square of the maximal
ideal. -/
private theorem irreducible_notMem_sq [IsDomain R] [IsDiscreteValuationRing R] {x : R}
    (hx : Irreducible x) : x ∉ IsLocalRing.maximalIdeal R ^ 2 := by
  rw [hx.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨y, hy⟩
  apply hx.not_isUnit
  have h1 : x * 1 = x * (x * y) := by rw [mul_one, ← mul_assoc, ← sq]; exact hy
  exact IsUnit.of_mul_eq_one y (mul_left_cancel₀ hx.ne_zero h1).symm

end PrimaryHelpers

section PrimaryConjugacy

open PowerSeries

variable {R : Type*} [CommRing R]

/-- A twisted affine equation x = d + c τ(x) with c topologically nilpotent has a solution in an
adically complete ring. -/
private theorem fixed_point (I : Ideal R) [IsAdicComplete I R] (τ : R →+* R)
    (hτ : I ≤ I.comap τ) {c : R} (hc : c ∈ I) (d : R) : ∃ x, x = d + c * τ x := by
  let s : ℕ → R := fun n ↦ Nat.rec 0 (fun _ y ↦ d + c * τ y) n
  have hs (n : ℕ) : s (n + 1) = d + c * τ (s n) := rfl
  have hτn (n : ℕ) {x : R} (hx : x ∈ I ^ n) : τ x ∈ I ^ n :=
    Ideal.le_comap_pow τ n (Ideal.pow_right_mono hτ n hx)
  have hstep (n : ℕ) : s (n + 1) - s n ∈ I ^ n := by
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      have he : s (n + 1 + 1) - s (n + 1) = c * τ (s (n + 1) - s n) := by
        rw [hs (n + 1), map_sub, mul_sub]
        nth_rewrite 2 [hs n]
        ring
      rw [he, pow_succ']
      exact Ideal.mul_mem_mul hc (hτn n ih)
  have hmod (n : ℕ) (x y : R) : x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := s) (by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact SModEq.rfl
    | succ n hn ih =>
      refine ih.trans (SModEq.symm ?_)
      rw [hmod]
      exact Ideal.pow_le_pow_right hn (hstep n))
  refine ⟨L, sub_eq_zero.mp (IsHausdorff.haus (I := I) inferInstance _ fun n ↦ ?_)⟩
  rw [hmod, sub_zero]
  have h1 := (hmod _ _ _).mp (hL (n + 1))
  have h2 := Ideal.mul_mem_mul hc (hτn n ((hmod _ _ _).mp (hL n)))
  rw [← pow_succ'] at h2
  have he : L - (d + c * τ L) = c * τ (s n - L) - (s (n + 1) - L) := by
    rw [hs, map_sub]
    ring
  rw [he]
  exact Ideal.pow_le_pow_right n.le_succ (sub_mem h2 h1)

/-- The defect u^τ(A) − (πu + u^q) of the twisted conjugacy equation. -/
private def defect (π : R) (τ : R →+* R) (q : ℕ) (A u : R⟦X⟧) : R⟦X⟧ :=
  (u.map τ).subst A - (C π * u + u ^ q)

/-- Changing u in degrees ≥ n changes the defect in degrees ≥ n. -/
private theorem defect_congr (π : R) (τ : R →+* R) (q : ℕ) {A : R⟦X⟧}
    (hA : constantCoeff A = 0) {u u' : R⟦X⟧} {n : ℕ} (h : X ^ n ∣ u - u') :
    X ^ n ∣ defect π τ q A u - defect π τ q A u' := by
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  have he : defect π τ q A u - defect π τ q A u' =
      ((u - u').map τ).subst A - (C π * (u - u') + (u ^ q - u' ^ q)) := by
    rw [defect, defect, map_sub, subst_sub hs]
    ring
  rw [he]
  refine dvd_sub ?_ (dvd_add (h.mul_left _) (h.trans (sub_dvd_pow_sub_pow _ _ _)))
  obtain ⟨y, hy⟩ := h
  rw [hy, map_mul, map_pow, map_X, subst_mul hs, subst_pow hs, subst_X hs]
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hA) n).mul_right _

/-- Adding xT^n to u changes the degree-n coefficient of the defect by π^n τ(x) − μx. -/
private theorem defect_coeff_add {π μ : R} (τ : R →+* R) {q : ℕ} (hq : 2 ≤ q) {A u : R⟦X⟧}
    (hA : constantCoeff A = 0) (hA' : coeff 1 A = π) (hu : constantCoeff u = 0) {n : ℕ}
    (hn : 1 ≤ n) (x : R) :
    coeff n (defect μ τ q A (u + C x * X ^ n)) =
      coeff n (defect μ τ q A u) + (π ^ n * τ x - μ * x) := by
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  let y := C x * (X : R⟦X⟧) ^ n
  have hy : constantCoeff y = 0 := by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  have hpow : coeff n ((u + y) ^ q - u ^ q) = 0 := by
    have hg := (Commute.all (u + y) u).mul_geom_sum₂ q
    rw [add_sub_cancel_left] at hg
    have hz : X ∣ ∑ i ∈ Finset.range q, (u + y) ^ i * u ^ (q - 1 - i) := by
      rw [X_dvd_iff, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_mul, map_pow, map_pow, map_add, hu, hy, add_zero, ← pow_add]
      exact zero_pow (by have := Finset.mem_range.mp hi; omega)
    obtain ⟨z, hz⟩ := hz
    rw [← hg, hz, show y * (X * z) = X ^ (n + 1) * (C x * z) by simp only [y]; ring,
      coeff_X_pow_mul', ite_eq_right (by omega)]
  have hAn : coeff n (A ^ n) = π ^ n := by
    obtain ⟨z, rfl⟩ := X_dvd_iff.mpr hA
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hA'
    rw [mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply,
      map_pow, ← hA']
  have he : defect μ τ q A (u + y) = defect μ τ q A u +
      (C (τ x) * A ^ n - C μ * y - ((u + y) ^ q - u ^ q)) := by
    rw [defect, defect, map_add, subst_add hs]
    have : (y.map τ).subst A = C (τ x) * A ^ n := by
      rw [map_mul, map_pow, map_X, map_C, subst_mul hs, subst_pow hs, subst_X hs, subst_C]
      rfl
    rw [this]
    ring
  change coeff n (defect μ τ q A (u + y)) = _
  rw [he, map_add, map_sub, map_sub, hpow, sub_zero, coeff_C_mul, hAn, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_self, mul_one, mul_comm (τ x)]

/-- The twisted conjugacy equation u^τ(A(T)) = πv u(T) + u(T)^q has a solution u = cT + ⋯ when π
divides every defect: the coefficients are found one at a time from x = d + π^k v⁻¹ τ(x). -/
private theorem exists_conjugacy {π : R} [IsAdicComplete (Ideal.span {π}) R]
    (τ : R →+* R) (v : Rˣ) (c : R) (hc : τ c = v * c) (hτ : π ∣ τ π) {q : ℕ} (hq : 2 ≤ q) {A : R⟦X⟧}
    (hA : constantCoeff A = 0) (hA' : coeff 1 A = π)
    (hd : ∀ (u : R⟦X⟧) (n : ℕ), π * (v : R) ∣ coeff n (defect (π * v) τ q A u)) :
    ∃ u : R⟦X⟧, constantCoeff u = 0 ∧ coeff 1 u = c ∧
      (u.map τ).subst A = C (π * v) * u + u ^ q := by
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  have hI : Ideal.span {π} ≤ (Ideal.span {π}).comap τ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact hτ
  have step (n : ℕ) (u : R⟦X⟧) (hu : constantCoeff u = 0)
      (hn : X ^ (n + 2) ∣ defect (π * v) τ q A u) :
      ∃ x : R, X ^ (n + 3) ∣ defect (π * v) τ q A (u + C x * X ^ (n + 2)) := by
    obtain ⟨d, hd'⟩ := hd u (n + 2)
    obtain ⟨x, hx⟩ := fixed_point (Ideal.span {π}) τ hI (c := π ^ (n + 1) * (↑v⁻¹ : R))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self π) _ n.succ_pos)) d
    refine ⟨x, X_pow_dvd_iff.mpr fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · have h := defect_congr (π * v) τ q hA (u := u + C x * X ^ (n + 2)) (u' := u) (n := n + 2)
        (by rw [add_sub_cancel_left]; exact dvd_mul_left _ _)
      have h' := X_pow_dvd_iff.mp ((dvd_sub_left hn).mp h) m hm
      exact h'
    · rw [defect_coeff_add τ hq hA hA' hu (by omega), hd']
      have hv := Units.mul_inv v
      linear_combination (-π * (v : R)) * hx - π ^ (n + 2) * τ x * hv
  choose! f hf using step
  let S : ℕ → R⟦X⟧ := fun n ↦ Nat.rec (C c * X) (fun k u ↦ u + C (f k u) * X ^ (k + 2)) n
  have hS (n : ℕ) : S (n + 1) = S n + C (f n (S n)) * X ^ (n + 2) := rfl
  have hS' (n : ℕ) : constantCoeff (S n) = 0 ∧ X ^ (n + 2) ∣ defect (π * v) τ q A (S n) := by
    induction n with
    | zero =>
      refine ⟨by change constantCoeff (C c * X) = 0; rw [map_mul, constantCoeff_X, mul_zero],
        X_pow_dvd_iff.mpr fun m hm ↦ ?_⟩
      change coeff m (defect (π * v) τ q A (C c * X)) = 0
      rw [defect, map_mul, map_C, map_X, subst_mul hs, subst_C, subst_X hs, map_sub,
        map_add, coeff_C_mul, coeff_C_mul]
      change coeff m (C (τ c) * A) - (_ + coeff m ((C c * X) ^ q)) = 0
      rw [coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul,
        coeff_X_pow, ite_eq_right (by omega), mul_zero, add_zero, coeff_X]

      interval_cases m
      · rw [coeff_zero_eq_constantCoeff_apply, hA, ite_eq_right zero_ne_one, mul_zero,
          mul_zero, mul_zero, sub_self]
      · rw [hA', ite_eq_left rfl, mul_one, hc]
        ring
    | succ n ih =>
      refine ⟨?_, hS n ▸ hf n (S n) ih.1 ih.2⟩
      rw [hS, map_add, ih.1, map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero,
        add_zero]
  have hdvd (n k : ℕ) : X ^ (n + 2) ∣ S (n + k) - S n := by
    induction k with
    | zero => rw [add_zero, sub_self]; exact dvd_zero _
    | succ k ih =>
      rw [← add_assoc, hS, add_sub_right_comm]
      exact dvd_add ih ((pow_dvd_pow _ (by omega)).mul_left _)
  let u : R⟦X⟧ := mk fun n ↦ coeff n (S n)
  have hu (n : ℕ) : X ^ n ∣ u - S n := by
    refine X_pow_dvd_iff.mpr fun m hm ↦ ?_
    rw [map_sub, coeff_mk]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have h := X_pow_dvd_iff.mp (hdvd m (k + 1)) m (by omega)
    rw [map_sub, sub_eq_zero, ← add_assoc] at h
    rw [h, sub_self]
  refine ⟨u, ?_, ?_, sub_eq_zero.mp (PowerSeries.ext fun n ↦ ?_)⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply,
      (hS' 0).1]
  · rw [coeff_mk, show S 1 = _ from hS 0, map_add, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), mul_zero, add_zero]
    change coeff 1 (C c * X) = c
    rw [coeff_C_mul, coeff_one_X, mul_one]
  · have h1 := X_pow_dvd_iff.mp (defect_congr (π * v) τ q hA (hu (n + 1))) n n.lt_succ_self
    rw [map_sub, X_pow_dvd_iff.mp (hS' (n + 1)).2 n (by omega), sub_zero] at h1
    rw [map_zero]
    exact h1

/-- If A reduces to T^q and τ lifts the q-power map in characteristic p, with q a power of p,
then u^τ(A) ≡ u^q. -/
private theorem reduction_subst {k : Type*} [CommRing k] (r : R →+* k) (τ : R →+* R) {p f : ℕ}
    [Fact p.Prime] [CharP k p] (hτ : ∀ x, r (τ x) = r x ^ p ^ f) {A : R⟦X⟧}
    (hA : constantCoeff A = 0) (hA' : A.map r = X ^ p ^ f) (u : R⟦X⟧) :
    PowerSeries.map r ((u.map τ).subst A) = (u.map r) ^ p ^ f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  have h1 : PowerSeries.map r ((u.map τ).subst A) = ((u.map τ).map r).subst (A.map r) :=
    map_subst hs _
  have h2 : (u.map τ).map r = (u.map r).map (iterateFrobenius k p f) := by
    ext n
    rw [coeff_map, coeff_map, coeff_map, coeff_map, hτ, iterateFrobenius_def]
  rw [h1, h2, hA', ← expand_apply (p ^ f) (pow_ne_zero f hp), ← map_expand,
    map_iterateFrobenius_expand p hp]

/-- The primary polynomials iterate the twists of f(T) = πT + T^q: if u^τ(A) = f(u) and B_n is
the n-th twisted iterate of A, then P_n(u) = u^{τ^n}(B_n). -/
private theorem primary_subst {π : R} (τ : R ≃+* R) (q : ℕ) {A u : R⟦X⟧}
    (hA : constantCoeff A = 0) (hu : constantCoeff u = 0)
    (h : (u.map (τ : R →+* R)).subst A = C π * u + u ^ q) {B : ℕ → R⟦X⟧} (hB0 : B 0 = X)
    (hB : ∀ n, constantCoeff (B n) = 0)
    (hBs : ∀ n, B (n + 1) = (A.map ((τ ^ n : R ≃+* R) : R →+* R)).subst (B n)) (n : ℕ) :
    (primaryDivisionPoly π τ q n : R⟦X⟧).subst u =
      (u.map ((τ ^ n : R ≃+* R) : R →+* R)).subst (B n) := by
  have hsu : HasSubst u := .of_constantCoeff_zero' hu
  have hsA : HasSubst A := .of_constantCoeff_zero' hA
  induction n with
  | zero =>
    have he : ((τ ^ 0 : R ≃+* R) : R →+* R) = RingHom.id R := rfl
    rw [primaryDivisionPoly_zero, Polynomial.coe_X, subst_X hsu, hB0, he, map_id, X_subst]
    rfl
  | succ n ih =>
    have hsB : HasSubst (B n) := .of_constantCoeff_zero' (hB n)
    let t : R →+* R := ((τ ^ n : R ≃+* R) : R →+* R)
    have hsA' : HasSubst (A.map t) := .of_constantCoeff_zero' (by
      rw [constantCoeff_map, hA, map_zero])
    have ht : ((τ ^ (n + 1) : R ≃+* R) : R →+* R) = t.comp (τ : R →+* R) := by
      ext x
      rw [pow_succ]
      rfl
    have hm : (u.map (t.comp (τ : R →+* R))).subst (A.map t) = C (t π) * u.map t + u.map t ^ q := by
      have h'' : PowerSeries.map t ((u.map (τ : R →+* R)).subst A) =
        ((u.map (τ : R →+* R)).map t).subst (A.map t) := map_subst hsA _
      have h' := congrArg (PowerSeries.map t) h
      rw [h'', map_add, map_mul, map_pow, map_C] at h'
      rw [map_comp]
      exact h'
    rw [primaryDivisionPoly_succ, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, subst_add hsu, subst_mul hsu, subst_pow hsu, ih, hBs, ht,
      ← subst_comp_subst_apply hsA' hsB, hm, subst_add hsB, subst_mul hsB, subst_pow hsB,
      subst_C, subst_C]
    rfl

/-- Two solutions with a common tangent agree. At the first differing degree the
linearized equation would increase the valuation of a nonzero coefficient. -/
private theorem conjugacy_unique [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R} (hp : Irreducible π) (τ : R ≃+* R)
    (v : Rˣ) {q : ℕ} (hq : 2 ≤ q) {A u w : R⟦X⟧} (hA : constantCoeff A = 0)
    (hA' : coeff 1 A = π) (hu : constantCoeff u = 0) (hw : constantCoeff w = 0)
    (hc : coeff 1 u = coeff 1 w)
    (fu : (u.map τ.toRingHom).subst A = C (π * v) * u + u ^ q)
    (fw : (w.map τ.toRingHom).subst A = C (π * v) * w + w ^ q) : u = w := by
  have hd (n : ℕ) : X ^ (n + 2) ∣ w - u := by
    induction n with
    | zero =>
      refine X_pow_dvd_iff.mpr fun m hm ↦ ?_
      rw [map_sub, sub_eq_zero]
      interval_cases m
      · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hu, hw]
      · exact hc.symm
    | succ n ih =>
      let x := coeff (n + 2) (w - u)
      have hn : X ^ (n + 3) ∣ w - (u + C x * X ^ (n + 2)) := by
        refine X_pow_dvd_iff.mpr fun m hm ↦ ?_
        rw [← sub_sub, map_sub, coeff_C_mul, coeff_X_pow]
        split
        · subst m; rw [mul_one, sub_self]
        · rw [X_pow_dvd_iff.mp ih m (by omega), mul_zero, sub_zero]
      have h := X_pow_dvd_iff.mp (defect_congr (π * v) τ.toRingHom q hA hn) (n+2) (by omega)
      have hu' : defect (π * v) τ.toRingHom q A u = 0 := sub_eq_zero.mpr fu
      have hw' : defect (π * v) τ.toRingHom q A w = 0 := sub_eq_zero.mpr fw
      rw [map_sub, defect_coeff_add _ hq hA hA' hu (by omega), hu', hw', map_zero,
        zero_add, zero_sub, neg_eq_zero, sub_eq_zero, pow_succ', mul_assoc, mul_assoc,
        mul_right_inj' hp.ne_zero] at h
      have hx : x = 0 := by
        refine IsHausdorff.haus (I := maximalIdeal R) inferInstance _ fun k ↦ ?_
        rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
        induction k with
        | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ k hk =>
          have ht : maximalIdeal R ≤ (maximalIdeal R).comap τ.toRingHom := by
            exact Ideal.map_le_iff_le_comap.mp (map_ringEquiv_maximalIdeal τ).le
          have htk := Ideal.le_comap_pow τ.toRingHom k (Ideal.pow_right_mono ht k hk)
          have hv : (v : R) * x ∈ maximalIdeal R ^ (k + 1) := by
            rw [← h, pow_succ']
            exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _
              ((mem_maximalIdeal _).mpr hp.not_isUnit) _ (by omega)) htk
          simpa only [← mul_assoc, Units.inv_mul, one_mul] using
            Ideal.mul_mem_left _ (↑v⁻¹ : R) hv
      rw [hx, map_zero, zero_mul, add_zero] at hn
      exact hn
  exact PowerSeries.ext fun n ↦ (sub_eq_zero.mp
    ((map_sub (coeff n) w u).symm.trans (X_pow_dvd_iff.mp (hd n) n (by omega)))).symm

/-- An intertwiner for the primary polynomial with linear coefficient πv. -/
private theorem change_parameter [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R} (hp : Irreducible π)
    (σ : R ≃+* R) (v : Rˣ) (c : R) (hc : σ c = v * c)
    {q p l : ℕ} [Fact p.Prime] [CharP (ResidueField R) p] (hq : 2 ≤ q) (hql : q = p ^ l)
    (hσ : ∀ x, residue R (σ x) = residue R x ^ q)
    {A : R⟦X⟧} (hA : constantCoeff A = 0) (hA' : coeff 1 A = π)
    (hr : A.map (residue R) = X ^ q) :
    ∃ h : R⟦X⟧, constantCoeff h = 0 ∧ coeff 1 h = c ∧
      (h.map σ.toRingHom).subst A = C (π * v) * h + h ^ q := by
  have : IsAdicComplete (Ideal.span {π}) R := hp.maximalIdeal_eq ▸ inferInstance
  have hv : π ∣ σ.toRingHom π := (hp.residue_eq_zero_iff_dvd _).mp
    ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr (hp.map σ.toMulEquiv).not_isUnit))
  refine exists_conjugacy σ.toRingHom v c hc hv hq hA hA' fun u n ↦ ?_
  subst q
  have he := reduction_subst (residue R) σ.toRingHom (f := l) hσ hA hr u
  have hπ : Irreducible (π * (v : R)) := (irreducible_mul_units v).mpr hp
  rw [← hπ.residue_eq_zero_iff_dvd, ← coeff_map, defect, map_sub, he, map_add, map_mul,
    map_pow, PowerSeries.map_C, (hπ.residue_eq_zero_iff_dvd _).mpr dvd_rfl, map_zero,
    zero_mul, zero_add, sub_self, map_zero]

/-- Uniqueness identifies the Frobenius twist with precomposition by a scalar series
having the required derivative. -/
public theorem comparison [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R} (hp : Irreducible π)
    (σ : R ≃+* R) (v : Rˣ) (c : R) (hc : σ c = v * c)
    {q p l : ℕ} [Fact p.Prime] [CharP (ResidueField R) p] (hq : 2 ≤ q) (hql : q = p ^ l)
    (hσ : ∀ x, residue R (σ x) = residue R x ^ q)
    {A : R⟦X⟧} (hA : constantCoeff A = 0) (hA' : coeff 1 A = π)
    (hr : A.map (residue R) = X ^ q) (n : ℕ) (hπ : (σ ^ n) (π * v) = π * v)
    (hAn : A.map (σ ^ n).toRingHom = A)
    {s : R⟦X⟧} (hs : constantCoeff s = 0) (hs' : (σ ^ n) c = c * coeff 1 s)
    (hsA : A.subst s = (s.map σ.toRingHom).subst A) :
    ∃ h : R⟦X⟧, constantCoeff h = 0 ∧ coeff 1 h = c ∧
      (h.map σ.toRingHom).subst A = C (π * v) * h + h ^ q ∧
      h.map (σ ^ n).toRingHom = h.subst s := by
  obtain ⟨h, h0, h1, he⟩ := change_parameter hp σ v c hc hq hql hσ hA hA' hr
  refine ⟨h, h0, h1, he, conjugacy_unique hp σ v hq hA hA' ?_ ?_ ?_ ?_ ?_⟩
  · rw [constantCoeff_map, h0, map_zero]
  · rw [constantCoeff_subst_of_constantCoeff_zero' hs, h0, map_zero]
  · rw [coeff_map, coeff_one_subst hs, h1, Algebra.algebraMap_self_apply]
    exact hs'
  · have hm := congrArg (PowerSeries.map (σ ^ n).toRingHom) he
    have hmap : PowerSeries.map (σ ^ n).toRingHom ((h.map σ.toRingHom).subst A) =
        ((h.map σ.toRingHom).map (σ ^ n).toRingHom).subst (A.map (σ ^ n).toRingHom) :=
      PowerSeries.map_subst (.of_constantCoeff_zero' hA) _
    have hh : (h.map σ.toRingHom).map (σ ^ n).toRingHom =
        (h.map (σ ^ n).toRingHom).map σ.toRingHom := by
      ext k
      simp only [coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      exact DFunLike.congr_fun ((pow_succ σ n).symm.trans (pow_succ' σ n)) _
    rw [hmap, hAn, hh, map_add, map_mul, map_pow, PowerSeries.map_C,
      show (σ ^ n).toRingHom (π * v) = π * v from hπ] at hm
    exact hm
  · have hs₀ : HasSubst s := .of_constantCoeff_zero' hs
    have hA₀ : HasSubst A := .of_constantCoeff_zero' hA
    have hsσ : HasSubst (s.map σ.toRingHom) :=
      .of_constantCoeff_zero' (by rw [constantCoeff_map, hs, map_zero])
    have hmap : PowerSeries.map σ.toRingHom (h.subst s) =
        (h.map σ.toRingHom).subst (s.map σ.toRingHom) := PowerSeries.map_subst hs₀ _
    rw [hmap, subst_comp_subst_apply hsσ hA₀, ← hsA, ← subst_comp_subst_apply hA₀ hs₀, he,
      subst_add hs₀, subst_mul hs₀, subst_C, subst_pow hs₀]
    rfl

end PrimaryConjugacy

section
open PowerSeries
private theorem eval_ext {R E : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field E] [Algebra R E]
    (p q : PowerSeries R →ₐ[R] E) (hi : IsIntegral R (p X)) (h : p X = q X)
    (f : PowerSeries R) : p f = q f := by
  have hp (φ : PowerSeries R →ₐ[R] E) (t : Polynomial R) :
      φ (t : PowerSeries R) = Polynomial.aeval (φ X) t := by
    rw [Polynomial.aeval_algHom_apply, ← subst_coe HasSubst.X', X_subst]
  obtain ⟨t, ht, he⟩ := hi
  have hn : (t : PowerSeries R).map (IsLocalRing.residue R) ≠ 0 := by
    intro hz
    have h1 := congrArg (coeff t.natDegree) hz
    rw [coeff_map, Polynomial.coeff_coe, ht.coeff_natDegree, map_one, map_zero] at h1
    exact one_ne_zero h1
  obtain ⟨u, r, hr⟩ := exists_isWeierstrassDivision f hn
  have hz : Polynomial.aeval (p X) t = 0 := he
  rw [hr.eq_mul_add, map_add, map_add, map_mul, map_mul, hp, hp, hp, hp, ← h, hz,
    zero_mul, zero_mul]

/-- The norm of the negative of a generator is the constant coefficient of
its minimal polynomial, in every degree. -/
private theorem primary_norm {L E : Type*} [Field L] [Field E] [Algebra L E]
    (T : IntermediateField L E) (x : E) (hi : IsIntegral L x)
    (hgen : IntermediateField.adjoin L {x} = T) :
    ∃ y : T, Algebra.norm L y = (minpoly L x).coeff 0 := by
  subst T
  let b := IntermediateField.adjoin.powerBasis hi
  refine ⟨algebraMap L _ (-1) * b.gen, ?_⟩
  rw [map_mul, Algebra.norm_algebraMap, b.finrank, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]

private theorem primary_factor {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    {q : ℕ} (hq : 2 ≤ q) (π : A) (τ : A ≃+* A) (x : E) (hx : x ≠ 0)
    (n : ℕ) (h : Polynomial.aeval x (primaryDivisionPoly π τ q n) = 0) :
    ∃ j, Polynomial.aeval x (primitiveDivisionPoly π τ q j) = 0 := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, Polynomial.aeval_X] at h; exact (hx h).elim
  | succ n ih =>
    rw [primaryDivisionPoly_succ_eq_mul π τ (show 1 ≤ q by omega), map_mul, mul_eq_zero] at h
    exact h.elim ih fun hh ↦ ⟨_, hh⟩

/-- The primitive factor is Eisenstein. Its constant term gives a Frobenius
conjugate of the new linear coefficient. -/
private theorem primary_minpoly {A L E : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field L] [Algebra A L] [IsFractionRing A L]
    [Field E] [Algebra L E] [Algebra A E] [IsScalarTower A L E]
    {q : ℕ} (hq : 2 ≤ q) {π : A} (hπ : Irreducible π) (τ : A ≃+* A) (x : E)
    (n : ℕ) (h : Polynomial.aeval x (primitiveDivisionPoly π τ q n) = 0) :
    (minpoly L x).coeff 0 = algebraMap A L ((τ ^ n) π) := by
  have hirr (j : ℕ) : Irreducible ((τ ^ j) π) := hπ.map (τ ^ j).toMulEquiv
  obtain ⟨hm, hdeg⟩ := primitive_monic π τ hq n
  have he := primitive_isEisensteinAt π τ hq (maximalIdeal A)
    (Ideal.IsPrime.ne_top inferInstance)
    (fun j ↦ (mem_maximalIdeal _).mpr (hirr j).not_isUnit) n
    (irreducible_notMem_sq (hirr _))
  have hmin : minpoly L x = (primitiveDivisionPoly π τ q n).map (algebraMap A L) := by
    refine (minpoly.eq_of_irreducible_of_monic
      (hm.irreducible_iff_irreducible_map_fraction_map.mp
        (he.irreducible inferInstance hm.isPrimitive ?_)) ?_ (hm.map _)).symm
    · rw [hdeg]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    · rw [Polynomial.aeval_map_algebraMap, h]
  rw [hmin, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, primitiveDivisionPoly,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
    primary_eval_zero _ _ (by omega), zero_pow (by omega), add_zero]

end

section Eigenvector

open scoped Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAlgClosed (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

/-- Lift the eigenvector equation by one power of a fixed uniformizer.
Adapted from Tau Ceti, RingTheory/Valuation/ValuativeRel/Frobenius. -/
private theorem lift_eigenvector (σ : R ≃+* R) {q : ℕ} (hq : 1 < q)
    (hσ : ∀ x, residue R (σ x) = residue R x ^ q)
    {π : R} (hπ : Irreducible π) (hσπ : σ π = π)
    {u y : R} {n : ℕ} (hy : π ^ n ∣ σ y - u * y) :
    ∃ z : R, π ^ (n + 1) ∣ σ (y + π ^ n * z) - u * (y + π ^ n * z) := by
  let φ := residue R
  obtain ⟨r, hr⟩ := hy
  let P : (ResidueField R)[X] := Polynomial.X ^ q -
    (Polynomial.C (φ u) * Polynomial.X - Polynomial.C (φ r))
  have hlt : (Polynomial.C (φ u) * Polynomial.X - Polynomial.C (φ r)).degree <
      (Polynomial.X ^ q : (ResidueField R)[X]).degree :=
    (Polynomial.degree_sub_le _ _).trans_lt <|
      (max_le (Polynomial.degree_C_mul_X_le _)
        (Polynomial.degree_C_le.trans zero_le_one)).trans_lt
        (by rw [Polynomial.degree_X_pow]; exact_mod_cast hq)
  have hdeg : P.degree ≠ 0 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact_mod_cast (zero_lt_one.trans hq).ne'
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root P hdeg
  obtain ⟨z, rfl⟩ := residue_surjective ξ
  have herr : π ∣ r + σ z - u * z := by
    rw [← hπ.residue_eq_zero_iff_dvd, map_sub, map_add, map_mul, hσ]
    have hroot : φ z ^ q - (φ u * φ z - φ r) = 0 := by simpa [P, Polynomial.IsRoot] using hξ
    linear_combination hroot
  obtain ⟨r', hr'⟩ := herr
  refine ⟨z, r', ?_⟩
  rw [map_add, map_mul, map_pow, hσπ, pow_succ (a := π) (n := n)]
  linear_combination hr + π ^ n * hr'

/-- Frobenius has a unit eigenvector for every unit multiplier in the completed
unramified ring. The first digit solves a multiplicative equation. -/
public theorem eigenvector (σ : R ≃+* R) {q : ℕ} (hq : 1 < q)
    (hσ : ∀ x, residue R (σ x) = residue R x ^ q)
    {π : R} (hπ : Irreducible π) (hσπ : σ π = π) {u : R} (hu : IsUnit u) :
    ∃ c : R, IsUnit c ∧ σ c = u * c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (residue R u) (show 0 < q - 1 by omega)
  obtain ⟨a, rfl⟩ := residue_surjective z
  have ha : residue R a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hz
    exact (residue_ne_zero_iff_isUnit _).mpr hu hz.symm
  have hinit : π ^ 1 ∣ σ a - u * a := by
    rw [pow_one, ← hπ.residue_eq_zero_iff_dvd, map_sub, map_mul, hσ, ← hz,
      ← pow_succ, Nat.sub_add_cancel (by omega), sub_self]
  choose step hs using fun (n : ℕ) (y : R) (hy : π ^ (n+1) ∣ σ y - u * y) ↦
    lift_eigenvector σ hq hσ hπ hσπ hy
  let s : (n : ℕ) → {y : R // π ^ (n+1) ∣ σ y - u * y} :=
    Nat.rec ⟨a, hinit⟩ fun n t ↦
      ⟨t.val + π ^ (n+1) * step n t.val t.property, hs n t.val t.property⟩
  let f := fun n ↦ (s n).val
  let d := fun n ↦ step n (s n).val (s n).property
  have hf (n : ℕ) : f (n+1) = f n + π ^ (n+1) * d n := rfl
  have hc : AdicCompletion.IsAdicCauchy (maximalIdeal R) R f := by
    apply (AdicCompletion.isAdicCauchy_iff _ _ _).mpr
    intro n
    rw [smul_eq_mul, Ideal.mul_top, hπ.smodEq_maximalIdeal_pow_iff_dvd]
    exact ⟨-(π * d n), by rw [hf, pow_succ]; ring⟩
  obtain ⟨c, h⟩ := IsPrecomplete.prec inferInstance hc
  have hh (k : ℕ) : π ^ k ∣ f k - c :=
    hπ.smodEq_maximalIdeal_pow_iff_dvd.mp (by simpa only [smul_eq_mul, Ideal.mul_top] using h k)
  refine ⟨c, (residue_ne_zero_iff_isUnit _).mp ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hh 1
    have h' : π ∣ a - c := by
      refine ⟨w - d 0, ?_⟩
      change f (0+1) - c = π ^ 1 * w at hw
      rw [hf 0, pow_one, show f 0 = a from rfl] at hw
      linear_combination hw
    rw [← hπ.residue_eq_zero_iff_dvd, map_sub, sub_eq_zero] at h'
    rwa [← h']
  · refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).mpr fun n ↦ ?_
    rw [smul_eq_mul, Ideal.mul_top, hπ.smodEq_maximalIdeal_pow_iff_dvd]
    obtain ⟨e, he⟩ : π ^ (n + 1) ∣ σ (f n) - u * f n := (s n).property
    obtain ⟨w, hw⟩ := hh n
    have hσw : σ (f n) - σ c = π ^ n * σ w := by
      simpa only [map_sub, map_mul, map_pow, hσπ] using congrArg σ hw
    exact ⟨π * e - σ w + u * w, by rw [pow_succ] at he; linear_combination he - hσw + u * hw⟩

end Eigenvector

section Evaluation
open PowerSeries

variable {R S Ω B : Type*} [CommRing R] [CommRing S] [Field Ω] [Field B]
  [Algebra R Ω] [Algebra S B]

private theorem transfer (i : R →+* S) (k : Ω →+* B)
    (hi : ∀ a, algebraMap S B (i a) = k (algebraMap R Ω a)) (p : Polynomial R) (y : Ω) :
    Polynomial.aeval (k y) (p.map i) = k (Polynomial.aeval y p) := by
  have h : (algebraMap S B).comp i = k.comp (algebraMap R Ω) := RingHom.ext hi
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, h]

variable [IsLocalRing R] [IsLocalRing S] [IsAdicComplete (maximalIdeal R) R]
  [IsAdicComplete (maximalIdeal S) S]

/-- Extend evaluation at a root of a distinguished polynomial to a larger
coefficient ring by Weierstrass division. -/
public theorem extend_eval (i : R →+* S) (k : Ω →+* B)
    (hi : ∀ a, algebraMap S B (i a) = k (algebraMap R Ω a))
    (hm : ∀ a ∈ maximalIdeal R, i a ∈ maximalIdeal S)
    {W : Polynomial R} (hW : W.IsDistinguishedAt (maximalIdeal R))
    {t : Ω} (ht : Polynomial.aeval t W = 0) :
    ∃ e : S⟦X⟧ →ₐ[S] B, e X = k t ∧ IsIntegral S (e X) ∧
      ∀ f, e (PowerSeries.map i f) = k (hW.aevalRoot ht f) := by
  have hd : (W.map i).IsDistinguishedAt (maximalIdeal S) := by
    refine ⟨⟨fun {n} hn ↦ ?_⟩, hW.monic.map _⟩
    rw [Polynomial.coeff_map]
    exact hm _ (hW.mem (lt_of_lt_of_le hn Polynomial.natDegree_map_le))
  have hz : Polynomial.aeval (k t) (W.map i) = 0 := by rw [transfer i k hi, ht, map_zero]
  let e := hd.aevalRoot hz
  have hx : e X = k t := hd.aevalRoot_X hz
  refine ⟨e, hx, hx.symm ▸ hd.isIntegral hz, fun f ↦ ?_⟩
  have hn : (W : R⟦X⟧).map (residue R) ≠ 0 := by
    intro h
    have h' := congrArg (coeff W.natDegree) h
    rw [coeff_map, Polynomial.coeff_coe, hW.monic.coeff_natDegree, map_one, map_zero] at h'
    exact one_ne_zero h'
  obtain ⟨u, p, hr⟩ := exists_isWeierstrassDivision f hn
  have he (r : Polynomial R) : e (PowerSeries.map i (r : R⟦X⟧)) = k (Polynomial.aeval t r) := by
    rw [← transfer i k hi, ← hx, ← PowerSeries.algHom_coe_eq_aeval]
    exact congrArg e (PowerSeries.ext fun n ↦ by
      rw [coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map])
  rw [hr.eq_mul_add, map_add, map_mul, map_add, map_mul, he, he, map_add (hW.aevalRoot ht),
    map_mul (hW.aevalRoot ht), hW.aevalRoot_coe, hW.aevalRoot_coe, ht, map_zero, zero_mul, zero_mul, zero_add, zero_add]

/-- An automorphism fixing the coefficients and the point fixes every evaluated series. -/
public theorem fix_eval (e : S⟦X⟧ →ₐ[S] B) (hi : IsIntegral S (e X)) (g : B →+* B)
    (hg : ∀ a, g (algebraMap S B a) = algebraMap S B a) (ht : g (e X) = e X)
    (f : S⟦X⟧) : g (e f) = e f :=
  eval_ext ((AlgHom.mk' g (fun a x ↦ by simp only [Algebra.smul_def, map_mul, hg])).comp e)
    e (ht.symm ▸ hi) ht f

/-- If the new parameter is fixed and its twist is its composition with s,
the old parameter is sent to the value of an inverse to s. -/
public theorem action_of_fix (e : S⟦X⟧ →ₐ[S] B) (g : B →+* B)
    (σ : S ≃+* S) (hg : ∀ a, g (algebraMap S B a) = algebraMap S B (σ a))
    {h s r : S⟦X⟧} (h0 : constantCoeff h = 0) (h1 : IsUnit (coeff 1 h))
    (hs : HasSubst s) (hr : HasSubst r) (hsr : s.subst r = X)
    (hh : h.map σ.toRingHom = h.subst s)
    (hi : IsIntegral S (e h)) (hf : g (e h) = e h) : g (e X) = e r := by
  let p : S⟦X⟧ →ₐ[S] B := {
    toRingHom := g.comp (e.toRingHom.comp (PowerSeries.map σ.symm.toRingHom))
    commutes' := by
      intro a
      change g (e (PowerSeries.map σ.symm.toRingHom (C a))) = _
      rw [PowerSeries.map_C, ← PowerSeries.algebraMap_eq, e.commutes, hg]
      exact congrArg (algebraMap S B) (σ.apply_symm_apply a) }
  let q := e.comp (substAlgHom hr)
  let u := h.map σ.toRingHom
  have hu : constantCoeff u = 0 := by rw [constantCoeff_map, h0, map_zero]
  have hu' : IsUnit (coeff 1 u) := by rw [coeff_map]; exact h1.map _
  have hu₀ : HasSubst u := .of_constantCoeff_zero' hu
  have hp : p u = e h := by
    change g (e (PowerSeries.map σ.symm.toRingHom u)) = _
    have he : PowerSeries.map σ.symm.toRingHom u = h :=
      PowerSeries.ext fun n ↦ by rw [coeff_map, coeff_map]; exact σ.symm_apply_apply _
    rw [he, hf]
  have hq : q u = e h := by
    rw [AlgHom.comp_apply, coe_substAlgHom]
    dsimp only [u]
    rw [hh, subst_comp_subst_apply hs hr, hsr, X_subst]
  have px : (p.comp (substAlgHom hu₀)) X = e h := by rw [AlgHom.comp_apply, substAlgHom_X, hp]
  have qx : (q.comp (substAlgHom hu₀)) X = e h := by rw [AlgHom.comp_apply, substAlgHom_X, hq]
  have he := eval_ext _ _ (px.symm ▸ hi) (px.trans qx.symm) (u.substInvOfIsUnit hu')
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coe_substAlgHom,
    subst_substInvOfIsUnit_left _ hu] at he
  have hpX : p X = g (e X) := by
    change g (e (PowerSeries.map σ.symm.toRingHom X)) = _
    rw [map_X]
  rw [hpX, AlgHom.comp_apply, substAlgHom_X] at he
  exact he

end Evaluation

section Transfer
open PowerSeries
variable {R S L Ω B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [Field L] [Algebra R L] [IsFractionRing R L]
  [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra R Ω] [IsScalarTower R L Ω]
  [Field B] [Algebra S B]

/-- Powers of the two Frobenius lifts agree on the coefficient ring. -/
public theorem pow_commutes (i : R →+* S) (τ : R ≃+* R) (σ : S ≃+* S)
    (h : ∀ x, σ (i x) = i (τ x)) (n : ℕ) (x : R) : (σ ^ n) (i x) = i ((τ ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change σ ((σ ^ n) (i x)) = i (τ ((τ ^ n) x))
    rw [ih, h]

/-- Twisting a series commutes with extending coefficients along a map
intertwining the two Frobenius lifts. -/
public theorem twist_map (i : R →+* S) (τ : R ≃+* R) (σ : S ≃+* S)
    (h : ∀ x, σ (i x) = i (τ x)) (n : ℕ) (f : R⟦X⟧) :
    (f.map i).map (σ ^ n).toRingHom = (f.map (τ ^ n).toRingHom).map i := by
  ext m
  simp only [coeff_map]
  exact pow_commutes i τ σ h n _

private theorem primary_map (i : R →+* S) (τ : R ≃+* R) (σ : S ≃+* S)
    (h : ∀ x, σ (i x) = i (τ x)) (q n : ℕ) (π : R) :
    (primaryDivisionPoly π τ q n).map i = primaryDivisionPoly (i π) σ q n := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, primaryDivisionPoly_zero, Polynomial.map_X]
  | succ n ih =>
    rw [primaryDivisionPoly_succ, primaryDivisionPoly_succ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, ih, pow_commutes i τ σ h]

private theorem descend (i : R →+* S) (k : Ω →+* B)
    (hi : ∀ a, algebraMap S B (i a) = k (algebraMap R Ω a))
    (p : Polynomial R) (hp : p.Monic) {z : B} (hz : Polynomial.aeval z (p.map i) = 0) :
    ∃ y, k y = z ∧ Polynomial.aeval y p = 0 := by
  let := k.toAlgebra
  have h : IsIntegral Ω z := by
    refine ⟨p.map (algebraMap R Ω), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hz
    rwa [show (algebraMap Ω B).comp (algebraMap R Ω) = (algebraMap S B).comp i from
      RingHom.ext (fun a ↦ (hi a).symm)]
  have := IntermediateField.adjoin.finiteDimensional h
  have hm := IntermediateField.mem_adjoin_simple_self Ω z
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin Ω {z})] at hm
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hm
  have hk : k y = z := hy
  refine ⟨y, hk, k.injective ?_⟩
  rw [← transfer i k hi, hk, hz, map_zero]

private theorem primary_root (i : R →+* S) (τ : R ≃+* R) (σ : S ≃+* S)
    (h : ∀ x, σ (i x) = i (τ x)) (q m : ℕ) (π : R)
    {A : R⟦X⟧} (hA : constantCoeff A = 0)
    {P : ℕ → R⟦X⟧} (hP0 : P 0 = X) (hP : ∀ n, constantCoeff (P n) = 0)
    (hPs : ∀ n, P (n + 1) = (A.map (τ ^ n).toRingHom).subst (P n))
    {u : S⟦X⟧} (hu : constantCoeff u = 0)
    (he : (u.map σ.toRingHom).subst (A.map i) = C (i π) * u + u ^ q)
    (e : S⟦X⟧ →ₐ[S] B) (hm : e ((P m).map i) = 0) :
    Polynomial.aeval (e u) ((primaryDivisionPoly π τ q m).map i) = 0 := by
  have h₀ (n : ℕ) : constantCoeff ((P n).map i) = 0 := by rw [constantCoeff_map, hP, map_zero]
  have hs (n : ℕ) : (P (n+1)).map i =
      ((A.map i).map (σ ^ n).toRingHom).subst ((P n).map i) := by
    rw [hPs, twist_map i τ σ h]
    exact PowerSeries.map_subst (.of_constantCoeff_zero' (hP n)) _
  have hsu : HasSubst u := .of_constantCoeff_zero' hu
  rw [primary_map i τ σ h, Polynomial.aeval_algHom_apply, ← subst_coe hsu,
    primary_subst σ _ (by rw [constantCoeff_map, hA, map_zero]) hu he
      (B := fun n ↦ (P n).map i) (by rw [hP0, map_X]) h₀ hs]
  have hd : X ∣ u.map ((σ ^ m : S ≃+* S) : S →+* S) :=
    X_dvd_iff.mpr (by rw [constantCoeff_map, hu, map_zero])
  obtain ⟨g, hg⟩ := hd
  have hsm : HasSubst ((P m).map i) := .of_constantCoeff_zero' (h₀ m)
  rw [hg, subst_mul hsm, subst_X hsm, map_mul, hm, zero_mul]

/-- The transformed point descends to the algebraic closure. If it is nonzero,
its simple extension has a norm equal to a twist of the new uniformizer. -/
public theorem primary_point (i : R →+* S) (k : Ω →+* B)
    (hi : ∀ a, algebraMap S B (i a) = k (algebraMap R Ω a))
    (τ : R ≃+* R) (σ : S ≃+* S) (h : ∀ x, σ (i x) = i (τ x))
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {π : R} (hp : Irreducible π)
    {A : R⟦X⟧} (hA : constantCoeff A = 0)
    {P : ℕ → R⟦X⟧} (hP0 : P 0 = X) (hP : ∀ n, constantCoeff (P n) = 0)
    (hPs : ∀ n, P (n + 1) = (A.map (τ ^ n).toRingHom).subst (P n))
    {u : S⟦X⟧} (hu : constantCoeff u = 0)
    (he : (u.map σ.toRingHom).subst (A.map i) = C (i π) * u + u ^ q)
    (e : S⟦X⟧ →ₐ[S] B) (hm : e ((P m).map i) = 0) :
    IsIntegral S (e u) ∧ ∃ y : Ω, k y = e u ∧
      (y ≠ 0 → ∃ (n : ℕ) (z : IntermediateField.adjoin L {y}),
        Algebra.norm L z = algebraMap R L ((τ ^ n) π)) := by
  have hz := primary_root i τ σ h q m π hA hP0 hP hPs hu he e hm
  have hmon := (primary_monic π τ hq m).1
  obtain ⟨y, hy, hy'⟩ := descend i k hi _ hmon hz
  refine ⟨⟨_, hmon.map _, hz⟩, y, hy, fun hn ↦ ?_⟩
  obtain ⟨n, hny⟩ := primary_factor hq π τ y hn m hy'
  have hint : IsIntegral L y := ⟨_, hmon.map (algebraMap R L), by
    rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap, hy']⟩
  obtain ⟨z, hz⟩ := primary_norm (IntermediateField.adjoin L {y}) y hint rfl
  exact ⟨n, z, hz.trans (primary_minpoly hq hp τ y n hny)⟩

end Transfer
end Masullo.ADIII.RelativeParameter
