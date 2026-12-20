module

public import Masullo.AppendixA.Envelopes.ComparisonSections
public import Masullo.AppendixA.CoordinateChange.ParameterLifts_Exterior

/-! Integration between two parameters in the completed coefficient module.
The Newton recurrence estimates the same finite quotients as (A.3.4.33). -/

public section
noncomputable section
namespace Masullo.ADI.Transposition
open Masullo.ADII (h qInt jacksonPolynomial jacksonShift qInt_eq_sum jacksonPolynomial_X_pow
  jacksonPolynomial_mul jacksonPolynomial_difference)
open scoped Classical
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Newton
open MvPolynomial
variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module S Q] [Module P[n] Q]
  [IsScalarTower S P[n] Q]
local notation "A" => P[n]

/-- Split off the value at the current Newton node without expanding a polynomial in powers. -/
private theorem newton_split (t : Fin n) (c : A) (F : A →ₗ[S] Q)
    (hc : ∀ p, F (c * p) = c • F p)
    (hv : ∀ j, j ≠ t → ∀ p, F (X j * p) = (X j : A) • F p) (a : A) :
    ∃ z : A, X t - c ∣ a - z ∧ ∀ p, F (z * p) = z • F p := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, by rw [sub_self]; exact dvd_zero _, fun p ↦ ?_⟩
    rw [MvPolynomial.C_mul', map_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  | add a b ha hb =>
    obtain ⟨u, hu, hfu⟩ := ha
    obtain ⟨v, hv, hfv⟩ := hb
    refine ⟨u + v, ?_, fun p ↦ ?_⟩
    · rw [add_sub_add_comm]
      exact dvd_add hu hv
    · rw [add_mul, map_add, hfu, hfv, add_smul]
  | mul_X a j ha =>
    obtain ⟨u, hu, hfu⟩ := ha
    by_cases hj : j = t
    · subst j
      refine ⟨u*c, ?_, fun p ↦ ?_⟩
      · rw [show a * X t - u * c = (a - u) * X t + u * (X t - c) by ring]
        exact dvd_add (hu.mul_right _) (dvd_mul_left _ _)
      · rw [mul_assoc, hfu, hc, mul_smul]
    · refine ⟨u * X j, ?_, fun p ↦ ?_⟩
      · rw [← sub_mul]
        exact hu.mul_right _
      · rw [mul_assoc, hfu, hv j hj, mul_smul]

private theorem newton_tail (t : Fin n) (c : ℕ → A) (F : ℕ → A →ₗ[S] Q)
    (hv : ∀ k j, j ≠ t → ∀ p, F k (X j * p) = (X j : A) • F k p)
    (ht : ∀ k p, F k (X t * p) = F (k+1) p + c k • F k p)
    (N : ℕ) (hN : ∀ k ≥ N, F k 1 = 0) (a : A) : ∀ k ≥ N, F k a = 0 := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    intro k hk
    rw [← mul_one (C a : A), MvPolynomial.C_mul', map_smul, hN _ hk, smul_zero]
  | add a b ha hb =>
    intro k hk
    rw [map_add, ha _ hk, hb _ hk, zero_add]
  | mul_X a j ha =>
    intro k hk
    rw [mul_comm]
    by_cases hj : j = t
    · subst j
      rw [ht, ha (k+1) (by omega), ha _ hk, smul_zero, add_zero]
    · rw [hv _ _ hj, ha _ hk, smul_zero]

/-- The kth Newton coefficient of a product of a factors in I contributes at
least a+k-N powers of I when the Newton coefficients above N vanish. -/
private theorem newton_bound (I : Ideal A) (t : Fin n) (c : ℕ → A) (F : ℕ → A →ₗ[S] Q)
    (hc : ∀ k p, F k (c k * p) = c k • F k p)
    (hv : ∀ k j, j ≠ t → ∀ p, F k (X j * p) = (X j : A) • F k p)
    (ht : ∀ k p, F k (X t * p) = F (k+1) p + c k • F k p)
    (hi : ∀ k, X t - c k ∈ I) (N : ℕ) (hN : ∀ k ≥ N, F k 1 = 0)
    (a k r : ℕ) (har : N+r ≤ k+a) (x : A) (hx : x ∈ I ^ a) :
    F k x ∈ I ^ r • (⊤ : Submodule A Q) := by
  induction a generalizing k r x with
  | zero =>
    rw [newton_tail t c F hv ht N hN x k (by omega)]
    exact Submodule.zero_mem _
  | succ a ih =>
    rcases r with _ | r
    · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact Submodule.mem_top
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun b hb y hy ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨z, hz, hF⟩ := newton_split t (c k) (F k) (hc k) (hv k) b
      obtain ⟨w, hw⟩ := hz
      have hzi : z ∈ I := by
        have hsub : b - z ∈ I := hw.symm ▸ I.mul_mem_right w (hi k)
        simpa only [sub_sub_cancel] using sub_mem hb hsub
      have heq : b * y = (X t * (w*y) - c k * (w*y)) + z*y := by
        linear_combination y * hw
      rw [heq, map_add, map_sub, ht, hc, add_sub_cancel_right, hF]
      refine add_mem (ih (k+1) (r+1) (by omega) _ ((I ^ a).mul_mem_left w hy)) ?_
      rw [pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mem_smul hzi (ih k r (by omega) y hy)
    · rw [map_add]
      exact add_mem hu hv

/-- A coefficient map killing sufficiently long Newton products at a fixed
output level factors through a finite ordinary input precision. -/
private theorem newton_vanish (I : Ideal A) (t : Fin n) (c : ℕ → A) (F : A →ₗ[S] Q)
    (hc : ∀ k p, F (c k * p) = c k • F p)
    (hv : ∀ j, j ≠ t → ∀ p, F (X j * p) = (X j : A) • F p)
    (hi : ∀ k, X t - c k ∈ I)
    (N : ℕ) (hN : ∀ k ≥ N, F (∏ l ∈ Finset.range k, (X t - c l)) = 0)
    (r : ℕ) (hr : I ^ r • (⊤ : Submodule A Q) = ⊥)
    (p : A) (hp : p ∈ I ^ (N+r)) : F p = 0 := by
  let B := fun k ↦ ∏ l ∈ Finset.range k, (X t - c l)
  let G := fun k ↦ F.comp (LinearMap.mulLeft S (B k))
  have hG (k : ℕ) (a : A) : G k a = F (B k * a) := rfl
  have gc (k : ℕ) (a : A) : G k (c k * a) = c k • G k a := by
    rw [hG, hG, mul_left_comm, hc]
  have gv (k : ℕ) (j : Fin n) (hj : j ≠ t) (a : A) :
      G k (X j * a) = (X j : A) • G k a := by
    rw [hG, hG, mul_left_comm, hv j hj]
  have gt (k : ℕ) (a : A) : G k (X t * a) = G (k+1) a + c k • G k a := by
    have hb : B (k+1) = B k * (X t - c k) := Finset.prod_range_succ (fun l ↦ X t - c l) k
    rw [← gc, hG, hG, hG, hb, mul_assoc, sub_mul, mul_sub, map_sub, sub_add_cancel]
  have gn (k : ℕ) (hk : N ≤ k) : G k 1 = 0 := by
    rw [hG, mul_one]
    exact hN k hk
  have h := newton_bound I t c G gc gv gt hi N gn (N+r) 0 r (by omega) p hp
  have hz : B 0 = 1 := by simp only [B, Finset.range_zero, Finset.prod_empty]
  rw [hr, Submodule.mem_bot, hG, hz, one_mul] at h
  exact h

end Newton

private theorem swap_jackson_X_ne {n : ℕ} (i j : Fin n) (hj : j ≠ i) :
    jacksonPolynomial i (MvPolynomial.X j : P[n]) = 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hne : (MvPolynomial.C h * MvPolynomial.X i : P[n]) ≠ 0 :=
    mul_ne_zero (fun he => hh ((MvPolynomial.C_injective _ _) (he.trans (map_zero _).symm)))
      (MvPolynomial.X_ne_zero i)
  apply mul_left_cancel₀ hne
  rw [mul_zero, jacksonPolynomial_difference]
  simp only [jacksonShift, MvPolynomial.aeval_X, hj, ite_false, sub_self]

private theorem swap_jackson_X_self {n : ℕ} (a : Fin n) :
    jacksonPolynomial a (MvPolynomial.X a : P[n]) = 1 := by
  have := jacksonPolynomial_X_pow a 1
  simpa [qInt_eq_sum] using this

private theorem swap_jackson_shift {n : ℕ} (a : Fin n) (x : P[n]) :
    jacksonShift a x = x + MvPolynomial.C h * MvPolynomial.X a * jacksonPolynomial a x := by
  rw [jacksonPolynomial_difference]; ring

private theorem swap_jackson_factor {n : ℕ} (a b : Fin n) (hab : b ≠ a) (m : ℕ) :
    jacksonPolynomial a (MvPolynomial.X a - MvPolynomial.C (Polynomial.X ^ m) *
      MvPolynomial.X b : P[n]) = 1 := by
  rw [map_sub, MvPolynomial.C_mul', map_smul, swap_jackson_X_ne _ _ hab, swap_jackson_X_self,
    smul_zero, sub_zero]

private theorem swap_jackson_prod {n : ℕ} (a b : Fin n) (hab : b ≠ a) (m : ℕ) :
    jacksonPolynomial a (∏ l ∈ Finset.range m,
      (MvPolynomial.X a - MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X b : P[n])) =
    MvPolynomial.C (qInt m) * ∏ l ∈ Finset.range (m - 1),
      (MvPolynomial.X a - MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X b : P[n]) := by
  induction m with
  | zero =>
    have h0 : qInt 0 = 0 := by simp [qInt_eq_sum]
    have h1 := jacksonPolynomial_X_pow a 0
    simp only [pow_zero, h0, map_zero, zero_mul] at h1
    simp [h0, h1]
  | succ m ih =>
    rw [Finset.prod_range_succ, jacksonPolynomial_mul, swap_jackson_shift,
      swap_jackson_factor a b hab, ih]
    rcases m with _ | k
    · have h0 : qInt 0 = 0 := by simp [qInt_eq_sum]
      have h1 : qInt 1 = 1 := by simp [qInt_eq_sum]
      simp [h0, h1]
    · have hq : qInt (k + 1) * h = Polynomial.X ^ (k + 1) - 1 := by
        rw [qInt_eq_sum, h, geom_sum_mul]
      have hpow : (MvPolynomial.C (Polynomial.X ^ (k + 1)) : P[n]) =
          MvPolynomial.C Polynomial.X * MvPolynomial.C (Polynomial.X ^ k) := by
        rw [pow_succ, map_mul, mul_comm]
      have hq' : MvPolynomial.C (qInt (k + 1)) * (MvPolynomial.C (Polynomial.X) - 1) =
          (MvPolynomial.C Polynomial.X : P[n]) * MvPolynomial.C (Polynomial.X ^ k) - 1 := by
        have := congrArg (MvPolynomial.C (σ := Fin n)) hq
        rw [← hpow]
        simpa [h, map_mul, map_sub] using this
      have h2 : qInt (k + 2) = qInt (k + 1) + Polynomial.X ^ (k + 1) := by
        rw [qInt_eq_sum, qInt_eq_sum, Finset.sum_range_succ]
      have hh : (MvPolynomial.C h : P[n]) = MvPolynomial.C Polynomial.X - 1 := by
        simp [h]
      simp only [Nat.add_sub_cancel, Finset.prod_range_succ, h2, hh, map_add, hpow]
      linear_combination (Finset.prod (Finset.range k) (fun l => (MvPolynomial.X a -
        MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X b : P[n])) * (MvPolynomial.X a -
        MvPolynomial.C (Polynomial.X ^ k) * MvPolynomial.X b)) * hq'

section Integral
open MvPolynomial
variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module S Q] [Module P[n] Q]
  [IsScalarTower S P[n] Q]
local notation "A" => P[n]

/-- Integrate in coordinate j by replacing its powers with the corresponding endpoint values. -/
private def swap_integral (j : Fin n) (V : ℕ → Q) : A →ₗ[S] Q :=
  (Finsupp.lsum S fun μ : Fin n →₀ ℕ ↦
    LinearMap.toSpanSingleton S Q ((monomial (μ.erase j) 1 : A) • V (μ j))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv S).toLinearMap

private theorem swap_integral_monomial (j : Fin n) (V : ℕ → Q) (μ : Fin n →₀ ℕ) :
    swap_integral j V (monomial μ 1) = (monomial (μ.erase j) 1 : A) • V (μ j) := by
  exact (Finsupp.lsum_single S (fun d : Fin n →₀ ℕ ↦
    LinearMap.toSpanSingleton S Q ((monomial (d.erase j) 1 : A) • V (d j))) μ 1).trans
      (LinearMap.toSpanSingleton_apply_one _ _ _)

private theorem swap_integral_X (j : Fin n) (V : ℕ → Q) (a : ℕ) :
    swap_integral j V (X j ^ a) = V a := by
  rw [X_pow_eq_monomial, swap_integral_monomial, Finsupp.erase_single, Finsupp.single_eq_same,
    ← MvPolynomial.C_apply, map_one, one_smul]

private theorem swap_erase_add (μ : Fin n →₀ ℕ) (t k : Fin n) (h : k ≠ t) :
    (μ + Finsupp.single k 1).erase t = μ.erase t + Finsupp.single k 1 := by
  ext u
  by_cases hu : u = t
  · subst u
    simp only [Finsupp.erase_same, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h),
      add_zero]
  · simp only [Finsupp.erase_ne hu, Finsupp.add_apply]

private theorem swap_integral_other (j : Fin n) (V : ℕ → Q) (k : Fin n) (hk : k ≠ j) (p : A) :
    swap_integral j V (X k * p) = (X k : A) • swap_integral j V p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, smul_add, hp, hq]
  | monomial μ c =>
    have hc : monomial μ c = c • monomial μ 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc, mul_smul_comm, map_smul, map_smul, ← smul_comm c]
    rw [mul_comm, ← pow_one (X k : A), ← MvPolynomial.monomial_add_single]
    rw [swap_integral_monomial, swap_integral_monomial, swap_erase_add μ j k hk,
      Finsupp.add_apply, Finsupp.single_eq_of_ne hk.symm, add_zero,
      MvPolynomial.monomial_add_single, mul_comm, mul_smul]

private theorem swap_fundamental (i j : Fin n) (V : ℕ → Q) (e : Q)
    (hV : ∀ a : ℕ, qInt (a+1) • V a = ((X j : A)^(a+1) - X i^(a+1)) • e)
    (p : A) :
    let ρ := MvPolynomial.rename (R := S) (fun k ↦ if k = j then i else k)
    swap_integral j V (jacksonPolynomial j p) = (p - ρ p) • e := by
  intro ρ
  have hρ (k : Fin n) : ρ (X k) = X (if k = j then i else k) := MvPolynomial.rename_X _ _
  have h0 (a : ℕ) : swap_integral j V (jacksonPolynomial j (X j ^ a)) =
      ((X j : A)^a - X i^a) • e := by
    rw [jacksonPolynomial_X_pow, MvPolynomial.C_mul', map_smul, swap_integral_X]
    cases a with
    | zero =>
      simp only [qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul, pow_zero, sub_self]
    | succ a => exact hV a
  suffices ∀ a : ℕ, swap_integral j V (jacksonPolynomial j (p * X j ^ a)) =
        (p * X j ^ a - ρ (p * X j ^ a)) • e by simpa only [pow_zero, mul_one] using this 0
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro a
    have hc : ρ (C c) = C c := ρ.commutes c
    rw [map_mul ρ, hc, map_pow ρ, hρ, ite_eq_left rfl, ← mul_sub,
      MvPolynomial.C_mul', map_smul, map_smul, h0, mul_smul,
      ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  | add p q hp hq =>
    intro a
    rw [add_mul, map_add, map_add, hp, hq, map_add ρ, add_sub_add_comm, add_smul]
  | mul_X p k hp =>
    intro a
    by_cases hk : k = j
    · subst k
      rw [mul_assoc, ← pow_succ']
      exact hp (a+1)
    · have hs : jacksonShift j (X k : A) = X k := by
        simp only [jacksonShift, MvPolynomial.aeval_X, hk, ite_false]
      rw [mul_comm p, mul_assoc, jacksonPolynomial_mul, swap_jackson_X_ne j k hk, zero_mul,
        zero_add, hs, swap_integral_other j V k hk, hp, map_mul ρ (X k), hρ, ite_eq_right hk,
        ← mul_sub, mul_smul]

/-- Integrating a Newton product gives the next product divided by its quantum integer. -/
private theorem swap_B_integral (i j : Fin n) (hne : i ≠ j) (V : ℕ → Q) (e : Q)
    (hV : ∀ a : ℕ, qInt (a+1) • V a = ((X j : A)^(a+1) - X i^(a+1)) • e)
    (a : ℕ) :
    let B := fun k ↦ ∏ l ∈ Finset.range k, (X j - C (Polynomial.X ^ l) * X i : A)
    qInt (a+1) • swap_integral j V (B a) = B (a+1) • e := by
  intro B
  have hf := swap_fundamental i j V e hV (B (a+1))
  let ρ := MvPolynomial.rename (R := S) (fun k ↦ if k = j then i else k)
  have hz : ρ (B (a+1)) = 0 := by
    dsimp only [B, ρ]
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos a)) ?_
    simp only [pow_zero, map_one, one_mul, map_sub, MvPolynomial.rename_X,
      ite_eq_right hne, ite_true, sub_self]
  dsimp only at hf
  rw [hz, sub_zero] at hf
  dsimp only [B] at hf ⊢
  rw [swap_jackson_prod j i hne, Nat.add_sub_cancel, MvPolynomial.C_mul', map_smul] at hf
  exact hf

private theorem swap_integral_bound (i j : Fin n) (hne : i ≠ j) (V : ℕ → Q) (e : Q)
    (hV : ∀ a : ℕ, qInt (a+1) • V a = ((X j : A)^(a+1) - X i^(a+1)) • e)
    {W : Type*} [AddCommGroup W] [Module S W] [Module A W] [IsScalarTower S A W]
    (π : Q →ₗ[A] W) (I : Ideal A)
    (hi : ∀ k : ℕ, (X j - C (Polynomial.X ^ k) * X i : A) ∈ I)
    (N : ℕ) (hN : ∀ k ≥ N, ∀ w : Q, qInt (k+1) • w =
        (∏ l ∈ Finset.range (k+1), (X j - C (Polynomial.X ^ l) * X i : A)) • e → π w = 0)
    (r : ℕ) (hr : I ^ r • (⊤ : Submodule A W) = ⊥)
    (p : A) (hp : p ∈ I ^ (N+r)) : π (swap_integral j V p) = 0 := by
  let F := (π.restrictScalars S).comp (swap_integral j V)
  have hF (a : A) : F a = π (swap_integral j V a) := rfl
  have hv (k : Fin n) (hk : k ≠ j) (a : A) : F (X k * a) = (X k : A) • F a := by
    rw [hF, hF, swap_integral_other j V k hk, map_smul]
  have hc (k : ℕ) (a : A) :
      F (C (Polynomial.X ^ k) * X i * a) = (C (Polynomial.X ^ k) * X i : A) • F a := by
    rw [mul_assoc, MvPolynomial.C_mul', map_smul, hv i hne, mul_smul,
      ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  refine newton_vanish I j (fun k ↦ C (Polynomial.X ^ k) * X i) F hc hv hi N ?_ r hr p hp
  intro k hk
  exact hN k hk _ (swap_B_integral i j hne V e hV k)

end Integral

section SwapExtension
open MvPolynomial
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
    (T : FramedPresentation g)
local notation "A" => P[T.vars]
local notation "H" => AdicCompletion T.ordinaryIdeal A
local notation "ι" => algebraMap A H
local notation "M" => T.data.completedModule
local notation "I" => T.ordinaryIdeal
local notation "Q" n => T.data.mixedSpan ⧸ T.data.level (n+1) (n+1)

private def swap_proj (n : ℕ) : M →ₗ[A] Q n :=
  (LinearMap.proj n).comp T.data.completedModule.subtype

/-- Inputs from the exact divisions of Lemma A.3.4.13 and nilpotence at each finite level. -/
structure Divisions (i j : Fin T.vars) where
  ne : i ≠ j
  aug : T.data.ε (X i) = T.data.ε (X j)
  value : ℕ → M
  spec : ∀ a : ℕ, qInt (a+1) • value a = T.coeff (X j ^ (a+1) - X i ^ (a+1))
  unique : ∀ n : ℕ+, ∃! u : M, qInt n • u = T.coeff (X j^(n : ℕ) - X i^(n : ℕ))
  cutoff : ∀ k, ∃ N, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ w : M,
    qInt n • w = T.coeff (∏ l ∈ Finset.range n, (X j - C (Polynomial.X ^ l) * X i)) →
      w.val k = 0
  factor : ∀ a : ℕ, X j - C (Polynomial.X ^ a) * X i ∈ I
  nil : ∀ n : ℕ, ∃ r : ℕ, I ^ r • (⊤ : Submodule A (Q n)) = ⊥
  rename : ∀ (k : Fin T.vars) (p : A),
    jacksonPolynomial (Equiv.swap i j k) (MvPolynomial.rename (Equiv.swap i j) p) =
      MvPolynomial.rename (Equiv.swap i j) (jacksonPolynomial k p)

private theorem swap_coeff (p : A) : T.coeff p = p • T.coeff 1 := by
  rw [PolynomialPresentation.coeff, PolynomialPresentation.coeff, one_smul, map_smul]

private theorem swap_integral_cont (i j : Fin T.vars) (D : Divisions T i j) (n : ℕ) :
    ∃ r, ∀ p ∈ I ^ r, (swap_integral j D.value p).val n = 0 := by
  obtain ⟨N, hN⟩ := D.cutoff n
  obtain ⟨r, hr⟩ := D.nil n
  refine ⟨N+r, swap_integral_bound i j D.ne D.value (T.coeff 1)
    (fun a ↦ (D.spec a).trans (swap_coeff T _))
    (swap_proj T n) I D.factor N ?_ r hr⟩
  intro k hk w hw
  exact hN k.succPNat (hk.trans k.le_succ) w (hw.trans (swap_coeff T _).symm)

/-- Extend each finite projection separately and check compatibility using a common representative. -/
private theorem swap_lift (f : A →ₗ[S] M)
    (hf : ∀ n, ∃ r, ∀ p ∈ I ^ r, (f p).val n = 0) :
    ∃ B : H →ₗ[S] M, (∀ p, B (ι p) = f p) ∧
      ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (B x).val n = 0 := by
  choose r hr using hf
  let L (n : ℕ) := (I ^ r n • ⊤ : Submodule A A)
  let G (n : ℕ) : A →ₗ[S] Q n := ((swap_proj T n).restrictScalars S).comp f
  have hk (n : ℕ) : (L n).restrictScalars S ≤ LinearMap.ker (G n) := by
    intro p hp
    rw [Submodule.restrictScalars_mem, show L n = I ^ r n by
      dsimp only [L]; rw [smul_eq_mul, Ideal.mul_top]] at hp
    exact LinearMap.mem_ker.mpr (hr n p hp)
  let F (n : ℕ) : (A ⧸ L n) →ₗ[S] Q n :=
    ((L n).restrictScalars S).liftQ (G n) (hk n) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv S _).symm.toLinearMap
  have hF (n : ℕ) (p : A) : F n ((L n).mkQ p) = (f p).val n := by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
    rfl
  let b : H →ₗ[S] (∀ n : ℕ, Q n) :=
    LinearMap.pi fun n ↦ (F n).comp ((AdicCompletion.eval I A (r n)).restrictScalars S)
  have hb (x : H) (n : ℕ) : b x n = F n (x.val (r n)) := rfl
  have hmem (x : H) : b x ∈ M := by
    intro n
    obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (x.val (max (r n) (r (n+1))))
    have he (a : ℕ) (ha : r a ≤ max (r n) (r (n+1))) : b x a = (f p).val a := by
      rw [hb, ← x.property ha, ← hp, Submodule.factor_mk, hF]
    rw [he n (le_max_left _ _), he (n+1) (le_max_right _ _)]
    exact (f p).property n
  let B := b.codRestrict (T.data.completedModule.restrictScalars S) hmem
  refine ⟨B, fun p ↦ Subtype.ext (funext fun n ↦ ?_), fun n ↦ ⟨r n, fun x hx ↦ ?_⟩⟩
  · exact (hb (ι p) n).trans (hF n p)
  · exact (hb x n).trans (by rw [hx, map_zero])

private theorem swap_lift_exists (i j : Fin T.vars) (D : Divisions T i j) :
    ∃ B : H →ₗ[S] M, (∀ p, B (ι p) = swap_integral j D.value p) ∧
      ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (B x).val n = 0 :=
  swap_lift T _ (swap_integral_cont T i j D)

private theorem jackson_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    ADII.jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a :=
  Finsupp.lsum_single S (fun d : Fin e →₀ ℕ ↦
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem swap_diff_coeff (k : Fin T.vars) (p : A) :
    T.partialOp k (T.coeff p) = T.coeff (jacksonPolynomial k p) := by
  have hD := (T.partialOp_spec k).1
  have hv : ∀ q : A, ((q • T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms A)) = algebraMap A (Localization (scalarDenoms A)) q := by
    intro q
    rw [Submodule.coe_smul, show ((T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms A)) = T.data.mixed (fun _ ↦ 0) from rfl, T.data.mixed_zero,
      Algebra.smul_def, mul_one]
  rw [PolynomialPresentation.coeff, hD, PolynomialPresentation.coeff]
  congr 1
  apply Subtype.ext
  have hf := localPartial_fraction k p 1
  simp only [IsLocalization.mk'_one] at hf
  exact (congrArg (localPartial k) (hv p)).trans ((hf).trans (hv _).symm)

private theorem swap_regular (i j : Fin T.vars) (D : Divisions T i j) (a : ℕ) :
    IsSMulRegular M (qInt (a+1)) := by
  obtain ⟨z, hz, hu⟩ := D.unique a.succPNat
  intro u v huv
  have h : z + (u-v) = z := hu _ (by
    beta_reduce
    rw [smul_add, smul_sub]
    have h' : qInt a.succPNat • u = qInt a.succPNat • v := huv
    rw [h', sub_self, add_zero, hz])
  exact sub_eq_zero.mp (add_left_cancel (h.trans (add_zero z).symm))

/-- Clear a regular denominator before applying the polynomial twisted product rule. -/
private theorem swap_partial_mul (k : Fin T.vars) (p : A) (v : M)
    (a : S) (ha : IsSMulRegular M a) (q : A) (hv : a • v = T.coeff q) :
    T.partialOp k (p • v) =
      jacksonPolynomial k p • (v + (C h * X k : A) • T.partialOp k v) +
        p • T.partialOp k v := by
  apply ha
  beta_reduce
  have hd : a • T.partialOp k v = T.coeff (jacksonPolynomial k q) := by
    rw [← map_smul, hv, swap_diff_coeff]
  have hp : a • p • v = T.coeff (p*q) := by
    rw [smul_comm, hv, swap_coeff T q, swap_coeff T (p*q), mul_smul]
  rw [← map_smul, hp, swap_diff_coeff, smul_add, smul_comm a (jacksonPolynomial k p),
    smul_comm a p, smul_add, hv, smul_comm a (C h * X k : A), hd,
    swap_coeff T (jacksonPolynomial k (p*q)), swap_coeff T q,
    swap_coeff T (jacksonPolynomial k q), jacksonPolynomial_mul, swap_jackson_shift]
  module

private theorem swap_diff_pow {n : ℕ} (i j : Fin n) (hne : i ≠ j) (a : ℕ) :
    jacksonPolynomial i (X j ^ a : P[n]) = 0 := by
  rw [X_pow_eq_monomial, jackson_monomial, Finsupp.single_eq_of_ne hne,
    qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]

variable (i j : Fin T.vars) (D : Divisions T i j)
local notation "V" => D.value
local notation "e₀" => T.coeff 1
local notation "hxi" => (C h * X i : A)

private theorem swap_end_y (a : ℕ) : T.partialOp j (V a) = (X j : A)^a • e₀ := by
  apply swap_regular T i j D a
  beta_reduce
  rw [← map_smul, D.spec, swap_diff_coeff, map_sub, swap_diff_pow _ _ D.ne.symm,
    sub_zero, jacksonPolynomial_X_pow, Nat.add_sub_cancel, swap_coeff, mul_smul,
    ← MvPolynomial.algebraMap_eq, algebraMap_smul]

private theorem swap_end_x (a : ℕ) : T.partialOp i (V a) = -((X i : A)^a • e₀) := by
  apply swap_regular T i j D a
  beta_reduce
  rw [← map_smul, D.spec, swap_diff_coeff, map_sub, swap_diff_pow _ _ D.ne,
    jacksonPolynomial_X_pow, Nat.add_sub_cancel, swap_coeff, sub_smul (0 : A) _ e₀, zero_smul, zero_sub, mul_smul,
    ← MvPolynomial.algebraMap_eq, algebraMap_smul, smul_neg]

private theorem swap_end_other (k : Fin T.vars) (hi : k ≠ i) (hj : k ≠ j) (a : ℕ) :
    T.partialOp k (V a) = 0 := by
  apply swap_regular T i j D a
  beta_reduce
  rw [← map_smul, D.spec, swap_diff_coeff, map_sub,
    swap_diff_pow _ _ hi, swap_diff_pow _ _ hj, sub_self, swap_coeff, zero_smul, smul_zero]

private theorem swap_end_leibniz (p : A) (a : ℕ) (k : Fin T.vars) :
    T.partialOp k (p • V a) =
      jacksonPolynomial k p • (V a + (C h * X k : A) • T.partialOp k (V a)) +
        p • T.partialOp k (V a) :=
  swap_partial_mul T k p _ _ (swap_regular T i j D a) _ (D.spec a)

private theorem swap_mono_split {n : ℕ} (j : Fin n) (μ : Fin n →₀ ℕ) (c : S) :
    (monomial μ c : P[n]) = monomial (μ.erase j) c * X j ^ μ j := by
  rw [← monomial_add_single, add_comm, Finsupp.single_add_erase]

private theorem swap_int_mono {n : ℕ} {E : Type*} [AddCommGroup E] [Module S E] [Module P[n] E]
    [IsScalarTower S P[n] E] (j : Fin n) (W : ℕ → E) (μ : Fin n →₀ ℕ) (c : S) :
    swap_integral j W (monomial μ c) = (monomial (μ.erase j) c : P[n]) • W (μ j) := by
  have hc (ν : Fin n →₀ ℕ) : monomial ν c = c • monomial ν 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul, swap_integral_monomial, hc (μ.erase j), smul_assoc]

private theorem swap_int_diff {n : ℕ} {E : Type*} [AddCommGroup E] [Module S E] [Module P[n] E]
    [IsScalarTower S P[n] E] (j : Fin n) (W : ℕ → E) (μ : Fin n →₀ ℕ) (c : S)
    (k : Fin n) (hk : k ≠ j) :
    swap_integral j W (jacksonPolynomial k (monomial μ c)) =
      jacksonPolynomial k (monomial (μ.erase j) c) • W (μ j) := by
  have hsub : (μ - Finsupp.single k 1).erase j = μ.erase j - Finsupp.single k 1 := by
    ext u
    by_cases hu : u = j
    · subst u
      rw [Finsupp.tsub_apply, Finsupp.erase_same, Finsupp.erase_same, zero_tsub]
    rw [Finsupp.erase_ne hu, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.erase_ne hu]
  rw [jackson_monomial, map_smul, swap_int_mono, hsub, jackson_monomial, Finsupp.erase_ne hk,
    Finsupp.tsub_apply, Finsupp.single_eq_of_ne hk.symm, tsub_zero, smul_assoc]

-- B integrates in y, F evaluates at y = x, and G uses the twisted endpoint values.
local notation "B" => swap_integral j V
local notation "F" => swap_integral j (fun a ↦ (X i : A)^a • e₀)
local notation "G" => swap_integral j (fun a ↦ V a + hxi • T.partialOp i (V a))

private theorem swap_deriv_y (p : A) : T.partialOp j (B p) = p • e₀ := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_smul]
  | monomial μ c =>
    rw [swap_int_mono, swap_end_leibniz, jackson_monomial, Finsupp.erase_same, qInt_eq_sum,
      Finset.range_zero, Finset.sum_empty, zero_smul, zero_smul, zero_add, swap_end_y,
      ← mul_smul, ← swap_mono_split]

private theorem swap_deriv_x (p : A) :
    T.partialOp i (B p) = G (jacksonPolynomial i p) - F p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, map_add, add_sub_add_comm]
  | monomial μ c =>
    rw [swap_int_mono, swap_end_leibniz, swap_int_diff _ _ _ _ _ D.ne,
      swap_int_mono, swap_end_x, smul_neg, smul_neg, sub_eq_add_neg]

private theorem swap_deriv_other (k : Fin T.vars) (hi : k ≠ i) (hj : k ≠ j) (p : A) :
    T.partialOp k (B p) = B (jacksonPolynomial k p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial μ c =>
    rw [swap_int_mono, swap_end_leibniz, swap_int_diff _ _ _ _ _ hj,
      swap_end_other _ _ _ _ k hi hj, smul_zero, add_zero, smul_zero, add_zero]

/-- The twist in the two-form coefficient differs from the integral by diagonal evaluation. -/
private theorem swap_correction (p : A) : G p = B p - hxi • F p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, smul_add, add_sub_add_comm]
  | monomial μ c =>
    rw [swap_int_mono, swap_int_mono, swap_int_mono, swap_end_x, smul_neg,
      smul_add, smul_neg, smul_comm _ hxi, sub_eq_add_neg]

private def diagVar {m : ℕ} (i j k : Fin m) := if k = j then i else k
local notation "ρ" => (MvPolynomial.rename (R := S) (diagVar i j))
local notation "σ" => Equiv.swap i j
local notation "β" => (MvPolynomial.rename (R := S) σ)
-- J integrates in x after interchanging the parameters.
local notation "J" => (LinearMap.comp B (AlgHom.toLinearMap β))

private theorem swap_diag (p : A) : F p = ρ p • e₀ := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, add_smul]
  | monomial μ c =>
    have hm : (μ.erase j).mapDomain (diagVar i j) = μ.erase j := by
      refine Eq.trans (Finsupp.mapDomain_congr (v₂ := μ.erase j) (g := id) rfl ?_)
        Finsupp.mapDomain_id
      intro k hk
      have hn : k ≠ j := by
        rintro rfl
        exact Finsupp.mem_support_iff.mp hk Finsupp.erase_same
      exact ite_eq_right hn
    have heq : ρ (monomial μ c) = monomial (μ.erase j) c * X i ^ μ j := by
      rw [swap_mono_split j μ, map_mul, map_pow, rename_X, show diagVar i j j = i from ite_eq_left rfl,
        rename_monomial, hm]
    rw [swap_int_mono, heq, mul_smul]

private theorem swap_diag_symm (hne : i ≠ j) (p : A) : F (β p) = F p := by
  have hu : (diagVar i j) ∘ σ = diagVar i j := by
    funext k
    simp only [Function.comp_apply, diagVar]
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_right hne]
    by_cases hkj : k = j
    · rw [hkj, Equiv.swap_apply_right, ite_eq_right hne, ite_eq_left rfl]
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [swap_diag, swap_diag, rename_rename, hu]

private theorem swap_diff_integrate (p : A) :
    B (jacksonPolynomial j p) = p • e₀ - F p := by
  rw [swap_diag, ← sub_smul p (ρ p) e₀]
  exact swap_fundamental i j _ _ (fun a ↦
    (D.spec a).trans (swap_coeff T _)) p

include D in
private theorem swap_rename_i (p : A) :
    β (jacksonPolynomial i p) = jacksonPolynomial j (β p) := by
  have hh : jacksonPolynomial (σ i) (β p) = β (jacksonPolynomial i p) :=
    D.rename i p
  rw [Equiv.swap_apply_left] at hh
  exact hh.symm

include D in
private theorem swap_rename_j (p : A) :
    β (jacksonPolynomial j p) = jacksonPolynomial i (β p) := by
  have hh : jacksonPolynomial (σ j) (β p) = β (jacksonPolynomial j p) :=
    D.rename j p
  rw [Equiv.swap_apply_right] at hh
  exact hh.symm

private theorem swap_scalar_zero (p : A) :
    J (jacksonPolynomial i p) - B (jacksonPolynomial j p) = T.coeff (β p) - T.coeff p := by
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, swap_rename_i T i j D, swap_diff_integrate,
    swap_diff_integrate, swap_diag_symm T i j D.ne, swap_coeff T (β p), swap_coeff T p]
  abel

private theorem swap_scalar_xx (p : A) :
    T.partialOp i (J p) - (J + G) (jacksonPolynomial j p) = -T.coeff p := by
  rw [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, swap_rename_j T i j D, swap_deriv_x,
    swap_correction, swap_correction, ← swap_rename_j T i j D, swap_diag_symm T i j D.ne,
    swap_diag_symm T i j D.ne, swap_diff_integrate, swap_coeff T p]
  abel

private theorem swap_scalar_xy (p : A) :
    (J + G) (jacksonPolynomial i p) - T.partialOp i (B p) = T.coeff (β p) := by
  rw [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    swap_rename_i T i j D, swap_diff_integrate, swap_diag_symm T i j D.ne, swap_deriv_x, swap_coeff T (β p)]
  abel

private theorem swap_G_y (p : A) : T.partialOp j (G p) = T.coeff p := by
  have hy : jacksonPolynomial j (ρ p) = 0 := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial μ c =>
      have hj : j ∉ Set.range (diagVar i j) := by
        rintro ⟨k, hk⟩
        unfold diagVar at hk
        split_ifs at hk with hkj
        · exact D.ne hk
        · exact hkj hk
      rw [rename_monomial, jackson_monomial, Finsupp.mapDomain_of_notMem_range _ _ hj,
        qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
  have hh : jacksonPolynomial j hxi = 0 := by
    rw [C_mul', map_smul, swap_jackson_X_ne _ _ D.ne, smul_zero]
  rw [swap_correction, map_sub, swap_deriv_y, swap_diag, ← mul_smul, ← swap_coeff T (hxi * ρ p),
    swap_diff_coeff, jacksonPolynomial_mul, hy, hh, mul_zero, zero_mul, add_zero,
    swap_coeff T 0, zero_smul, sub_zero, swap_coeff T p]

private theorem swap_scalar_pair (p : A) :
    T.partialOp j ((J + G) p) = T.coeff (β p) + T.coeff p := by
  rw [LinearMap.add_apply, map_add, swap_G_y, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    swap_deriv_y, swap_coeff T (β p)]

private theorem swap_ideal_pow (f : Fin T.vars → Fin T.vars)
    (hf : ∀ k, T.data.ε (X (f k)) = T.data.ε (X k)) (r : ℕ) (p : A) (hp : p ∈ I ^ r) :
    MvPolynomial.rename f p ∈ I ^ r := by
  let α := MvPolynomial.rename (R := S) f
  have heq : T.data.ε.comp α = T.data.ε := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, show α (X k) = X (f k) from rename_X f k, hf]
  have hle : I ≤ T.ordinaryIdeal.comap α := by
    rw [PolynomialPresentation.ordinaryIdeal, sup_le_iff]
    constructor
    · rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
        AlgHom.commutes]
      exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · intro z hz
      rw [Ideal.mem_comap]
      refine Ideal.mem_sup_right ?_
      rw [RingHom.mem_ker] at hz ⊢
      exact (AlgHom.congr_fun heq z).trans hz
  exact Ideal.le_comap_pow α r (Ideal.pow_right_mono hle r hp)

private theorem swap_J_cont (n : ℕ) : ∃ r, ∀ p ∈ I ^ r, (J p).val n = 0 := by
  obtain ⟨r, hr⟩ := swap_integral_cont T i j D n
  refine ⟨r, fun p hp ↦ hr (β p) (swap_ideal_pow T σ ?_ r p hp)⟩
  intro k
  by_cases hk : k = i
  · rw [hk, Equiv.swap_apply_left, D.aug]
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right, D.aug]
  rw [Equiv.swap_apply_of_ne_of_ne hk hj]

private theorem swap_G_cont (n : ℕ) : ∃ r, ∀ p ∈ I ^ r, (G p).val n = 0 := by
  obtain ⟨r, hr⟩ := swap_integral_cont T i j D n
  obtain ⟨s, hs⟩ := D.nil n
  refine ⟨max r s, fun p hp ↦ ?_⟩
  have hρ : ρ p ∈ I ^ s := by
    apply swap_ideal_pow T _ _ _ p (Ideal.pow_le_pow_right (le_max_right _ _) hp)
    intro k
    unfold diagVar
    split_ifs with hk
    · rw [hk, D.aug]
    · rfl
  have hb : swap_proj T n (B p) = 0 := hr p (Ideal.pow_le_pow_right (le_max_left _ _) hp)
  have hz := Submodule.smul_mem_smul hρ
    (Submodule.mem_top : swap_proj T n e₀ ∈ (⊤ : Submodule A (Q n)))
  rw [hs, Submodule.mem_bot] at hz
  suffices swap_proj T n (G p) = 0 from this
  rw [swap_correction, swap_diag, map_sub, map_smul, map_smul, hb, hz, smul_zero, sub_zero]

private theorem adic_val_eq_zero_of_le {Z : Type*} [CommRing Z] {U : Ideal Z}
    (x : AdicCompletion U Z) {m n : ℕ} (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.property hmn, hx, map_zero]

private theorem swap_maps_exist :
    ∃ (L R' W : H →ₗ[S] M),
      (∀ p : A, L (ι p) = J p ∧ R' (ι p) = B p ∧ W (ι p) = G p) ∧
      ∀ n, ∃ r, ∀ x : H, x.val r = 0 →
        (L x).val n = 0 ∧ (R' x).val n = 0 ∧ (W x).val n = 0 := by
  obtain ⟨l, hl, cl⟩ := swap_lift T _ (swap_J_cont T i j D)
  obtain ⟨r, hr, cr⟩ := swap_lift_exists T i j D
  obtain ⟨w, hw, cw⟩ := swap_lift T _ (swap_G_cont T i j D)
  refine ⟨l, r, w, fun p ↦ ⟨hl p, hr p, hw p⟩, fun n ↦ ?_⟩
  obtain ⟨a, ha⟩ := cl n
  obtain ⟨b, hb⟩ := cr n
  obtain ⟨c, hc⟩ := cw n
  exact ⟨a+b+c, fun x hx' ↦ ⟨ha x (adic_val_eq_zero_of_le _ (by omega) hx'),
    hb x (adic_val_eq_zero_of_le _ (by omega) hx'), hc x (adic_val_eq_zero_of_le _ (by omega) hx')⟩⟩

private theorem swap_other_G (k : Fin T.vars) (hi : k ≠ i) (hj : k ≠ j) (p : A) :
    T.partialOp k (G p) = G (jacksonPolynomial k p) := by
  rw [swap_correction, swap_correction, map_sub, swap_deriv_other T i j D k hi hj]
  congr 1
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, smul_add, map_add, hp, hq, map_add, map_add, smul_add]
  | monomial μ c =>
    have hz : jacksonPolynomial k (hxi * X i ^ μ j) = 0 := by
      rw [jacksonPolynomial_mul, swap_diff_pow _ _ hi, C_mul', map_smul,
        swap_jackson_X_ne _ _ hi.symm, smul_zero, zero_mul, mul_zero, add_zero]
    rw [swap_int_mono, swap_int_diff _ _ _ _ _ hj, smul_comm hxi, smul_comm hxi
      (jacksonPolynomial k _), ← mul_smul hxi, ← mul_smul, ← swap_coeff,
      swap_diff_coeff, jacksonPolynomial_mul, hz, mul_zero, add_zero, swap_coeff, mul_smul]

private theorem swap_other_J (k : Fin T.vars) (hi : k ≠ i) (hj : k ≠ j) (p : A) :
    T.partialOp k (J p) = J (jacksonPolynomial k p) := by
  have hd := D.rename k p
  rw [Equiv.swap_apply_of_ne_of_ne hi hj] at hd
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, swap_deriv_other T i j D k hi hj, hd]

private theorem swap_other_pair (k : Fin T.vars) (hi : k ≠ i) (hj : k ≠ j) (p : A) :
    T.partialOp k ((J + G) p) = (J + G) (jacksonPolynomial k p) := by
  rw [LinearMap.add_apply, map_add, swap_other_J _ _ _ _ k hi hj, swap_other_G _ _ _ _ k hi hj,
    LinearMap.add_apply]

private theorem swap_erase_double (μ : Fin T.vars →₀ ℕ) :
    (μ.erase j).erase i = (μ.erase i).erase j := by
  ext k
  by_cases hk : k = i
  · subst k
    by_cases h : i = j
    · subst i
      rfl
    rw [Finsupp.erase_same, Finsupp.erase_ne h, Finsupp.erase_same]
  by_cases hl : k = j
  · subst k
    rw [Finsupp.erase_ne hk, Finsupp.erase_same, Finsupp.erase_same]
  rw [Finsupp.erase_ne hk, Finsupp.erase_ne hl, Finsupp.erase_ne hl, Finsupp.erase_ne hk]

private theorem swap_J_monomial (μ : Fin T.vars →₀ ℕ) :
    J (monomial μ 1) = (monomial ((μ.erase i).erase j) 1 * X i ^ μ j : A) • V (μ i) := by
  have h₁ := Finsupp.mapDomain_apply_of_injective (σ).injective μ i
  have h₂ := Finsupp.mapDomain_apply_of_injective (σ).injective μ j
  rw [Equiv.swap_apply_left] at h₁
  rw [Equiv.swap_apply_right] at h₂
  have hm : ((μ.mapDomain σ).erase j).erase i = (μ.erase i).erase j := by
    ext k
    by_cases hk : k = i
    · subst k
      rw [Finsupp.erase_same, Finsupp.erase_ne D.ne, Finsupp.erase_same]
    by_cases hl : k = j
    · subst k
      rw [Finsupp.erase_ne hk, Finsupp.erase_same, Finsupp.erase_same]
    have he := Finsupp.mapDomain_apply_of_injective (σ).injective μ k
    rw [Equiv.swap_apply_of_ne_of_ne hk hl] at he
    rw [Finsupp.erase_ne hk, Finsupp.erase_ne hl, he, Finsupp.erase_ne hl, Finsupp.erase_ne hk]
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rename_monomial, swap_int_mono,
    swap_mono_split i, Finsupp.erase_ne D.ne, h₁, h₂, hm]

private theorem swap_monomials (μ : Fin T.vars →₀ ℕ) :
    let z : A := monomial μ 1
    let m : A := monomial ((μ.erase i).erase j) 1
    J z = (m * X i ^ μ j) • V (μ i) ∧
    B z = (m * X i ^ μ i) • V (μ j) ∧
    (J + G) z = m • ((X i : A) ^ μ j • V (μ i) +
      (X i : A) ^ μ i • (V (μ j) + hxi • T.partialOp i (V (μ j)))) := by
  dsimp only
  refine ⟨swap_J_monomial T i j D μ, ?_, ?_⟩
  · rw [swap_int_mono, swap_mono_split i (μ.erase j), Finsupp.erase_ne D.ne,
      swap_erase_double T i j]
  · rw [LinearMap.add_apply, swap_J_monomial, swap_int_mono, swap_mono_split i (μ.erase j),
      Finsupp.erase_ne D.ne, swap_erase_double T i j, mul_smul, mul_smul, ← smul_add]

/-- Extend each coefficient identity by density. We only need continuity at zero. -/
private def CoeffCont (f : H →ₗ[S] M) : Prop :=
  ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (f x).val n = 0

section
variable {T}

private theorem CoeffCont.sub {u v : H →ₗ[S] M} (hu : CoeffCont T u) (hv : CoeffCont T v) :
    CoeffCont T (u - v) := by
  intro n
  obtain ⟨a, ha⟩ := hu n
  obtain ⟨b, hb⟩ := hv n
  refine ⟨max a b, fun x hx ↦ ?_⟩
  exact (congrArg₂ (· - ·) (ha x (adic_val_eq_zero_of_le _ (le_max_left _ _) hx))
    (hb x (adic_val_eq_zero_of_le _ (le_max_right _ _) hx))).trans (sub_self _)

private theorem CoeffCont.add {u v : H →ₗ[S] M} (hu : CoeffCont T u) (hv : CoeffCont T v) :
    CoeffCont T (u + v) := by
  intro n
  obtain ⟨a, ha⟩ := hu n
  obtain ⟨b, hb⟩ := hv n
  refine ⟨max a b, fun x hx ↦ ?_⟩
  exact (congrArg₂ (· + ·) (ha x (adic_val_eq_zero_of_le _ (le_max_left _ _) hx))
    (hb x (adic_val_eq_zero_of_le _ (le_max_right _ _) hx))).trans (add_zero _)

private theorem CoeffCont.neg {u : H →ₗ[S] M} (hu : CoeffCont T u) :
    CoeffCont T (-u) := by
  intro n
  obtain ⟨a, ha⟩ := hu n
  exact ⟨a, fun x hx ↦ (congrArg Neg.neg (ha x hx)).trans neg_zero⟩

private theorem CoeffCont.pre {u : H →ₗ[S] M} (hu : CoeffCont T u) (k : Fin T.vars) :
    CoeffCont T (u.comp (T.ordinaryPartial k)) := by
  intro n
  obtain ⟨a, ha⟩ := hu n
  obtain ⟨b, hb⟩ := T.ordinaryPartial_cont k a
  exact ⟨b, fun x hx ↦ ha (T.ordinaryPartial k x) (hb x hx)⟩

private theorem CoeffCont.post {u : H →ₗ[S] M} (hu : CoeffCont T u) (k : Fin T.vars) :
    CoeffCont T ((T.partialOp k).comp u) := by
  intro n
  obtain ⟨a, ha⟩ := (T.partialOp_spec k).2 n
  obtain ⟨b, hb⟩ := hu a
  exact ⟨b, fun x hx ↦ ha (u x) (hb x hx)⟩

private theorem CoeffCont.ext {u v : H →ₗ[S] M} (hu : CoeffCont T u) (hv : CoeffCont T v)
    (huv : ∀ p : A, u (ι p) = v (ι p)) (x : H) : u x = v x := by
  apply sub_eq_zero.mp
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := hu.sub hv n
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (x.val a)
  have hz : (x - ι p).val a = 0 := by
    rw [AdicCompletion.val_sub_apply, ← hp]
    exact sub_self _
  have h := ha _ hz
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, huv, sub_self, sub_zero] at h
  exact h

end

private theorem swap_identities (f g' l r w : H →ₗ[S] M)
    (cf : CoeffCont T f) (cg : CoeffCont T g')
    (cl : CoeffCont T l) (cr : CoeffCont T r) (cw : CoeffCont T w)
    (hf : ∀ p, f (ι p) = T.coeff (β p)) (hg : ∀ p, g' (ι p) = T.coeff p)
    (hl : ∀ p, l (ι p) = J p) (hr : ∀ p, r (ι p) = B p) (hw : ∀ p, w (ι p) = (J + G) p) :
    Identities i j T.ordinaryPartial T.partialOp f g' l r w := by
  refine ⟨((cl.pre i).sub (cr.pre j)).ext (cf.sub cg) ?_,
    ((cl.post i).sub (cw.pre j)).ext cg.neg ?_,
    ((cw.pre i).sub (cr.post i)).ext cf ?_, (cl.post j).ext cf ?_,
    (cr.post j).ext cg ?_, (cw.post j).ext (cf.add cg) ?_, ?_⟩
  · intro p
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      T.ordinaryPartial_algebraMap, T.ordinaryPartial_algebraMap, hl, hr, LinearMap.sub_apply,
      hf, hg, swap_scalar_zero]
  · intro p
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hl,
      T.ordinaryPartial_algebraMap, hw, LinearMap.neg_apply, hg, swap_scalar_xx]
  · intro p
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hr,
      T.ordinaryPartial_algebraMap, hw, hf, swap_scalar_xy]
  · intro p
    rw [LinearMap.comp_apply, hl, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      hf, swap_deriv_y, swap_coeff T (β p)]
  · intro p
    rw [LinearMap.comp_apply, hr, hg, swap_deriv_y, swap_coeff T p]
  · intro p
    rw [LinearMap.comp_apply, hw, LinearMap.add_apply f, hf, hg, swap_scalar_pair]
  · intro k hi hj x
    refine ⟨(cl.post k).ext (cl.pre k) ?_ x, (cr.post k).ext (cr.pre k) ?_ x,
      (cw.post k).ext (cw.pre k) ?_ x⟩
    · intro p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, T.ordinaryPartial_algebraMap,
        hl, hl, swap_other_J _ _ _ _ k hi hj]
    · intro p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, T.ordinaryPartial_algebraMap,
        hr, hr, swap_deriv_other _ _ _ _ k hi hj]
    · intro p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, T.ordinaryPartial_algebraMap,
        hw, hw, swap_other_pair _ _ _ _ k hi hj]

/-- Paper: Complete Proposition A.3.4.14, pp. 493–494. The two single integrals
and the twisted coefficient of dx ∧ dy extend continuously, and satisfy the
coefficient equations of the homotopy. -/
theorem exists_integrals (f g' : H →ₗ[S] M)
    (hf : ∀ p, f (ι p) = T.coeff (β p)) (hg : ∀ p, g' (ι p) = T.coeff p)
    (cf : ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (f x).val n = 0)
    (cg : ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (g' x).val n = 0) :
    ∃ l r w : H →ₗ[S] M,
      Identities i j T.ordinaryPartial T.partialOp f g' l r w ∧
      (∀ μ : Fin T.vars →₀ ℕ,
        let z := ι (monomial μ 1)
        let m : A := monomial ((μ.erase i).erase j) 1
        l z = (m * X i ^ μ j) • V (μ i) ∧
        r z = (m * X i ^ μ i) • V (μ j) ∧
        w z = m • ((X i : A) ^ μ j • V (μ i) +
          (X i : A) ^ μ i • (V (μ j) + hxi • T.partialOp i (V (μ j))))) ∧
      ∀ n, ∃ a, ∀ x : H, x.val a = 0 →
        (l x).val n = 0 ∧ (r x).val n = 0 ∧ (w x).val n = 0 := by
  obtain ⟨l, r, u, h, c⟩ := swap_maps_exist T i j D
  have cl : CoeffCont T l := fun n ↦ by
    obtain ⟨a, ha⟩ := c n
    exact ⟨a, fun x hx ↦ (ha x hx).1⟩
  have cr : CoeffCont T r := fun n ↦ by
    obtain ⟨a, ha⟩ := c n
    exact ⟨a, fun x hx ↦ (ha x hx).2.1⟩
  have cu : CoeffCont T u := fun n ↦ by
    obtain ⟨a, ha⟩ := c n
    exact ⟨a, fun x hx ↦ (ha x hx).2.2⟩
  have hw (p : A) : (l + u) (ι p) = (J + G) p := by
    rw [LinearMap.add_apply, (h p).1, (h p).2.2, LinearMap.add_apply]
  refine ⟨l, r, l + u, swap_identities T i j D f g' l r (l + u) cf cg cl cr (cl.add cu)
    hf hg (fun p ↦ (h p).1) (fun p ↦ (h p).2.1) hw, fun μ ↦ ?_, fun n ↦ ?_⟩
  · dsimp only
    rw [hw, (h _).1, (h _).2.1]
    exact swap_monomials T i j D μ
  · obtain ⟨a, ha⟩ := c n
    refine ⟨a, fun x hx ↦ ?_⟩
    obtain ⟨hl, hr, hu⟩ := ha x hx
    exact ⟨hl, hr, (congrArg₂ (· + ·) hl hu).trans (add_zero _)⟩

end SwapExtension
end Masullo.ADI.Transposition
