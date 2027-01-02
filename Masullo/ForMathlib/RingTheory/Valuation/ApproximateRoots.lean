module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Approximate roots over complete valuation domains

For a monic polynomial of degree d and a nonzero t, sufficiently
accurate roots are concentrated in finitely many residue classes
modulo t. We select one class in an ultrafilter by division by a
linear polynomial. This does not require a finite residue field or
a simple root.
-/

public section
noncomputable section

namespace Masullo.ForMathlib.ValuationRing

open Polynomial Filter

variable {R : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]

private theorem cancel_power {t w z : R} (ht : t ≠ 0) (hw : ¬ t ∣ w)
    {d : ℕ} (h : t ^ (d + 1) ∣ w * z) : t ^ d ∣ z := by
  obtain ⟨u,hu⟩ := _root_.ValuationRing.cond w t
  rcases hu with hu | hu
  · have he : t ^ (d + 1) ∣ t * z := by
      rw [← hu, mul_right_comm, hu]
      exact dvd_mul_of_dvd_left h u
    obtain ⟨v,hv⟩ := he
    rw [pow_succ', mul_assoc] at hv
    exact ⟨v,mul_left_cancel₀ ht hv⟩
  · exact (hw ⟨u,hu.symm⟩).elim

private theorem monic_step {P : R[X]} (hp : P.Monic)
    (hd : 0 < P.natDegree) (y : R) :
    (P /ₘ (X - C y)).Monic := by
  have hdeg : (X - C y).degree ≤ P.degree := by
    rw [degree_X_sub_C, degree_eq_natDegree hp.ne_zero]
    exact_mod_cast hd
  exact (leadingCoeff_divByMonic_of_monic (monic_X_sub_C y) hdeg).trans hp

private theorem divided_difference (P : R[X]) (x y : R) :
    (x - y) * (P /ₘ (X - C y)).eval x = P.eval x - P.eval y := by
  have h := congrArg (eval x) (X_sub_C_mul_divByMonic_eq_sub_modByMonic P y)
  rwa [modByMonic_X_sub_C_eq_C_eval, eval_mul, eval_sub, eval_X, eval_C, eval_sub,
    eval_C] at h

private theorem one_residue {α : Type*} (U : Ultrafilter α) (x : α → R)
    {t : R} (ht : t ≠ 0) (d : ℕ) {P : R[X]} (hp : P.Monic) (hd : P.natDegree = d)
    (h : ∀ᶠ i in (U : Filter α), t ^ (d + 1) ∣ P.eval (x i)) :
    ∃ y : R, ∀ᶠ i in (U : Filter α), t ∣ x i - y := by
  induction d generalizing P with
  | zero =>
    rw [hp.natDegree_eq_zero.mp hd] at h
    refine ⟨0,h.mono fun i hi => ?_⟩
    rw [zero_add, pow_one, eval_one] at hi
    exact hi.trans (one_dvd _)
  | succ n ih =>
    obtain ⟨j,hj⟩ := h.exists
    by_cases hb : ∀ᶠ i in (U : Filter α), t ∣ x i - x j
    · exact ⟨x j,hb⟩
    refine ih (monic_step hp (hd.symm ▸ Nat.succ_pos n) (x j)) ?_ ?_
    · rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hd, Nat.add_sub_cancel]
    refine (h.and (Ultrafilter.eventually_not.mpr hb)).mono fun i hi => ?_
    apply cancel_power ht hi.2
    rw [divided_difference]
    exact dvd_sub hi.1 hj

open Ideal

private theorem smod_pow (s x y : R) (n : ℕ) :
    x ≡ y [SMOD ((span {s} ^ n) • (⊤ : Submodule R R))] ↔ s ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton]

/-- A monic polynomial with roots to arbitrary precision over the
complete valuation domain R has a root in R. -/
theorem exists_root_of_approximate (s : R) (hs : s ≠ 0) [IsAdicComplete (span {s}) R]
    {P : R[X]} (hp : P.Monic) (h : ∀ n : ℕ, ∃ x : R, s ^ n ∣ P.eval x) :
    ∃ x : R, P.IsRoot x := by
  choose x hx using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), s ^ n ∣ P.eval (x i) := by
    refine ((eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)).mono fun i hi => ?_
    exact dvd_trans (pow_dvd_pow s hi) (hx i)
  have res (k : ℕ) : ∃ y : R, ∀ᶠ i in (U : Filter ℕ), s ^ k ∣ x i - y := by
    apply one_residue U x (pow_ne_zero k hs) P.natDegree hp rfl
    rw [← pow_mul]
    exact hU _
  choose y hy using res
  have hc {m n : ℕ} (hmn : m ≤ n) :
      y m ≡ y n [SMOD ((span {s} ^ m) • (⊤ : Submodule R R))] := by
    rw [smod_pow]
    obtain ⟨i,hi,hj⟩ := ((hy m).and (hy n)).exists
    simpa only [sub_sub_sub_cancel_left] using
      dvd_sub (dvd_trans (pow_dvd_pow s hmn) hj) hi
  obtain ⟨z,hz⟩ := IsPrecomplete.prec (I := span {s}) (M := R) inferInstance (f := y) hc
  refine ⟨z, IsHausdorff.haus (I := span {s}) (M := R) inferInstance (P.eval z) fun n => ?_⟩
  rw [smod_pow, sub_zero]
  obtain ⟨i,hi,hj⟩ := ((hy n).and (hU n)).exists
  have ht : s ^ n ∣ x i - z := by
    rw [← sub_add_sub_cancel (x i) (y n) z]
    exact dvd_add hi ((smod_pow _ _ _ _).mp (hz n))
  have he := ht.trans (sub_dvd_eval_sub (x i) z P)
  simpa only [sub_sub_cancel] using dvd_sub hj he

end Masullo.ForMathlib.ValuationRing
