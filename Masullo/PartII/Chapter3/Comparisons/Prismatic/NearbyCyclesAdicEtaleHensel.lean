module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.Henselian.Basic

/-!
# Lifting approximate roots on integral étale charts

Complete, Theorem II.3.8.4.1, p. 211. These are auxiliary algebraic lemmas for
the nearby cycles comparison. A power of p bounds both the derivative and the
element inverted on the chart. All the lifting takes place in the plus ring.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open Polynomial

variable {p k : ℕ}

section Hensel

variable {D : Type*} [CommRing D] {F G : D[X]} {y : D}

section Lifting

/-- Separate the constant and linear terms before scaling the variable. -/
private theorem taylor_remainder (F : D[X]) (y : D) :
    ∃ Q : D[X], ∀ x : D, F.eval (x + y) =
      x ^ 2 * Q.eval x + (F.eval y + F.derivative.eval y * x) := by
  have h : X ^ 2 ∣ taylor y F - (C (F.eval y) + C (F.derivative.eval y) * X) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, fun x ↦ ?_⟩
  rw [← taylor_eval, sub_eq_iff_eq_add.mp hQ, eval_add, eval_mul, eval_pow, eval_X,
    eval_add, eval_C, eval_mul, eval_C, eval_X]

/-- Scale the increment by p^k. Writing p^k = F.derivative.eval y * a
gives the normalized polynomial explicitly, without division in D.
Its constant term is in (p), so Hensel supplies the last power of p. -/
private theorem lift_root [IsAdicComplete (Ideal.span {(p : D)}) D]
    (hd : F.derivative.eval y ∣ (p : D) ^ k)
    (hf : (p : D) ^ (2 * k + 1) ∣ F.eval y) :
    ∃ z : D, F.eval z = 0 ∧ (p : D) ^ (k + 1) ∣ z - y := by
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hf
  obtain ⟨Q, hQ⟩ := taylor_remainder F y
  let H := C ((p : D) * (a * b)) + X + X ^ 2 * (C a * Q.comp (C ((p : D) ^ k) * X))
  have h0 : H.eval 0 ∈ Ideal.span {(p : D)} := by
    simp only [H, eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have h1 : H.derivative.eval 0 = 1 := by
    simp [H, derivative_mul]
  obtain ⟨x, hx, hxp⟩ := H.exists_isRoot_sub_mem h0 (by rw [h1, map_one]; exact isUnit_one)
  refine ⟨(p : D) ^ k * x + y, ?_, ?_⟩
  · calc
      _ = (p : D) ^ k * F.derivative.eval y * H.eval x := by
        rw [pow_succ, two_mul, pow_add] at hb
        rw [hQ, hb]
        simp only [H, eval_add, eval_C, eval_X, eval_mul, eval_pow, eval_comp, ha]
        ring
      _ = 0 := by rw [hx.eq_zero, mul_zero]
  · rw [add_sub_cancel_right, pow_succ]
    rw [sub_zero, Ideal.mem_span_singleton] at hxp
    exact mul_dvd_mul_left _ hxp

end Lifting

/-- An evaluation dividing p^k still does so after changing the input by
a multiple of p^(k+1). The two evaluations differ by a unit factor. -/
theorem eval_dvd_pow_of_close (hD : PlusRing p D) {z : D}
    (hg : G.eval y ∣ (p : D) ^ k) (hz : (p : D) ^ (k + 1) ∣ z - y) :
    G.eval z ∣ (p : D) ^ k := by
  have : IsAdicComplete (Ideal.span {(p : D)}) D := hD.1
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hz.trans (sub_dvd_eval_sub z y G)
  have hu := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson _
    (Ideal.mem_span_singleton_self (p : D))) (a * b)
  have he : G.eval z = G.eval y * ((p : D) * (a * b) + 1) := by
    rw [sub_eq_iff_eq_add.mp hb, pow_succ, ha]
    ring
  rw [he, hu.mul_right_dvd]
  exact ⟨a, ha⟩

/-- Hensel lifting with a common bound for the derivative and the element
inverted on the étale chart. -/
theorem etale_hensel (hD : PlusRing p D)
    (hd : F.derivative.eval y ∣ (p : D) ^ k) (hg : G.eval y ∣ (p : D) ^ k)
    (hf : (p : D) ^ (2 * k + 1) ∣ F.eval y) :
    ∃ z : D, F.eval z = 0 ∧ (p : D) ^ (k + 1) ∣ z - y ∧ G.eval z ∣ (p : D) ^ k := by
  have : IsAdicComplete (Ideal.span {(p : D)}) D := hD.1
  obtain ⟨z, hz, hzy⟩ := lift_root hd hf
  exact ⟨z, hz, hzy, eval_dvd_pow_of_close hD hg hzy⟩

/-- With different bounds, take their maximum for the lifting precision.
The original bound for the inverted element is retained at the root. -/
theorem etale_hensel_of_bounds (hD : PlusRing p D) {k₁ k₂ : ℕ}
    (hd : F.derivative.eval y ∣ (p : D) ^ k₁) (hg : G.eval y ∣ (p : D) ^ k₂)
    (hf : (p : D) ^ (2 * max k₁ k₂ + 1) ∣ F.eval y) :
    ∃ z : D, F.eval z = 0 ∧ (p : D) ^ (max k₁ k₂ + 1) ∣ z - y ∧
      G.eval z ∣ (p : D) ^ k₂ := by
  have : IsAdicComplete (Ideal.span {(p : D)}) D := hD.1
  obtain ⟨z, hz, hzy⟩ := lift_root (hd.trans (pow_dvd_pow _ (le_max_left k₁ k₂))) hf
  exact ⟨z, hz, hzy, eval_dvd_pow_of_close hD hg
    ((pow_dvd_pow _ (Nat.succ_le_succ (le_max_right k₁ k₂))).trans hzy)⟩

end Hensel

section Approximation

variable {W : Type*} [CommRing W] {F G : W[X]} {t y : W}

/-- Approximating an exact solution at the precision required for lifting
preserves both original bounds and gives the residual estimate. -/
theorem etale_approx_of_bounds (hW : PlusRing p W) {k₁ k₂ : ℕ}
    (ht : F.eval t = 0) (hd : F.derivative.eval t ∣ (p : W) ^ k₁)
    (hg : G.eval t ∣ (p : W) ^ k₂) (hy : (p : W) ^ (2 * max k₁ k₂ + 1) ∣ y - t) :
    F.derivative.eval y ∣ (p : W) ^ k₁ ∧ G.eval y ∣ (p : W) ^ k₂ ∧
      (p : W) ^ (2 * max k₁ k₂ + 1) ∣ F.eval y := by
  refine ⟨eval_dvd_pow_of_close hW hd ((pow_dvd_pow _ (by omega)).trans hy),
    eval_dvd_pow_of_close hW hg ((pow_dvd_pow _ (by omega)).trans hy), ?_⟩
  simpa only [ht, sub_zero] using hy.trans (sub_dvd_eval_sub y t F)

/-- An approximation modulo p^(2k+1) of a root with common bound p^k
satisfies all three hypotheses for `etale_hensel`. -/
theorem etale_approx (hW : PlusRing p W) (ht : F.eval t = 0)
    (hd : F.derivative.eval t ∣ (p : W) ^ k) (hg : G.eval t ∣ (p : W) ^ k)
    (hy : (p : W) ^ (2 * k + 1) ∣ y - t) :
    F.derivative.eval y ∣ (p : W) ^ k ∧ G.eval y ∣ (p : W) ^ k ∧
      (p : W) ^ (2 * k + 1) ∣ F.eval y := by
  simpa only [max_self] using etale_approx_of_bounds hW ht hd hg (y := y)
    (by simpa only [max_self] using hy)

end Approximation

end Masullo.Foundations.PrismaticSite.AdicConstants
