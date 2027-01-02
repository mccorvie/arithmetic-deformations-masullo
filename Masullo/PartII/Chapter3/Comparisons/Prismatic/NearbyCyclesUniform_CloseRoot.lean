module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_BoundedCorrection
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Root lifting for a coefficientwise perturbation over the base ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial

variable {V D : Type u} [CommRing V] [CommRing D] [Algebra V D] (p : ℕ)
variable {P Q : V[X]}

/-- A bound on polynomial coefficients controls evaluations after any
scalar extension. -/
theorem eval_close {n : ℕ} (he : C ((p : V)^n) ∣ Q - P) (a : D) :
    (p : D)^n ∣ aeval a Q - aeval a P := by
  simpa only [map_sub, aeval_C, map_pow, map_natCast] using map_dvd (aeval a) he

/-- The same p-power still divides the difference of derivatives. -/
theorem derivative_close {n : ℕ} (he : C ((p : V)^n) ∣ Q - P) :
    C ((p : V)^n) ∣ Q.derivative - P.derivative := by
  obtain ⟨L, hL⟩ := he
  rw [← map_sub, hL, derivative_mul, derivative_C, zero_mul, zero_add]
  exact dvd_mul_right _ _

/-- At precision 2k+1 a root of P with derivative dividing p^k lifts
to a root of Q inside the given Henselian algebra, congruent modulo p. -/
theorem close_root [HenselianRing D (Ideal.span {(p : D)})] {k : ℕ}
    (he : C ((p : V)^(2*k+1)) ∣ Q - P) (a : D)
    (ha : aeval a P = 0) (hd : aeval a P.derivative ∣ (p : D)^k) :
    ∃ b : D, aeval b Q = 0 ∧ (p : D) ∣ b - a := by
  have hq := eval_close p he a
  rw [ha, sub_zero] at hq
  have hh := bounded_correction p (Q.map (algebraMap V D)) a hd
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap] at hh
  have hd' := eval_close p (derivative_close p he) a
  obtain ⟨b, hb, h⟩ := (hh ((pow_dvd_pow _ (by omega : k+1 ≤ 2*k+1)).trans hd') hq).2
  exact ⟨b, by rwa [eval_map_algebraMap] at hb, h⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
