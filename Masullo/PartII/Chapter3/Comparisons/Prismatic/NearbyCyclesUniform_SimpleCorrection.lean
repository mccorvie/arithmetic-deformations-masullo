module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Henselian.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Hensel correction in the original algebra with a nonunit derivative
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial

variable {D : Type*} [CommRing D]

private theorem split_eval (F : D[X]) (a x : D) :
    F.eval (x + a) =
      x * (x * ((taylor a F).divX.divX.eval x) + F.derivative.eval a) + F.eval a := by
  have H (P : D[X]) : P.eval x = x * P.divX.eval x + P.coeff 0 := by
    simpa only [eval_add, eval_mul, eval_X, eval_C] using
      congrArg (eval x) (X_mul_divX_add P).symm
  rw [← taylor_eval, H, H (taylor a F).divX, coeff_divX, zero_add,
    taylor_coeff_zero, taylor_coeff_one]

/-- If the value is divisible by the square of the derivative times r,
one can correct by a multiple of the derivative times r, inside D.
No cancellation or integrally closed hypothesis is required. -/
theorem correction {r : D} [HenselianRing D (Ideal.span {r})]
    (F : D[X]) (a : D) (he : (F.derivative.eval a)^2 * r ∣ F.eval a) :
    ∃ b : D, F.eval b = 0 ∧ F.derivative.eval a * r ∣ b - a := by
  obtain ⟨c, hc⟩ := he
  let d := F.derivative.eval a
  let P := (taylor a F).divX.divX
  let H := X * (X * P.comp (C d * X) + 1) + C (r * c)
  have h : H.eval 0 ∈ Ideal.span {r} := by
    simp only [H, eval_add, eval_mul, eval_X, zero_mul, zero_add, eval_C,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have h' : H.derivative.eval 0 = 1 := by simp [H, derivative_mul]
  obtain ⟨x, hx, hx'⟩ := H.exists_isRoot_sub_mem h (by rw [h', map_one]; exact isUnit_one)
  refine ⟨d * x + a, ?_, ?_⟩
  · calc
      _ = d^2 * H.eval x := by
        rw [split_eval, hc]
        simp only [H, P, d, eval_add, eval_mul, eval_X, eval_comp, eval_one, eval_C]
        ring
      _ = 0 := by rw [hx.eq_zero, mul_zero]
  · rw [add_sub_cancel_right]
    rw [sub_zero, Ideal.mem_span_singleton] at hx'
    exact mul_dvd_mul_left _ hx'

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
