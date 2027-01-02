module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# A Bézout identity from a bound on the derivative in the quotient
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial AdjoinRoot

variable {A : Type u} [CommRing A] (p : ℕ)

/-- In the standard monogenic presentation the derivative bound in
the quotient lifts to an exact Bézout identity, with the same exponent. -/
theorem bezout_of_derivative_bound {Q : A[X]} {k : ℕ}
    (hd : aeval (root Q) Q.derivative ∣ (p : AdjoinRoot Q)^k) :
    ∃ L M : A[X], L * Q + M * Q.derivative = C ((p : A)^k) := by
  obtain ⟨b, hb⟩ := hd
  obtain ⟨M, rfl⟩ := AdjoinRoot.mk_surjective b
  have h : Q ∣ C ((p : A)^k) - M * Q.derivative := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_mul,
      aeval_C, map_pow, map_natCast, hb, aeval_eq M, mul_comm, sub_self]
  obtain ⟨L, hL⟩ := h
  exact ⟨L, M, by rw [mul_comm L Q]; exact (sub_eq_iff_eq_add.mp hL).symm⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
