module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PolynomialReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CloseRoot

/-!
# Approximating a Bézout identity before correcting in the quotient
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V] (p : ℕ)

private theorem mul_close {D : Type*} [CommRing D] {a b c d x : D}
    (h : x ∣ a - b) (k : x ∣ c - d) : x ∣ a * c - b * d := by
  rw [← sub_add_sub_cancel (a * c) (a * d), ← mul_sub, ← sub_mul]
  exact dvd_add (dvd_mul_of_dvd_right k _) (dvd_mul_of_dvd_left h _)

/-- If the input has a Bézout bound p^k, the approximated equation
has a Bézout identity modulo p^m. No exact polynomial lifting is required. -/
theorem approximate_bezout {m k : ℕ}
    (hd : ∀ x : V, ∃ a : A, (p : V)^m ∣ x - algebraMap A V a)
    (hr : ∀ a : A, (p : V)^m ∣ algebraMap A V a → (p : A)^m ∣ a)
    {P L M : V[X]} {Q : A[X]}
    (h : L * P + M * P.derivative = C ((p : V)^k))
    (he : C ((p : V)^m) ∣ Q.map (algebraMap A V) - P) :
    ∃ L' M' : A[X], C ((p : A)^m) ∣
      (L' * Q + M' * Q.derivative) - C ((p : A)^k) := by
  obtain ⟨L', hL⟩ := polynomial_dense _ hd L
  obtain ⟨M', hM⟩ := polynomial_dense _ hd M
  refine ⟨L', M', polynomial_reflects p hr _ ?_⟩
  rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    map_C, map_pow (algebraMap A V), map_natCast (algebraMap A V), ← derivative_map, ← h, add_sub_add_comm]
  exact dvd_add (mul_close hL he) (mul_close hM (derivative_close p he))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
