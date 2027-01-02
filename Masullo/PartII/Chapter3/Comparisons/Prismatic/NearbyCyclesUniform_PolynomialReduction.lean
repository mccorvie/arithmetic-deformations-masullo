module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Transport of a scalar congruence to the polynomial ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]

/-- Density on coefficients gives polynomial approximations at the same precision. -/
theorem polynomial_dense (c : V) (hd : ∀ x : V, ∃ a : A, c ∣ x - algebraMap A V a)
    (P : V[X]) : ∃ Q : A[X], C c ∣ Q.map (algebraMap A V) - P := by
  induction P using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨F', hF'⟩ := hF
    obtain ⟨G', hG'⟩ := hG
    refine ⟨F' + G', ?_⟩
    rw [Polynomial.map_add, add_sub_add_comm]
    exact dvd_add hF' hG'
  | monomial n x =>
    obtain ⟨b, hb⟩ := hd x
    refine ⟨C b * X ^ n, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, ← C_mul_X_pow_eq_monomial,
      ← sub_mul, ← map_sub]
    exact dvd_mul_of_dvd_left (map_dvd C (dvd_sub_comm.mp hb)) _

/-- Reflecting scalar divisibility suffices for polynomial divisibility
by a constant, regardless of the degree after scalar extension. -/
theorem polynomial_reflects (p : ℕ) {k : ℕ}
    (hr : ∀ a : A, (p : V)^k ∣ algebraMap A V a → (p : A)^k ∣ a)
    (F : A[X]) (he : C ((p : V)^k) ∣ F.map (algebraMap A V)) :
    C ((p : A)^k) ∣ F := by
  rw [C_dvd_iff_dvd_coeff] at he ⊢
  intro i
  exact hr _ (by simpa only [coeff_map] using he i)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
