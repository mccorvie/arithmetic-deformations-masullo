module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_SimpleCorrection
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PerturbDivides

/-!
# Correcting a root with an explicit derivative bound
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial

variable {D : Type u} [CommRing D] (p : ℕ) [HenselianRing D (Ideal.span {(p : D)})]

/-- Given an element with known derivative bound and a new polynomial
close at that element to the stated orders, produce the new root modulo p
and preserve the derivative bound at the original element. -/
theorem bounded_correction {k : ℕ} {d : D} (F : D[X]) (a : D)
    (hd : d ∣ (p : D)^k)
    (hd' : (p : D)^(k+1) ∣ F.derivative.eval a - d)
    (hf : (p : D)^(2*k+1) ∣ F.eval a) :
    (F.derivative.eval a ∣ (p : D)^k) ∧
    ∃ b : D, F.eval b = 0 ∧ (p : D) ∣ b - a := by
  have hj : (p : D) ∈ Ring.jacobson D :=
    HenselianRing.jac (I := Ideal.span {(p : D)}) (Ideal.subset_span (Set.mem_singleton _))
  have h : F.derivative.eval a ∣ (p : D)^k :=
    (denominator_associated p hj hd (dvd_sub_comm.mp hd')).symm.dvd.trans hd
  have hsq : (F.derivative.eval a)^2 * (p : D) ∣ F.eval a := by
    rw [pow_succ, mul_comm 2 k, pow_mul] at hf
    exact (mul_dvd_mul_right (pow_dvd_pow_of_dvd h 2) _).trans hf
  obtain ⟨b, hb, hb'⟩ := correction F a hsq
  exact ⟨h, b, hb, (dvd_mul_left _ _).trans hb'⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
