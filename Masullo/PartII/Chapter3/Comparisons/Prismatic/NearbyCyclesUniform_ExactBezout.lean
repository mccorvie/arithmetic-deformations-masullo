module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_LiftBezout
public import StacksFrontier.RingTheory.Henselian.Pair.Operations
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PerturbSpan

/-!
# Correcting an approximate Bézout identity in the monic quotient
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial AdjoinRoot

variable {A : Type u} [CommRing A] (p : ℕ)

/-- The approximate identity gives p^k times a unit in the finite
quotient, where p lies in the Jacobson radical. Lift the corrected
identity back to the polynomial ring. -/
theorem exact_bezout (hA : HenselianPair A (Ideal.span {(p : A)}))
    {k : ℕ} {Q L M : A[X]} (hQ : Q.Monic)
    (he : C ((p : A)^(k+1)) ∣ L * Q + M * Q.derivative - C ((p : A)^k)) :
    ∃ L' M' : A[X], L' * Q + M' * Q.derivative = C ((p : A)^k) := by
  have : Module.Finite A (AdjoinRoot Q) := hQ.finite_adjoinRoot
  have hj : (p : AdjoinRoot Q) ∈ Ring.jacobson (AdjoinRoot Q) := by
    have h := henselianPair_map_of_isIntegral (B := AdjoinRoot Q) _ hA
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
    rw [← Ideal.jacobson_bot]
    exact h.1 (Ideal.subset_span (Set.mem_singleton _))
  apply bezout_of_derivative_bound p
  have hh := map_dvd (aeval (root Q)) he
  rw [aeval_C, map_pow, map_natCast, map_sub, map_add, map_mul, map_mul,
    aeval_eq Q, mk_self, mul_zero, zero_add, aeval_C,
    map_pow (algebraMap A (AdjoinRoot Q)), map_natCast (algebraMap A (AdjoinRoot Q)),
    pow_succ] at hh
  exact (dvd_mul_left _ _).trans (associated_of_error p hj hh).symm.dvd

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
