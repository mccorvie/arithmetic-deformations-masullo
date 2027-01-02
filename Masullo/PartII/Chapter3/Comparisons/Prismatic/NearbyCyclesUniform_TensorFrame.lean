module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_IntegralFrame

/-!
# Coordinates under scalar extension
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

universe u
variable {B R U : Type u} [CommRing B] [CommRing R] [CommRing U]
    [Algebra R B] [Algebra R U]
variable {n : ℕ}

/-- Extend an individual coordinate to the generic algebra after base change. -/
@[expose] def coefficient (U : Type u) [CommRing U] [Algebra R U] (l : B →ₗ[R] R) :
    U ⊗[R] B →ₗ[R] U :=
  (TensorProduct.rid R U).toLinearMap.comp (TensorProduct.map LinearMap.id l)

theorem coefficient_tmul (l : B →ₗ[R] R) (u : U) (v : B) :
    coefficient U l (u ⊗ₜ[R] v) = algebraMap R U (l v) * u := by
  rw [coefficient, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Algebra.smul_def]

theorem coefficient_one (l : B →ₗ[R] R) (x : B) :
    coefficient U l ((1 : U) ⊗ₜ[R] x) = algebraMap R U (l x) := by
  rw [coefficient_tmul, mul_one]

theorem tensor_recover (v : Fin n → B) (l : Fin n → B →ₗ[R] R)
    (h : ∀ b, ∑ i, l i b • v i = b) (x : U ⊗[R] B) :
    ∑ i, (coefficient U (l i) x) ⊗ₜ[R] v i = x := by
  induction x using TensorProduct.inductionOn with
  | tmul u b =>
    have hh := congrArg (fun z => u ⊗ₜ[R] z) (h b)
    simp only [tmul_sum, ← smul_tmul] at hh
    simpa only [coefficient_tmul, Algebra.smul_def] using hh
  | add x y hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]

theorem tensor_present (v : Fin n → B) (r : Fin n → R) :
    (1 : U) ⊗ₜ[R] (∑ i, r i • v i) = ∑ i, algebraMap R U (r i) ⊗ₜ[R] v i := by
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_tmul, Algebra.smul_def, mul_one]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
