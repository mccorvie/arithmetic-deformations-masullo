module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TensorFrame
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Approximation

/-!
# Approximating idempotent coordinates
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

universe u
variable {B R U : Type u} [CommRing B] [CommRing R] [CommRing U]
    [Algebra R B] [Algebra R U]
variable {n : ℕ}

/-- One coordinate of the defect of idempotence for the sum with the
specified coefficients, evaluated in the extended algebra. -/
@[expose] def defect (v : Fin n → B) (l : B →ₗ[R] R) (x : Fin n → U) : U :=
  let b := ∑ i, x i ⊗ₜ[R] v i
  coefficient U l (b * b - b)

theorem controlled_defect (p : ℕ) (V : Type u) [CommRing V] [Algebra V U]
    [IsLocalization.Away (p : V) U] (v : Fin n → B) (l : B →ₗ[R] R) (x : Fin n → U) :
    Controlled p V x (defect v l) := by
  unfold defect
  simp only [map_sub, Finset.sum_mul, Finset.mul_sum, map_sum,
    Algebra.TensorProduct.tmul_mul_tmul, coefficient_tmul]
  apply Controlled.sub
  · apply Controlled.sum
    intro i
    apply Controlled.sum
    intro j
    exact (Controlled.const _).mul ((Controlled.proj _).mul (Controlled.proj _))
  · apply Controlled.sum
    intro i
    exact (Controlled.const _).mul (Controlled.proj _)

theorem defect_over (v : Fin n → B) (l : B →ₗ[R] R) (r : Fin n → R) :
    defect v l (algebraMap R U ∘ r) =
      algebraMap R U (l ((∑ i, r i • v i) * (∑ i, r i • v i) - (∑ i, r i • v i))) := by
  simp only [defect, Function.comp_apply]
  rw [← tensor_present]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← tmul_sub, coefficient_one]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
