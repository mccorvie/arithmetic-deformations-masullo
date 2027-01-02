module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TensorFrame

/-!
# Integral bounds transported to the uniformized algebra
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

universe u
variable {B R U : Type u} [CommRing B] [CommRing R] [CommRing U]
    [Algebra R B] [Algebra R U]
variable {n : ℕ}

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
variable [Algebra A R] [Algebra A B] [IsScalarTower A R B] [Algebra V U] [Algebra A U]
    [IsScalarTower A R U] [IsScalarTower A V U]
variable (p : ℕ)
open Algebra.TensorProduct

theorem extend_integral {b : B} (h : IsIntegral A b) :
    IsIntegral V ((1 : U) ⊗ₜ[R] b) :=
  (h.map (includeRight : B →ₐ[R] U ⊗[R] B)).tower_top

theorem pure_integral {b : B} (h : IsIntegral A b) (v : V) :
    IsIntegral V ((algebraMap V U v) ⊗ₜ[R] b) := by
  have ht : IsIntegral V (algebraMap V (U ⊗[R] B) v) := isIntegral_algebraMap
  have hb : IsIntegral V ((1 : U) ⊗ₜ[R] b) := extend_integral h
  simpa only [algebraMap_apply, tmul_mul_tmul, one_mul, mul_one] using ht.mul hb

theorem tensor_error (v : Fin n → B) (hv : ∀ i, IsIntegral A (v i))
    (x y : Fin n → U) (he : ∀ i, Within p V 1 (x i - y i)) :
    ∃ z : U ⊗[R] B, IsIntegral V z ∧
      (∑ i, x i ⊗ₜ[R] v i) - (∑ i, y i ⊗ₜ[R] v i) = p * z := by
  choose t ht using he
  refine ⟨∑ i, (algebraMap V U (t i)) ⊗ₜ[R] v i,
    integral_sum (fun i => pure_integral (hv i) (t i)), ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_tmul, ht, pow_one, ← map_natCast (algebraMap V (U ⊗[R] B)) p, algebraMap_apply,
    tmul_mul_tmul, one_mul, map_natCast]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
