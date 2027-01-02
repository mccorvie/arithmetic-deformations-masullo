module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Defect
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TensorError

/-!
# Descent to an approximate idempotent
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
variable [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]

/-- Descend a finite list of approximate coordinates of an idempotent.
The resulting element has integral error, both in the native algebra
and relative to the given idempotent over the completed plus ring. -/
theorem approximate_idempotent (hv : IsRegular (p : V))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    (v : Fin n → B) (l : Fin n → B →ₗ[R] R)
    (hb : ∀ x, ∑ i, l i x • v i = x) (hi : ∀ i, IsIntegral A (v i))
    (y : U ⊗[R] B) (hy : IsIdempotentElem y) :
    ∃ b z : B, IsIntegral A z ∧ b * b - b = p * z ∧
      ∃ w : U ⊗[R] B, IsIntegral V w ∧ (1 : U) ⊗ₜ[R] b - y = p * w := by
  let x := fun i => coefficient U (l i) y
  have e : (∑ i, x i ⊗ₜ[R] v i) = y := tensor_recover v l hb y
  have h₀ (i : Fin n) : defect v (l i) x = 0 := by
    simp only [defect, e, hy.eq, sub_self, map_zero]
  obtain ⟨r, h₁, h₂⟩ := approximate_tuple (R := R) p hd x (fun i => defect v (l i))
    (fun i => controlled_defect p V v (l i) x)
  let b := ∑ i, r i • v i
  have small (i : Fin n) : Within p A 1 (l i (b * b - b)) := by
    apply generic_reflects (U := U) p hv hr
    have ht := h₂ i
    rw [h₀, sub_zero, defect_over] at ht
    exact ht
  obtain ⟨z, hz, eq⟩ := integral_error p v l hb hi _ small
  refine ⟨b, z, hz, eq, ?_⟩
  have h := tensor_error (R := R) p v hi (algebraMap R U ∘ r) x h₁
  rw [e] at h
  dsimp only [b]
  rw [tensor_present]
  exact h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
