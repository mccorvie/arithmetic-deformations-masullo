module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ApproximateIdempotent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_HenselianLift
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Sections

/-!
# Idempotents after inverting p and completing the plus ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
variable {R U : Type u} [CommRing R] [CommRing U]
variable [Algebra A R] [Algebra V U] [Algebra R U] [Algebra A U]
variable [IsScalarTower A R U] [IsScalarTower A V U]
variable (p : ℕ)
variable [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]


open TensorProduct

/-- Reflection of idempotents over any finite projective algebra.
This works even when the completion map has a kernel. -/
theorem reflectsIdem (hA : HenselianPair A (Ideal.span {(p : A)})) (hv : IsRegular (p : V))
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Projective R B] :
    ReflectsIdem R U B := by
  let : Algebra A B := (algebraMap R B).comp (algebraMap A R) |>.toAlgebra
  let : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨n, v, l, hb, hi⟩ := integral_frame p A R B
  intro x y hx hy hxy
  have hz : ∀ i, Within p A 1 (l i (x - y)) := by
    intro i
    apply generic_reflects (U := U) p hv hr
    rw [← coefficient_one, tmul_sub, hxy, sub_self, map_zero]
    exact Within.zero _ _ _
  obtain ⟨z, ht, he⟩ := integral_error p v l hb hi _ hz
  exact unique_integral_error p hA hx hy ht he

/-- Lift an idempotent by one approximation of all coordinates and
henselianity on the integral closure. -/
theorem liftsIdem (hA : HenselianPair A (Ideal.span {(p : A)}))
    (hV : HenselianPair V (Ideal.span {(p : V)})) (hv : IsRegular (p : V))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Projective R B] :
    LiftsIdem R U B := by
  let : Algebra A B := (algebraMap R B).comp (algebraMap A R) |>.toAlgebra
  let : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨n, v, l, hb, hi⟩ := integral_frame p A R B
  intro y hy
  obtain ⟨b, z, hz, h₁, w, hw, h₂⟩ := approximate_idempotent p hv hd hr v l hb hi y hy
  obtain ⟨e, he, t, ht, h₃⟩ := lift_integral_error p hA hz h₁
  let j : B →ₐ[R] U ⊗[R] B := Algebra.TensorProduct.includeRight
  have h₄ : IsIntegral V (j t) := extend_integral ht
  refine ⟨e, he, unique_integral_error p hV (he.map j) hy (h₄.add hw) ?_⟩
  change j b - y = p * w at h₂
  rw [mul_add, ← h₂, ← map_natCast j p, ← map_mul, ← h₃, map_sub, sub_add_sub_cancel]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
