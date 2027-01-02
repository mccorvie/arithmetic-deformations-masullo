module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Frame
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Precision
public import Mathlib.RingTheory.Localization.Integral

/-!
# Integral projective frames in the generic algebra
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

universe u
variable {A R B : Type u} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
variable (p : ℕ)

/-- Scale each vector separately. Scaling its functional inversely
preserves the reconstruction formula on the generic algebra. -/
theorem integral_frame (A : Type u) [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
    [IsLocalization.Away (p : A) R] (B : Type u) [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower A R B] [Module.Finite R B] [Module.Projective R B] :
    ∃ (n : ℕ) (v : Fin n → B) (l : Fin n → B →ₗ[R] R),
      (∀ x, ∑ i, l i x • v i = x) ∧ ∀ i, IsIntegral A (v i) := by
  obtain ⟨n, v, l, h⟩ := exists_frame R B
  have aux (i : Fin n) : ∃ u : Rˣ, IsIntegral A ((u : R) • v i) := by
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Submonoid.powers (p : A)) (v i) (Algebra.IsIntegral.isIntegral (R := R) (v i))
    obtain ⟨u, hu⟩ := IsLocalization.map_units R m
    exact ⟨u, by rw [hu, IsScalarTower.algebraMap_smul]; exact hm⟩
  choose t ht using aux
  refine ⟨n, fun i => (t i : R) • v i, fun i => (↑(t i)⁻¹ : R) • l i, fun x => ?_, ht⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h x)
  rw [LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_right_comm,
    Units.inv_mul, one_mul]

theorem integral_sum {ι : Type*} [Fintype ι] {f : ι → B}
    (h : ∀ i, IsIntegral A (f i)) : IsIntegral A (∑ i, f i) :=
  (integralClosure A B).sum_mem (fun i _ => h i)

/-- An integral frame detects p-divisibility in the integral closure. -/
theorem integral_error {n : ℕ} (v : Fin n → B) (l : Fin n → B →ₗ[R] R)
    (h : ∀ x, ∑ i, l i x • v i = x) (hv : ∀ i, IsIntegral A (v i))
    (x : B) (hx : ∀ i, Within p A 1 (l i x)) :
    ∃ z : B, IsIntegral A z ∧ x = p * z := by
  choose a ha using hx
  refine ⟨∑ i, algebraMap A B (a i) * v i,
    integral_sum (fun i => isIntegral_algebraMap.mul (hv i)), ?_⟩
  rw [← h x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, pow_one, Algebra.smul_def, map_mul, map_natCast, ← IsScalarTower.algebraMap_apply,
    mul_assoc]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
