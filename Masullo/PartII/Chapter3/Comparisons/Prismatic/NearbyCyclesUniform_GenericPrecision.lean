module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Tuple

/-!
# Scalar approximation and reflection after inverting p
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

omit [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U] in
theorem scalar_square (a : A) :
    algebraMap R U (algebraMap A R a) = algebraMap V U (algebraMap A V a) := by
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem generic_dense (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (n : ℕ) (y : U) : ∃ x : R, Within p V n (y - algebraMap R U x) := by
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (p : V) y
  obtain ⟨a, c, hc⟩ := hd (n + k) b
  obtain ⟨r, hr⟩ : algebraMap A R (p : A) ^ k ∣ algebraMap A R a :=
    (IsLocalization.Away.algebraMap_pow_isUnit (p : A) k).dvd
  refine ⟨r, c, (IsLocalization.Away.algebraMap_pow_isUnit (S := U) (p : V) k).mul_left_inj.mp ?_⟩
  have h := congrArg (algebraMap R U) hr
  rw [scalar_square (V := V), map_mul, map_pow, map_natCast, map_natCast, mul_comm] at h
  rw [sub_mul, hb, map_natCast, ← h, ← map_sub, hc, map_mul, map_pow,
    map_natCast, pow_add, mul_right_comm]

theorem generic_reflects (hv : IsRegular (p : V))
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    (n : ℕ) (y : R) (h : Within p V n (algebraMap R U y)) : Within p A n y := by
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (p : A) y
  obtain ⟨z, hz⟩ := h
  have ha : (p : V)^(n + k) ∣ algebraMap A V b := by
    have inj : Function.Injective (algebraMap V U) := by
      intro a b he
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (p : V) he
      exact (hv.pow n).left hn
    refine ⟨z, inj ?_⟩
    rw [← scalar_square (R := R), ← hb, map_mul, hz, map_pow, map_natCast, map_natCast,
      map_mul, map_pow, map_natCast, pow_add, mul_right_comm]
  obtain ⟨x, hx⟩ := hr _ _ ha
  refine ⟨x, (IsLocalization.Away.algebraMap_pow_isUnit (S := R) (p : A) k).mul_left_inj.mp ?_⟩
  rw [hb, hx, map_mul, map_pow, map_natCast, pow_add, mul_right_comm]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
