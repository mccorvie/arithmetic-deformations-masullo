module

public import Masullo.PartI.Chapter3.Periods.GaussianObstruction
public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodCoefficientBridge

/-!
# Detecting the degree-zero Gaussian obstruction at a single prime

Paper: Complete Theorem I.3.5.3.2, p. 104. For this example it suffices to
test the product equation over one period ring, since the Betti module is free.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open scoped TensorProduct
open Masullo.ADII.Scholze TauCeti

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)

variable {p : Nat.Primes} [Fact p.val.Prime]

section

private theorem injective_away {R S U V : Type} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
    [Algebra R U] [Algebra S V] (x : R) (y : S)
    [IsLocalization.Away x U] [IsLocalization.Away y V] (a : R →+* S) (b : U →+* V)
    (ha : Function.Injective a) (h : a x = y)
    (hb : (algebraMap S V).comp a = b.comp (algebraMap R U)) : Function.Injective b := by
  subst y
  have he : b = IsLocalization.Away.map U V a x := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    exact hb.symm.trans (IsLocalization.map_comp _).symm
  rw [he, IsLocalization.Away.map_injective_iff]
  intro z hz
  exact ⟨0, by rw [ha (hz.trans (map_zero a).symm), mul_zero]⟩

/-- The specified Laurent series map is injective at each individual allowed prime. -/
theorem toTp_injective {N : ℕ+} (d : PeriodData N p) : Function.Injective d.toTp := by
  have : IsLocalization.Away (PowerSeries.X : D(N)) L(N) :=
    LaurentSeries.of_powerSeries_localization
  refine injective_away PowerSeries.X d.μ d.dw d.toTp ?_ d.dw_X d.toTp_comp
  let := d.dw.toAlgebra
  have : Module.Flat D(N) d.W := DtoW_flat d
  have : IsDomain B(N) := Localization.Away.isDomain (Int.natCast_ne_zero.mpr N.ne_zero)
  obtain ⟨_, _, ε, _, hμ, _⟩ := periodRing_witness p.val
  have : Nontrivial d.W := ⟨mu p.val ℂ_[p.val] ε, 0, hμ⟩
  exact FaithfulSMul.algebraMap_injective D(N) d.W

end

local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "L₂" => L(2)

section

variable (d : PeriodData 2 p)
local notation "T" => Localization.Away (PeriodData.μ d)
local instance periodAlgebra : Algebra L₂ T := d.toTp.toAlgebra

/-- Extension to the single period ring detects equality of two Betti classes. -/
theorem gaussianV_injective : Function.Injective (TensorProduct.mk L₂ T V₀ 1) := by
  have : Module.Free L₂ V₀ := Module.Free.of_equiv gaussianV.symm
  have : FaithfulSMul L₂ T := (faithfulSMul_iff_algebraMap_injective L₂ T).mpr (toTp_injective d)
  exact Module.Flat.tensorProduct_mk_injective L₂ V₀ T

/-- The two period-valued evaluations of a Betti class, in the order i, −i. -/
def values : (T ⊗[L₂] V₀) ≃ₗ[T] (T ⊗[L₂] (L₂ × L₂)) :=
  gaussianV.baseChange L₂ T _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The product equation on the
images of the original classes suffices to rule out descent at this prime. -/
theorem gaussian_no_descent
    (β : (T ⊗[L₂] Q₀) ≃ₗ[T] (T ⊗[L₂] V₀))
    (mul : ∀ x y, values d (β (1 ⊗ₜ[L₂] gaussianQMul x y)) =
      values d (β (1 ⊗ₜ[L₂] x)) * values d (β (1 ⊗ₜ[L₂] y)))
    (f : Q₀ ≃ₗ[L₂] V₀) : f.baseChange L₂ T _ _ ≠ β := by
  rintro rfl
  apply gaussian_no_multiplicative_equiv f
  intro x y
  apply gaussianV_injective d
  apply (values d).injective
  have h := mul x y
  simp only [LinearEquiv.baseChange_tmul] at h
  refine h.trans ?_
  simp only [TensorProduct.mk_apply, values, LinearEquiv.baseChange_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, gaussianV_mul]

end

end Masullo.Complete.BettiLattices.ProperBetaMaster
