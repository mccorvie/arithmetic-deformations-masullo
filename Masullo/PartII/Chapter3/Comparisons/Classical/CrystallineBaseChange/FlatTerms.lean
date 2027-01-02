module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.TensorModel
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Complete II.3.8.2.5, p. 208. Regularity of the prime on an ordinary tensor
product over a crystalline prism, from flatness on the closed fibre alone. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.FlatTerms

open CategoryTheory EtaleModel
open scoped TensorProduct

universe u

section Tensor

variable {T : Type u} [CommRing T] {r : T}
local notation "k" => T ⧸ Ideal.span (singleton r : Set T)

private theorem tmul_eq_zero {M : Type u} [AddCommGroup M] [Module T M] (z : M) :
    (1 : k) ⊗ₜ[T] z = 0 ↔ ∃ y, z = r • y := by
  let e := TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {r})
  have h : e ((1 : k) ⊗ₜ[T] z) = Submodule.Quotient.mk z := by
    exact (TensorProduct.quotTensorEquivQuotSMul_mk_tmul _ (1 : T) z).trans (by rw [one_smul])
  rw [← map_eq_zero_iff e e.injective, h, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy.symm⟩⟩

private theorem exists_one_tmul {M : Type u} [AddCommGroup M] [Module T M] (x : k ⊗[T] M) :
    ∃ z, x = (1 : k) ⊗ₜ[T] z := by
  induction x with
  | tmul a z =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a • z, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, (TensorProduct.tmul_add _ _ _).symm⟩

/-- An injection which stays injective modulo r stays injective modulo r after
tensoring with a module whose reduction is flat. -/
private theorem reduce_injective {K F C : Type u} [AddCommGroup K] [AddCommGroup F] [AddCommGroup C]
    [Module T K] [Module T F] [Module T C] [Module.Flat k (k ⊗[T] C)] (i : K →ₗ[T] F)
    (hi : ∀ z y, i z = r • y → ∃ w, z = r • w) (z : K ⊗[T] C) (y : F ⊗[T] C)
    (hz : i.rTensor C z = r • y) : ∃ w, z = r • w := by
  let j : k ⊗[T] K →ₗ[k] k ⊗[T] F := i.baseChange k
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := exists_one_tmul x
    have h : (1 : k) ⊗ₜ[T] i x = 0 := (LinearMap.baseChange_tmul (A := k) (f := i) 1 x).symm.trans hx
    obtain ⟨y, hy⟩ := (tmul_eq_zero _).mp h
    exact (tmul_eq_zero _).mpr (hi x y hy)
  have hj' := Module.Flat.rTensor_preserves_injective_linearMap (M := k ⊗[T] C) j hj
  let e (M : Type u) [AddCommGroup M] [Module T M] :=
    TensorProduct.AlgebraTensorModule.distribBaseChange T k M C
  have he (x : K ⊗[T] C) : e F ((1 : k) ⊗ₜ[T] i.rTensor C x) =
      j.rTensor _ (e K ((1 : k) ⊗ₜ[T] x)) := by
    induction x with
    | tmul a c => simp [e, j]
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  apply (tmul_eq_zero z).mp
  apply (e K).injective
  apply hj'
  rw [map_zero, map_zero, ← he, (tmul_eq_zero _).mpr ⟨y, hz⟩, map_zero]

/-- If r is regular on S and on C and the reduction of C modulo r is flat, then
r is regular on the tensor product. No condition is needed on T. -/
theorem regular_tensor {S C : Type u} [AddCommGroup S] [Module T S] [AddCommGroup C] [Module T C]
    [Module.Flat k (k ⊗[T] C)] (hS : IsSMulRegular S r) (hC : IsSMulRegular C r) :
    IsSMulRegular (S ⊗[T] C) r := by
  let F := S →₀ T
  let π : F →ₗ[T] S := Finsupp.linearCombination T id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective T S
  let i := (LinearMap.ker π).subtype
  have hex : Function.Exact (i.rTensor C) (π.rTensor C) :=
    rTensor_exact C (LinearMap.exact_subtype_ker_map π) hπ
  have hF : IsSMulRegular (F ⊗[T] C) r := by
    classical
    let e : F ⊗[T] C ≃ₗ[T] S →₀ C := TensorProduct.finsuppScalarLeft T C S
    apply (e.toEquiv.isSMulRegular_congr (fun x => e.map_smul r x)).mpr
    intro x y h
    ext s
    exact hC (DFunLike.congr_fun h s)
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x hx
  obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective C hπ x
  rw [← map_smul] at hx
  obtain ⟨z, hz⟩ := (hex _).mp hx
  obtain ⟨w, rfl⟩ := reduce_injective i (fun z y h => by
    have h₀ : r • π y = 0 := by rw [← map_smul, ← h]; exact z.2
    have h₁ : π y = 0 := (isSMulRegular_iff_right_eq_zero_of_smul.mp hS) _ h₀
    exact ⟨⟨y, h₁⟩, Subtype.ext h⟩) z x hz
  rw [map_smul] at hz
  rw [← hF hz]
  exact (hex _).mpr ⟨w, rfl⟩

end Tensor

end Masullo.ADIV.PrimeComparison.FlatTerms
