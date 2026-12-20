module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter2.Globalisation.Topologies_Fibre_Imports

/-! # The characteristic-two fibre of a finite chart

Complete I.2.3.3.2, p. 66. The quotient of the integral normal base by 2
is a field, and 2 is regular on the normal charts. This allows termwise
specialization even though the alternating complex is unbounded above.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open PowerDescent PowerDescent.NormalCone CochainComplex.DerivedExtensionScalars
open scoped TensorProduct Pointwise

attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "U" => (completeBase 3 3)
local notation "J" => (Ideal.span {algebraMap S U (cycl 3)})
local notation "L" => (U ⧸ J)
local notation "I" => (Ideal.span {(2 : L)})
local notation "q" => (Ideal.Quotient.mk I)
local notation "π" => (Ideal.Quotient.mk J)
local notation "F" => (S ⧸ (Ideal.span {(2 : S), cycl 3} : Ideal S))

private theorem unit_factor {R : Type} [CommRing R] {x y z : R} (hx : x ≠ 0)
    (hy : IsUnit y) (he : x * y = z) (hz : z ≠ 0 → IsUnit z) : ∃ b, x * b = 1 := by
  subst z
  have h : x * y ≠ 0 := fun h => hx (hy.mul_right_cancel (h.trans (zero_mul _).symm))
  exact isUnit_iff_exists_inv.mp (isUnit_of_mul_isUnit_left (hz h))

private theorem residue_isField (hF : IsField F) (hnt : Nontrivial (L ⧸ I)) : IsField (L ⧸ I) := by
  let f := (q).comp ((π).comp (algebraMap S U))
  have hf : Ideal.span {(2 : S), cycl 3} ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_ofNat]
      exact (map_ofNat q 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self _))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      change q (π (algebraMap S U (cycl 3))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  let φ := Ideal.Quotient.lift _ f hf
  have hunit (x : S) (hx : f x ≠ 0) : IsUnit (f x) := by
    let z := Ideal.Quotient.mk (Ideal.span {(2 : S), cycl 3}) x
    have hz : z ≠ 0 := fun he => hx ((congrArg φ he).trans (map_zero φ))
    exact (isUnit_iff_exists_inv.mpr (hF.mul_inv_cancel hz)).map φ
  refine ⟨hnt.exists_pair_ne, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := completeBase_localization 3 3
  obtain ⟨⟨x, s⟩, he⟩ := IsLocalization.surj (completeDenominators 3 3) c
  have hs := (IsLocalization.map_units U s).map ((q).comp π)
  have he' : q (π c) * f s = f x := by
    exact (map_mul ((q).comp π) _ _).symm.trans (congrArg ((q).comp π) he)
  exact unit_factor ha hs he' (hunit x)

private theorem two_regular : IsRegular (2 : L) := by
  have := completeBase_flat 3 3
  have hi : IsSMulRegular L (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (by decide : (2 : ℤ) ≠ 0))
  have h : IsLeftRegular (2 : L) := by
    intro x y he
    apply hi
    simpa only [zsmul_eq_mul, Int.cast_ofNat] using he
  exact ⟨h, h.right_of_commute (fun b => mul_comm _ b)⟩

section Tensor

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

private theorem tensor_two (t : R) (h : IsRegular (2 : B ⧸ Ideal.span {algebraMap R B t})) :
    IsSMulRegular ((R ⧸ Ideal.span {t}) ⊗[R] B) (2 : R ⧸ Ideal.span {t}) := by
  let K := Ideal.span {t}
  let e := TensorProduct.quotTensorEquivQuotSMul B K
  have hs (y : (R ⧸ K) ⊗[R] B) : ∃ x : B, (1 : R ⧸ K) ⊗ₜ[R] x = y := by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul K x).trans hx)⟩
  let r := Ideal.Quotient.mk (Ideal.span {algebraMap R B t})
  have hk (x : B) : (1 : R ⧸ K) ⊗ₜ[R] x = 0 ↔ r x = 0 := by
    rw [← e.injective.eq_iff, map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
      Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    simp only [Submodule.mem_top, true_and, Algebra.smul_def, eq_comm]
    rfl
  intro x y hxy
  obtain ⟨u, hu⟩ := hs (x - y)
  have hz : (1 : R ⧸ K) ⊗ₜ[R] ((2 : B) * u) = 0 := by
    rw [two_mul, TensorProduct.tmul_add, hu, ← two_smul (R ⧸ K), smul_sub, sub_eq_zero]
    exact hxy
  have hv := (hk _).mp hz
  rw [map_mul, map_ofNat] at hv
  exact sub_eq_zero.mp (hu.symm.trans ((hk u).mpr (h.left (hv.trans (mul_zero _).symm))))

end Tensor

private theorem flat_two {B : Type} [CommRing B] (f : L →+* B) (hf : f.Flat) :
    IsRegular (2 : B) := by
  let _ := f.toAlgebra
  have : Module.Flat L B := hf
  have h : IsSMulRegular B (2 : L) := Module.Flat.isSMulRegular_of_isRegular two_regular
  have hl : IsLeftRegular (2 : B) := by
    intro x y he
    apply h
    change (2 : L) • x = (2 : L) • y
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat]
    exact he
  exact ⟨hl, hl.right_of_commute (fun b => mul_comm _ b)⟩

private theorem regular_extend (C : CochainComplex (ModuleCat.{0} L) ℕ)
    (hC : ∀ n, IsSMulRegular (C.X n) (2 : L)) (i : ℤ) :
    IsSMulRegular ((C.extend ComplexShape.embeddingUpNat).X i) (2 : L) := by
  by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := (C.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hC n)
  · have := ModuleCat.subsingleton_of_isZero
      (C.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

/-- Paper: Complete Proposition I.2.3.3.2, p. 66. On finite normal
charts the derived fibre in characteristic two is computed term by term. -/
public theorem finite_comparison {k : Type} [CommRing k] [Nontrivial k] (g : L →+* k)
    (h2 : (2 : k) = 0) (hF : IsField F)
    (A : smoothRings.FullSubcategory) (V : generatingSets A.obj) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} g).comparison.app
      (AffineDescent.finiteChart 3 3 A V)) := by
  have hI : I ≤ RingHom.ker g := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_ofNat, h2]
  let u := Ideal.Quotient.lift I g hI
  have : Nontrivial (L ⧸ I) := u.domain_nontrivial
  have he : u.comp q = g := RingHom.ext fun _ => rfl
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat q u (RingHom.Flat.of_isField (residue_isField hF this) u)
  apply Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular I 2 rfl two_regular
  apply regular_extend (Normal.model 3 3 none A V)
  intro j
  exact tensor_two (algebraMap S U (cycl 3)) (B := (Normal.nerve 3 3 none A V).ring j)
    (flat_two _ (integralScalar_flat 3 3 A V j))

end Masullo.Complete.Globalisation.LineDescent
