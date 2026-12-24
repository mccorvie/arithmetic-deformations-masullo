module

public import Masullo.Foundations.PrismaticSite.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Linear_Imports

/-!
# Lifting an infinite basis over a complete base

Ch, Proposition 1.1.2, pp. 3–4. We compute the derived fibre by its Tor groups.
The kernel argument works for an arbitrary presentation, including a completed
direct sum. In particular the source need not be a finite module.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChRetraction

open CategoryTheory CategoryTheory.Limits TensorProduct TauCeti
open Masullo.Foundations.PrismaticSite

variable {A : Type} [CommRing A] {I J : Ideal A}
  {P M : Type} [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]

/-- Continuous extension to a classically complete target. -/
def extend (I : Ideal A) [IsAdicComplete I M] (f : P →ₗ[A] M) :
    AdicCompletion I P →ₗ[A] M :=
  (AdicCompletion.ofLinearEquiv I M).symm.toLinearMap ∘ₗ
    (AdicCompletion.map I f).restrictScalars A

theorem extend_of (I : Ideal A) [IsAdicComplete I M] (f : P →ₗ[A] M) (x : P) :
    extend I f (AdicCompletion.of I P x) = f x := by
  simp only [extend, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of, LinearEquiv.coe_toLinearMap, AdicCompletion.ofLinearEquiv_symm_of]

/-- Density at every finite precision, also for infinitely generated modules. -/
theorem approximate (hI : I.FG) (z : AdicCompletion I P) (n : ℕ) :
    ∃ x : P, z - AdicCompletion.of I P x ∈ I ^ n • (⊤ : Submodule A (AdicCompletion I P)) := by
  obtain ⟨x, hx⟩ := (I ^ n • (⊤ : Submodule A P)).mkQ_surjective (AdicCompletion.eval I P n z)
  exact ⟨x, by rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker,
    map_sub, AdicCompletion.eval_of, hx, sub_self]⟩

/-- Equality on the dense submodule determines a linear map to a separated target. -/
theorem completion_ext (hI : I.FG) [IsHausdorff I M] {f g : AdicCompletion I P →ₗ[A] M}
    (h : ∀ x, f (AdicCompletion.of I P x) = g (AdicCompletion.of I P x)) : f = g := by
  apply LinearMap.ext
  intro z
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  obtain ⟨x, hx⟩ := approximate hI z n
  rw [SModEq.sub_mem]
  have hm := Submodule.smul_top_le_comap_smul_top (I ^ n) (f - g) hx
  simpa only [Submodule.mem_comap, map_sub, LinearMap.sub_apply, h, sub_self, sub_zero] using hm

/-- Complete flatness kills every positive derived fibre group, also for a
larger ideal. Degree zero is the ordinary tensor product. -/
theorem tor_reduction (hIJ : I ≤ J) (h : IsCompletelyFlatModule A I (ModuleCat.of A M))
    (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat A) n).obj (ModuleCat.of A M)).obj (ModuleCat.of A (A ⧸ J))) := by
  refine tor_vanish_of_completelyFlat_of_pow_annihilates _ _ 1 le_rfl h ?_ n hn
  rw [pow_one]
  refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun a ha x _ => ?_)
  change a • (x : A ⧸ J) = 0
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ ha),
    zero_mul]

section Kernel

open MonoidalCategory

private theorem tensor_inj (ht : IsZero (((Tor (ModuleCat A) 1).obj
    (ModuleCat.of A M)).obj (ModuleCat.of A (A ⧸ J)))) :
    Function.Injective (J.subtype.lTensor M) := by
  let X := ModuleCat.of A M
  have hex := LinearMap.exact_subtype_mkQ J
  let S := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
  have hs := ModuleCat.shortComplex_shortExact S hex J.injective_subtype J.mkQ_surjective
  have hm := ((tensorLeft X).leftDerived_exact_δ₂ hs 0).mono_g (ht.eq_of_src _ _)
  suffices Mono ((tensorLeft X).map S.f) from (ModuleCat.mono_iff_injective _).mp this
  rw [← NatIso.naturality_1 (tensorLeft X).leftDerivedZeroIsoSelf S.f]
  infer_instance

private def act (J : Ideal A) (M : Type) [AddCommGroup M] [Module A M] : M ⊗[A] J →ₗ[A] M :=
  (TensorProduct.rid A M).toLinearMap ∘ₗ J.subtype.lTensor M

private theorem act_natural (f : P →ₗ[A] M) (z : P ⊗[A] J) :
    act J M (f.rTensor J z) = f (act J P z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [act, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, rid_tmul, map_smul]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem act_range (J : Ideal A) (M : Type) [AddCommGroup M] [Module A M] :
    (act J M).range = J • ⊤ := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul x a =>
      simp only [act, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, rid_tmul]
      exact Submodule.smul_mem_smul a.property Submodule.mem_top
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · refine Submodule.smul_le.mpr fun a ha x _ => ⟨x ⊗ₜ[A] (⟨a, ha⟩ : J), ?_⟩
    simp only [act, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      rid_tmul, Submodule.coe_subtype]

-- Right exactness lifts the relation to J ⊗ ker f, since J ⊗ M → M is injective.
private theorem ker_divisible (f : P →ₗ[A] M) (hs : Function.Surjective f)
    (hk : f.ker ≤ J • (⊤ : Submodule A P)) (hi : Function.Injective (J.subtype.lTensor M)) :
    J • (⊤ : Submodule A f.ker) = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← act_range] at hk ⊢
  obtain ⟨z, hz⟩ := hk x.property
  have he : f.rTensor J z = 0 := by
    apply (TensorProduct.rid A M).injective.comp hi
    change act J M _ = act J M 0
    rw [act_natural, hz, LinearMap.mem_ker.mp x.property, map_zero]
  obtain ⟨w, hw⟩ := (rTensor_exact J (LinearMap.exact_subtype_ker_map f) hs z).mp he
  exact ⟨w, Subtype.ext ((act_natural f.ker.subtype w).symm.trans
    (by rw [hw, hz]))⟩

end Kernel

/-- Paper: Ch Proposition 1.1.2, p. 4, (1.1.2). Lift a basis from the ordinary
fibre at J to the I-completion, for cofinal I ≤ J. Derived Nakayama kills the
kernel once complete flatness has lifted the relations. -/
theorem bijective_extend (hI : I.FG) (hJ : J.FG) (hIJ : I ≤ J) {k : ℕ} (hk : J ^ k ≤ I)
    [IsAdicComplete I M] (hflat : IsCompletelyFlatModule A I (ModuleCat.of A M))
    (f : P →ₗ[A] M) (hs : ∀ y, ∃ x, y - f x ∈ J • (⊤ : Submodule A M))
    (hi : ∀ x, f x ∈ J • (⊤ : Submodule A M) → x ∈ J • (⊤ : Submodule A P)) :
    Function.Bijective (extend I f) := by
  let g := extend I f
  have h₁ := (pow_one I).le.trans hIJ
  have : IsAdicComplete I (AdicCompletion I P) := AdicCompletion.isAdicComplete hI
  have : IsAdicComplete J (AdicCompletion I P) := IsAdicComplete.of_pow_le_of_pow_le hk h₁
  have : IsAdicComplete J M := IsAdicComplete.of_pow_le_of_pow_le hk h₁
  have hg : Function.Surjective g := by
    apply surjective_of_mkQ_comp_surjective (I := J)
    intro q
    obtain ⟨y, rfl⟩ := (J • (⊤ : Submodule A M)).mkQ_surjective q
    obtain ⟨x, hx⟩ := hs y
    refine ⟨AdicCompletion.of I P x, ?_⟩
    rw [LinearMap.comp_apply, show g _ = f x from extend_of I f x]
    exact ((Submodule.Quotient.eq _).mpr hx).symm
  have hker : g.ker ≤ J • (⊤ : Submodule A (AdicCompletion I P)) := by
    intro z hz
    obtain ⟨x, hx⟩ := approximate hI z 1
    rw [pow_one] at hx
    have hd := (Submodule.smul_mono hIJ (le_refl (⊤ : Submodule A (AdicCompletion I P)))) hx
    have hm := Submodule.smul_top_le_comap_smul_top J g hd
    rw [Submodule.mem_comap, map_sub, LinearMap.mem_ker.mp hz, zero_sub, neg_mem_iff,
      show g _ = f x from extend_of I f x] at hm
    have hy : AdicCompletion.of I P x ∈ J • (⊤ : Submodule A (AdicCompletion I P)) :=
      Submodule.smul_top_le_comap_smul_top J (AdicCompletion.of I P) (hi x hm)
    simpa only [sub_add_cancel] using add_mem hd hy
  have hK := ker_divisible g hg hker (tensor_inj (tor_reduction hIJ hflat 1 Nat.zero_lt_one))
  have hD : IsDerivedComplete J (AdicCompletion I P) := .of_isAdicComplete
  have hz := (hD.ker .of_isAdicComplete g).subsingleton_of_smul_top_eq_top hJ hK
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hz), hg⟩

end Masullo.ADII.Scholze.PComplete.ChRetraction
