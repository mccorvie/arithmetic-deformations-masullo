module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Weights
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Restricted sums and the two-generator Nakayama argument
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

namespace FrameLift

section
open AdicCompletion Filter
variable {k M N ι : Type} [CommRing k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {I : Ideal k}

/-- Extend a linear map to an adically complete target. -/
def prolong (I : Ideal k) [IsAdicComplete I N] (f : M →ₗ[k] N) :
    AdicCompletion I M →ₗ[k] N :=
  (ofLinearEquiv I N).symm.toLinearMap.comp ((AdicCompletion.map I f).restrictScalars k)

theorem prolong_of [IsAdicComplete I N] (f : M →ₗ[k] N) (x : M) :
    prolong I f (of I M x) = f x := by
  change (ofLinearEquiv I N).symm (AdicCompletion.map I f (of I M x)) = _
  rw [map_of, ofLinearEquiv_symm_of]

theorem approx (fg : I.FG) (n : ℕ) (x : AdicCompletion I M) :
    ∃ y, x - of I M y ∈ I^n • (⊤ : Submodule k (AdicCompletion I M)) := by
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (eval I M n x)
  refine ⟨y, ?_⟩
  rw [pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, eval_of,
    Submodule.mkQ_apply, hy, sub_self]

theorem prolong_ext (fg : I.FG) [IsHausdorff I N] (f g : AdicCompletion I M →ₗ[k] N)
    (h : ∀ x, f (of I M x) = g (of I M x)) : f = g := by
  apply LinearMap.ext
  intro x
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  obtain ⟨y,hy⟩ := approx fg n x
  have he : (f-g) (x - of I M y) ∈ I^n • (⊤ : Submodule k N) :=
    Submodule.smul_top_le_comap_smul_top _ _ hy
  rwa [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h, sub_self, sub_zero,
    ← SModEq.sub_mem] at he

theorem mem_finsupp {x : ι →₀ M} (h : ∀ i, x i ∈ I • (⊤ : Submodule k M)) :
    x ∈ I • (⊤ : Submodule k (ι →₀ M)) := by
  have he : x = ∑ i ∈ x.support, Finsupp.single i (x i) := x.sum_single.symm
  rw [he]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_top_le_comap_smul_top _ (Finsupp.lsingle i) (h i)

local notation "C" => AdicCompletion I (ι →₀ M)
variable [IsAdicComplete I M] (fg : I.FG)

private theorem near (n : ℕ) (x : C) (y : ι →₀ M)
    (hy : x - of I _ y ∈ I^n • (⊤ : Submodule k C)) (i : ι) :
    prolong I (Finsupp.lapply i) x - y i ∈ I^n • (⊤ : Submodule k M) := by
  have h : prolong I (Finsupp.lapply i) (x - of I _ y) ∈ I^n • (⊤ : Submodule k M) :=
    Submodule.smul_top_le_comap_smul_top _ _ hy
  rwa [map_sub, prolong_of, Finsupp.lapply_apply] at h

include fg in
private theorem restricted (x : C) :
    (fun i => prolong I (Finsupp.lapply i) x) ∈ adicRestrictedSum I ι M := by
  intro n
  obtain ⟨y,hy⟩ := approx fg n x
  filter_upwards [y.support.finite_toSet.compl_mem_cofinite] with i hi
  have h := near n x y hy i
  rw [Finsupp.notMem_support_iff.mp hi, sub_zero] at h
  exact h

private def coords (fg : I.FG) : C →ₗ[k] adicRestrictedSum I ι M :=
  (LinearMap.pi (fun i : ι => prolong I (Finsupp.lapply i : (ι →₀ M) →ₗ[k] M))).codRestrict
    (adicRestrictedSum I ι M) (fun x => restricted fg x)

include fg in
private theorem coords_inj : Function.Injective (coords (ι := ι) (M := M) fg) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have := AdicCompletion.isAdicComplete (M := ι →₀ M) fg
  apply IsHausdorff.haus' (I := I)
  intro n
  obtain ⟨y,hy⟩ := approx fg n x
  rw [SModEq.sub_mem, sub_zero]
  have he : y ∈ I^n • (⊤ : Submodule k (ι →₀ M)) := by
    apply mem_finsupp
    intro i
    have hi : prolong I (Finsupp.lapply i) x = 0 :=
      congrArg (fun z : adicRestrictedSum I ι M => z.val i) hx
    have h := near n x y hy i
    rwa [hi, zero_sub, neg_mem_iff] at h
  have ht := Submodule.add_mem _ hy (Submodule.smul_top_le_comap_smul_top _ (of I _ ) he)
  rwa [sub_add_cancel] at ht

include fg in
private theorem coords_surj : Function.Surjective (coords (ι := ι) (M := M) fg) := by
  classical
  intro z
  have h (n : ℕ) : ∃ y : ι →₀ M, ∀ i, z.val i - y i ∈ I^n • (⊤ : Submodule k M) := by
    let s := {i | z.val i ∉ I^n • (⊤ : Submodule k M)}
    have hs : s.Finite := z.property n
    refine ⟨Finsupp.onFinset hs.toFinset (fun i => if i ∈ s then z.val i else 0)
      (fun i h => hs.mem_toFinset.mpr (by by_contra hi; exact h (ite_eq_right hi))), fun i => ?_⟩
    rw [Finsupp.onFinset_apply]
    split
    · rw [sub_self]; exact zero_mem _
    · rename_i hi
      rw [sub_zero]
      exact not_not.mp hi
  choose y hy using h
  have hy' (n : ℕ) : y n ≡ y (n+1) [SMOD (I^n • ⊤ : Submodule k (ι →₀ M))] := by
    rw [SModEq.sub_mem]
    apply mem_finsupp
    intro i
    rw [Finsupp.sub_apply, show y n i - y (n+1) i =
      (z.val i - y (n+1) i) - (z.val i - y n i) by abel]
    exact Submodule.sub_mem _ (Submodule.smul_mono_left
      (Ideal.pow_le_pow_right n.le_succ) (hy _ i)) (hy n i)
  let x : C := AdicCompletion.mk I _ (AdicCauchySequence.mk I _ y hy')
  refine ⟨x, Subtype.ext (funext fun i => ?_)⟩
  change prolong I (Finsupp.lapply i) x = z.val i
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  have hx : x - of I _ (y n) ∈ I^n • (⊤ : Submodule k C) := by
    rw [pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, eval_of, sub_eq_zero]
    rfl
  exact (SModEq.sub_mem.mpr (near n x (y n) hx i)).trans (SModEq.sub_mem.mpr (hy n i)).symm

/-- The completed direct sum is the module of adically restricted families. -/
def series (fg : I.FG) : C ≃ₗ[k] adicRestrictedSum I ι M :=
  LinearEquiv.ofBijective (coords fg) ⟨coords_inj fg, coords_surj fg⟩

theorem series_apply (fg : I.FG) (x : C) (i : ι) :
    (series fg x).val i = prolong I (Finsupp.lapply i) x := by rfl

/-- This is the degree-zero derived Nakayama argument. The Koszul
relation in the target ensures that the kernel reduces to zero too. -/
theorem pair_bijective (a b : k) (e : I = span {a,b}) (fg : I.FG)
    [IsAdicComplete I N] (f : M →ₗ[k] N)
    (rel : ∀ x y, a • x + b • y = (0 : N) → ∃ z, x = b • z ∧ y = -(a • z))
    (hs : ∀ y, ∃ x, f x - y ∈ I • (⊤ : Submodule k N))
    (hi : ∀ x, f x ∈ I • (⊤ : Submodule k N) → x ∈ I • (⊤ : Submodule k M)) :
    Function.Bijective f := by
  have sur : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro z
    obtain ⟨y,rfl⟩ := (I • (⊤ : Submodule k N)).mkQ_surjective z
    obtain ⟨x,hx⟩ := hs y
    exact ⟨x, SModEq.sub_mem.mpr hx⟩
  refine ⟨?_,sur⟩
  have hd : IsDerivedComplete I M := .of_isAdicComplete
  have hk := hd.ker (.of_isAdicComplete) f
  have ht : I • (⊤ : Submodule k (LinearMap.ker f)) = ⊤ := by
    apply top_unique
    rintro ⟨x,hx⟩ _
    rw [LinearMap.mem_ker] at hx
    have h := hi x (hx ▸ zero_mem _)
    rw [e, Ideal.span_insert, Submodule.sup_smul, Submodule.mem_sup,
      Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul] at h
    obtain ⟨_,hu,_,hv,rfl⟩ := h
    obtain ⟨u,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨v,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    have hxx := hx
    rw [map_add, map_smul, map_smul] at hx
    obtain ⟨z,hz,hz'⟩ := rel _ _ hx
    obtain ⟨w,rfl⟩ := sur z
    let u' : LinearMap.ker f := ⟨u-b • w, by rw [LinearMap.mem_ker,map_sub,map_smul,hz,sub_self]⟩
    let v' : LinearMap.ker f := ⟨v+a • w, by rw [LinearMap.mem_ker,map_add,map_smul,hz',neg_add_cancel]⟩
    have hh : a • u' + b • v' = (⟨_,hxx⟩ : LinearMap.ker f) := by
      apply Subtype.ext
      change a • (u-b • w) + b • (v+a • w) = a • u + b • v
      rw [smul_sub, smul_add, smul_comm a b]; abel
    rw [← hh]
    exact Submodule.add_mem _
      (Submodule.smul_mem_smul (e.symm ▸ Ideal.subset_span (Set.mem_insert ..)) Submodule.mem_top)
      (Submodule.smul_mem_smul (e.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) Submodule.mem_top)
  have := hk.subsingleton_of_smul_top_eq_top fg ht
  exact (injective_iff_map_eq_zero f).mpr fun x hx =>
    congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : LinearMap.ker f) 0)

end
end FrameLift
end Masullo.Foundations.PrismaticSite.AOmega
