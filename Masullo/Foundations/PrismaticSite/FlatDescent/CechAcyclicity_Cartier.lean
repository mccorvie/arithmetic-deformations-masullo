module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.Foundations.PrismaticSite.FlatDescent.CechAcyclicity_Cartier_Imports

/-!
# The Cartier ideal under a map flat modulo powers

The equational criterion for flatness at each finite level transfers two estimates
from the base. The induced topology on the Cartier ideal agrees with its module
topology, and bounded power torsion in the residue ring persists. The first estimate
gives both injectivity of the base-changed inclusion and closedness of its image.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite

open scoped TensorProduct

universe u

section Relations

variable {R S : Type u} [CommRing R] [CommRing S]

private theorem trivial_relation (φ : R →+* S) (hf : φ.Flat)
    {ι : Type*} [Fintype ι] (r : ι → R) (x : ι → S)
    (hx : ∑ i, φ (r i) * x i = 0) :
    ∃ (k : ℕ) (a : ι → Fin k → R) (y : Fin k → S),
      (∀ i, x i = ∑ j, φ (a i j) * y j) ∧ ∀ j, ∑ i, r i * a i j = 0 := by
  let := φ.toAlgebra
  have : Module.Flat R S := hf
  exact Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := r) (x := x) hx

/-- A consequence of one linear relation modulo an ideal passes to a flat reduction.
The coefficients of a trivialization are lifted separately, without a coherent choice. -/
private theorem transfer_relation (φ : R →+* S) (K : Ideal R) (L : Ideal S)
    (hKL : K.map φ ≤ L)
    (hf : (Ideal.quotientMap L φ (Ideal.map_le_iff_le_comap.mp hKL)).Flat)
    {ι : Type*} [Fintype ι] (r : ι → R) (x : ι → S)
    (hx : ∑ i, φ (r i) * x i ∈ L)
    {M : Type*} [AddCommGroup M] [Module S M] (v : ι → M) (P : Submodule S M)
    (hP : L • (⊤ : Submodule S M) ≤ P)
    (hv : ∀ a : ι → R, ∑ i, r i * a i ∈ K → ∑ i, φ (a i) • v i ∈ P) :
    ∑ i, x i • v i ∈ P := by
  let q := Ideal.Quotient.mk K
  let t := Ideal.Quotient.mk L
  let ψ := Ideal.quotientMap L φ (Ideal.map_le_iff_le_comap.mp hKL)
  have hqt (a : R) (b : S) : ψ (q a) * t b = t (φ a * b) := (map_mul t _ _).symm
  have hrel : ∑ i, ψ (q (r i)) * t (x i) = 0 := by
    simp_rw [hqt, ← map_sum]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  obtain ⟨k, b, y, hxy, hb⟩ := trivial_relation ψ hf (fun i => q (r i)) (fun i => t (x i)) hrel
  choose a ha using fun i j => Ideal.Quotient.mk_surjective (b i j)
  choose z hz using fun j => Ideal.Quotient.mk_surjective (y j)
  have hi (i) : x i - ∑ j, φ (a i j) * z j ∈ L := by
    apply Ideal.Quotient.eq.mp
    change t (x i) = t _
    rw [hxy i, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hqt, show q _ = _ from ha i j,
      show t _ = _ from hz j]
  have hj (j) : ∑ i, φ (a i j) • v i ∈ P := by
    apply hv
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sum]
    simp_rw [map_mul, ha]
    exact hb j
  have hm : ∑ i, (∑ j, φ (a i j) * z j) • v i ∈ P := by
    simp_rw [Finset.sum_smul, mul_comm _ (z _), mul_smul]
    rw [Finset.sum_comm]
    exact P.sum_mem fun j _ => by rw [← Finset.smul_sum]; exact P.smul_mem _ (hj j)
  apply (P.sub_mem_iff_left hm).mp
  rw [← Finset.sum_sub_distrib]
  exact P.sum_mem fun i _ => by
    rw [← sub_smul]
    exact hP (Submodule.smul_mem_smul (hi i) Submodule.mem_top)

end Relations

section Cartier

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (I K : Ideal R) (L : Ideal S)

private def divisorMap : S ⊗[R] I →ₗ[S] S :=
  (I.map (algebraMap R S)).subtype.comp ((Algebra.idealMap S I).liftBaseChange S)

private theorem divisorMap_tmul (x : S) (i : I) :
    divisorMap I (x ⊗ₜ[R] i) = algebraMap R S i * x := by
  simp only [divisorMap, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul,
    Submodule.subtype_apply, SetLike.val_smul, Algebra.idealMap_apply_coe, smul_eq_mul, mul_comm]

private theorem divisorMap_range (x : S) :
    x ∈ I.map (algebraMap R S) ↔ ∃ z : S ⊗[R] I, divisorMap I z = x := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := Ideal.liftBaseChange_idealMap_surjective S I ⟨x, hx⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨z, rfl⟩
    exact Submodule.coe_mem _

/-- Transfer the estimate on the induced filtration to the tensor product. -/
private theorem divisor_estimate (hKL : K.map (algebraMap R S) = L)
    (n m : ℕ) (hm : n ≤ m)
    (hf : (Ideal.quotientMap (L ^ m) (algebraMap R S) (I := K ^ m)
      (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hKL]))).Flat)
    (h : ∀ r ∈ I, r ∈ K ^ m → r ∈ K ^ n * I)
    (z : S ⊗[R] I) (hz : divisorMap I z ∈ L ^ m) :
    z ∈ L ^ n • (⊤ : Submodule S (S ⊗[R] I)) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
  rw [← Finset.sum_attach] at hz ⊢
  simp only [map_sum, divisorMap_tmul] at hz
  let v (i : s) : S ⊗[R] I := 1 ⊗ₜ[R] i.val.2
  have hv (i : s) : i.val.1 ⊗ₜ[R] i.val.2 = i.val.1 • v i := by
    rw [show v i = _ from rfl, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp_rw [hv]
  refine transfer_relation (algebraMap R S) (K ^ m) (L ^ m)
    (by rw [Ideal.map_pow, hKL]) hf (fun i : s => i.val.2.val) (fun i => i.val.1) hz v _
    (Submodule.smul_mono (Ideal.pow_le_pow_right hm) le_rfl) ?_
  intro a ha
  let y : I := ∑ i, a i • i.val.2
  have hy : y ∈ K ^ n • (⊤ : Submodule R I) := by
    rw [Submodule.mem_smul_top_iff]
    apply h _ y.property
    simpa only [y, Submodule.coe_sum, SetLike.val_smul, smul_eq_mul, mul_comm] using ha
  let j := TensorProduct.mk R S I 1
  have he : ∑ i, algebraMap R S (a i) • v i = j y := by
    unfold y
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, algebraMap_smul]; rfl
  rw [he]
  refine (show K ^ n • (⊤ : Submodule R I) ≤
      Submodule.comap j ((L ^ n • (⊤ : Submodule S (S ⊗[R] I))).restrictScalars R) from ?_) hy
  refine Submodule.smul_le.mpr fun a ha b _ => ?_
  change j (a • b) ∈ L ^ n • (⊤ : Submodule S (S ⊗[R] I))
  rw [map_smul, ← algebraMap_smul S a]
  exact Submodule.smul_mem_smul (by
    rw [← hKL, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha) Submodule.mem_top

/-- Encode divisibility of `r ^ a * x` by the extended ideal as one relation,
using the index `none` for `x` and `some` for the coefficients in the ideal. -/
private theorem torsion_estimate (hKL : K.map (algebraMap R S) = L)
    (r : R) (n m : ℕ) (hm : n ≤ m)
    (hf : (Ideal.quotientMap (L ^ m) (algebraMap R S) (I := K ^ m)
      (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hKL]))).Flat)
    (a c : ℕ) (h : ∀ b : R, r ^ a * b ∈ I ⊔ K ^ m → r ^ c * b ∈ I ⊔ K ^ n)
    (x : S) (hx : (algebraMap R S r) ^ a * x ∈ I.map (algebraMap R S)) :
    (algebraMap R S r) ^ c * x ∈ I.map (algebraMap R S) ⊔ L ^ n := by
  obtain ⟨z, hz⟩ := (divisorMap_range I _).mp hx
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
  rw [← Finset.sum_attach] at hz
  simp only [map_sum, divisorMap_tmul] at hz
  let f : Option s → R := fun j => Option.elim j (r ^ a) fun i => i.val.2.val
  let y : Option s → S := fun j => Option.elim j x fun i => -i.val.1
  let v : Option s → S := fun j => Option.elim j ((algebraMap R S r) ^ c) fun _ => 0
  have hy : ∑ i, algebraMap R S (f i) * y i ∈ L ^ m := by
    rw [Fintype.sum_option]
    simp only [f, y, Option.elim, map_pow, mul_neg, Finset.sum_neg_distrib]
    change (∑ i : s, algebraMap R S (i.val.2 : R) * i.val.1) = _ at hz
    rw [← hz, add_neg_cancel]
    exact Submodule.zero_mem _
  have hv (b : Option s → R) (hb : ∑ i, f i * b i ∈ K ^ m) :
      ∑ i, algebraMap R S (b i) • v i ∈ I.map (algebraMap R S) ⊔ L ^ n := by
    rw [Fintype.sum_option] at hb ⊢
    have hi : ∑ i : s, f (some i) * b (some i) ∈ I :=
      I.sum_mem fun i _ => I.mul_mem_right _ i.val.2.property
    have hh := h (b none) (by
      exact (I ⊔ K ^ m).add_mem_iff_left (Ideal.mem_sup_left hi) |>.mp (Ideal.mem_sup_right hb))
    have h' := Ideal.mem_map_of_mem (algebraMap R S) hh
    rw [Ideal.map_sup, Ideal.map_pow, hKL, map_mul, map_pow, mul_comm] at h'
    simpa only [v, Option.elim, mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul] using h'
  have hh := transfer_relation (algebraMap R S) (K ^ m) (L ^ m)
    (by rw [Ideal.map_pow, hKL]) hf f y hy v _ (by
      rw [smul_eq_mul, Ideal.mul_top]
      exact (Ideal.pow_le_pow_right hm).trans le_sup_right) hv
  rw [Fintype.sum_option] at hh
  simpa only [y, v, Option.elim, mul_zero, Finset.sum_const_zero, add_zero,
    smul_eq_mul, mul_comm] using hh

end Cartier

section ClosedImage

variable {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M]
    (L : Ideal S) [IsAdicComplete L S] [IsAdicComplete L M] (d : M →ₗ[S] S)

/-- A uniform estimate on divisibility implies injectivity and closed image. -/
private theorem closed_of_estimate
    (h : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ∀ z, d z ∈ L ^ m →
      z ∈ L ^ n • (⊤ : Submodule S M)) :
    Function.Injective d ∧
      ∀ x : S, (∀ n : ℕ, ∃ z, d z - x ∈ L ^ n) → ∃ z, d z = x := by
  constructor
  · refine (injective_iff_map_eq_zero d).mpr fun z hz => IsHausdorff.haus' (I := L) z fun n => ?_
    rw [SModEq.zero]
    obtain ⟨m, _, hm⟩ := h n
    exact hm z (by rw [hz]; exact Submodule.zero_mem _)
  intro x hx
  choose y hy using hx
  choose m hnm hm using h
  let k (n : ℕ) := (Finset.range (n + 1)).sup m
  have hk (i j : ℕ) (hij : i ≤ j) : m i ≤ k j :=
    Finset.le_sup (f := m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
  have hk' (i j : ℕ) (hij : i ≤ j) : d (y (k j)) - x ∈ L ^ m i :=
    Ideal.pow_le_pow_right (hk i j hij) (hy _)
  obtain ⟨z, hz⟩ := IsPrecomplete.prec' (I := L) (fun n => y (k n)) (by
    intro i j hij
    rw [SModEq.sub_mem]
    apply hm
    rw [map_sub, ← sub_sub_sub_cancel_right _ _ x]
    exact (L ^ m i).sub_mem (hk' i i le_rfl) (hk' i j hij))
  refine ⟨z, (IsHausdorff.eq_iff_smodEq (I := L)).mpr fun n => ?_⟩
  apply SModEq.trans (y := d (y (k n)))
  · rw [SModEq.sub_mem, ← map_sub]
    exact Submodule.smul_top_le_comap_smul_top _ _ (SModEq.sub_mem.mp (hz n).symm)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right (hnm n) (hk' n n le_rfl)

end ClosedImage

section Bounded

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) (I : Ideal R) (c : ℕ)

/-- In a ring with bounded power torsion modulo `I`, the filtration induced on `I`
by `(r) + I` is cofinal with the module filtration. -/
public theorem boundedCartier_induced_estimate
    (hc : ∀ (x : R) (a : ℕ), r ^ a * x ∈ I → r ^ c * x ∈ I)
    (n : ℕ) (x : R) (hxi : x ∈ I)
    (hx : x ∈ (Ideal.span {r} ⊔ I) ^ ((n + c) + (n + 1))) :
    x ∈ (Ideal.span {r} ⊔ I) ^ n * I := by
  let K := Ideal.span {r} ⊔ I
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (Ideal.sup_pow_add_le_pow_sup_pow hx)
  have hbK : b ∈ K ^ n * I := by
    rw [pow_succ] at hb
    exact (mul_le_mul_left (pow_le_pow_left' (show I ≤ K from le_sup_right) n) I) hb
  have hai : a ∈ I := (I.add_mem_iff_left (Ideal.mul_le_right hbK)).mp hxi
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨z, rfl⟩ := ha
  refine (K ^ n * I).add_mem ?_ hbK
  rw [pow_add, mul_assoc]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_sup_left
    (Ideal.mem_span_singleton_self _)) n) (hc z _ hai)

private theorem residue_estimate
    (hc : ∀ (x : R) (a : ℕ), r ^ a * x ∈ I → r ^ c * x ∈ I)
    (n a : ℕ) (b : R) (hb : r ^ a * b ∈ I ⊔ (Ideal.span {r} ⊔ I) ^ ((a + n) + 1)) :
    r ^ c * b ∈ I ⊔ (Ideal.span {r} ⊔ I) ^ n := by
  obtain ⟨i, hi, x, hx, he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hx)
  rw [pow_one] at hz
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
  obtain ⟨w, rfl⟩ := hy
  have h : r ^ a * (b - r ^ n * w) ∈ I := by
    rw [mul_sub, ← mul_assoc, ← pow_add, ← he, add_sub_assoc, add_comm _ z, add_sub_cancel_right]
    exact I.add_mem hi hz
  have hh := hc _ a h
  rw [mul_sub] at hh
  exact ((I ⊔ (Ideal.span {r} ⊔ I) ^ n).sub_mem_iff_left (Ideal.mem_sup_right
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self r)) n))))).mp
    (Ideal.mem_sup_left hh)

/-- Auxiliary criterion for BS Lemma 3.7(3), p. 30. If the finite reductions are flat
and the target is classically complete, the extended Cartier ideal is invertible and
the same bound on power torsion works in the residue ring. -/
public theorem boundedCartier_of_flat_reductions [Module.Invertible R I]
    (hc : ∀ (x : R) (a : ℕ), r ^ a * x ∈ I → r ^ c * x ∈ I)
    (K : Ideal R) (hK : K = Ideal.span {r} ⊔ I)
    (L : Ideal S) (hL : K.map (algebraMap R S) = L) [IsAdicComplete L S]
    (hf : ∀ m : ℕ, 1 ≤ m →
      (Ideal.quotientMap (L ^ m) (algebraMap R S) (I := K ^ m)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hL]))).Flat) :
    Module.Invertible S (I.map (algebraMap R S)) ∧
    ∀ (x : S) (a : ℕ), (algebraMap R S r) ^ a * x ∈ I.map (algebraMap R S) →
      (algebraMap R S r) ^ c * x ∈ I.map (algebraMap R S) := by
  subst K
  have := IsAdicComplete.of_finite_projective L (S ⊗[R] I)
  obtain ⟨hinj, hclosed⟩ := closed_of_estimate L (divisorMap (S := S) I) fun n =>
    ⟨_, (Nat.le_add_right n c).trans (Nat.le_add_right (n + c) (n + 1)),
      divisor_estimate I _ L hL n ((n + c) + (n + 1)) (by omega)
        (hf _ (by omega)) (boundedCartier_induced_estimate r I c hc n)⟩
  constructor
  · have h : Function.Injective ((Algebra.idealMap S I).liftBaseChange S) :=
      fun _ _ he => hinj (congrArg Subtype.val he)
    exact Module.Invertible.congr (LinearEquiv.ofBijective _
      ⟨h, Ideal.liftBaseChange_idealMap_surjective S I⟩)
  intro x a hx
  apply (divisorMap_range I _).mpr
  apply hclosed
  intro n
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (torsion_estimate I _ L hL r n
    ((a + n) + 1) (by omega) (hf _ (Nat.succ_pos _)) a c (residue_estimate r I c hc n a) x hx)
  obtain ⟨w, rfl⟩ := (divisorMap_range I _).mp hy
  refine ⟨w, ?_⟩
  rw [← he, sub_add_cancel_left]
  exact (L ^ n).neg_mem hz

end Bounded

end Masullo.Foundations.PrismaticSite

end
