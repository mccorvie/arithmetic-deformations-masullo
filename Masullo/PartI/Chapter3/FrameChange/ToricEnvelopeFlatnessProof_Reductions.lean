module

public import Masullo.Foundations.PrismaticSite.Basic
import Masullo.PartI.Chapter3.FrameChange.ToricEnvelopeFlatnessProof_Reductions_Imports

/-!
# Complete flatness from flatness at finite precision

The filtration and dimension-shifting arguments here adapt the private proof of
`FlatDescent.Pushout` to flat reductions without a faithfulness hypothesis.
We also need separation after reduction by a second, possibly singular, element
h. For that ideal the tensor product on the left need only be precomplete.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory CategoryTheory.Limits TensorProduct TauCeti
open Masullo.Foundations.PrismaticSite

universe u

section Filtration

variable {R : Type u} [CommRing R] {K : Ideal R}
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z]

private theorem map_mem_depth (f : X →ₗ[R] Y) {L : Ideal R} {x : X}
    (hx : x ∈ L • (⊤ : Submodule R X)) : f x ∈ L • (⊤ : Submodule R Y) :=
  Submodule.smul_top_le_comap_smul_top L f hx

/-- Test injectivity after base change to the ring acting on both modules. -/
private theorem lTensor_injective_iff_baseChange {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (M : Type u) [AddCommGroup M] [Module A M]
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module B X] [IsScalarTower A B X]
    [Module A Y] [Module B Y] [IsScalarTower A B Y] (f : X →ₗ[B] Y) :
    Function.Injective ((f.restrictScalars A).lTensor M) ↔
      Function.Injective (f.lTensor (B ⊗[A] M)) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, LinearMap.lTensor_inj_iff_rTensor_inj]
  let eX := (AlgebraTensorModule.cancelBaseChange A B B X M).symm
  let eY := (AlgebraTensorModule.cancelBaseChange A B B Y M).symm
  rw [← Equiv.comp_injective _ eY.toEquiv, ← Equiv.injective_comp eX.toEquiv]
  apply iff_of_eq
  apply congrArg Function.Injective
  funext z
  induction z using TensorProduct.inductionOn with
  | tmul x m => rfl
  | add x y hx hy =>
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, map_add] at hx hy ⊢
    rw [hx, hy]

private theorem tensor_subtype_injective (D : Type u) [AddCommGroup D] [Module R D]
    (hf : Module.Flat (R ⧸ K) ((R ⧸ K) ⊗[R] D))
    (ht : Module.IsTorsionBySet R Y K) (L : Submodule R Y) :
    Function.Injective (L.subtype.lTensor D) := by
  let := ht.module
  have : IsScalarTower R (R ⧸ K) Y := ht.isScalarTower
  let S : Submodule (R ⧸ K) Y :=
    { L.toAddSubmonoid with
      smul_mem' := by
        intro a x hx
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]
        exact L.smul_mem _ hx }
  exact (lTensor_injective_iff_baseChange (A := R) D S.subtype).mpr
    (Module.Flat.lTensor_preserves_injective_linearMap _ S.injective_subtype)

private theorem tensor_annihilated (D : Type u) [AddCommGroup D] [Module R D]
    (ht : K • (⊤ : Submodule R X) = ⊥) :
    K • (⊤ : Submodule R (D ⊗[R] X)) = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr z hz => ?_)
  rw [Submodule.mem_bot]
  have h : ∀ x : X, r • x = 0 := fun x => (Submodule.smul_le.mp ht.le r hr x Submodule.mem_top)
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul d x => rw [← TensorProduct.tmul_smul, h, tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- A bound on the preimage of one filtration step passes to the tensor product,
provided the reduction at that step is flat. -/
private theorem tensor_depth (D : Type u) [AddCommGroup D] [Module R D]
    (hf : Module.Flat (R ⧸ K) ((R ⧸ K) ⊗[R] D))
    (f : X →ₗ[R] Y) (L : Ideal R)
    (h : ∀ x, f x ∈ K • (⊤ : Submodule R Y) → x ∈ L • (⊤ : Submodule R X))
    (z : D ⊗[R] X) (hz : f.lTensor D z ∈ K • (⊤ : Submodule R (D ⊗[R] Y))) :
    z ∈ L • (⊤ : Submodule R (D ⊗[R] X)) := by
  let Q := K • (⊤ : Submodule R Y)
  let g := Q.mkQ.comp f
  have hg : g.rangeRestrict.lTensor D z = 0 := by
    apply tensor_subtype_injective D hf (Module.isTorsionBySet_quotient_ideal_smul Y K) g.range
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.subtype_comp_rangeRestrict]
    rw [show g = Q.mkQ.comp f from rfl, LinearMap.lTensor_comp, LinearMap.comp_apply]
    have hQ : K • (⊤ : Submodule R (Y ⧸ Q)) = ⊥ := by
      rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
      exact (Module.isTorsionBySet_iff_subset_annihilator R _).mp
        (Module.isTorsionBySet_quotient_ideal_smul Y K)
    exact (tensor_annihilated D hQ).le (map_mem_depth (Q.mkQ.lTensor D) hz)
  obtain ⟨w, rfl⟩ := (lTensor_exact D g.rangeRestrict.exact_subtype_ker_map
    g.surjective_rangeRestrict z).mp hg
  clear hz hg
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul d x =>
    have hx : g x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
    exact map_mem_depth (TensorProduct.mk R D X d)
      (h x (Submodule.Quotient.mk_eq_zero _ |>.mp hx))

private theorem tensor_injective_of_depth {D : Type u} [AddCommGroup D] [Module R D]
    [IsHausdorff K (D ⊗[R] X)]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (R ⧸ K ^ n) ((R ⧸ K ^ n) ⊗[R] D))
    (f : X →ₗ[R] Y)
    (c : ℕ) (h : ∀ n x, f x ∈ K ^ (n + c + (n + 1)) • (⊤ : Submodule R Y) →
      x ∈ K ^ n • (⊤ : Submodule R X)) :
    Function.Injective (f.lTensor D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply IsHausdorff.haus' (I := K)
  intro n
  exact SModEq.zero.mpr (tensor_depth D (hf _ (by omega)) f _ (h n) x
    (by rw [hx]; exact zero_mem _))

/-- A strict injection with complete source has separated cokernel. We use a
linear bound on the change of filtration, valid also for the discrete source. -/
private theorem separated_cokernel (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    [IsPrecomplete K X] [IsHausdorff K Y] (c : ℕ)
    (h : ∀ n x, f x ∈ K ^ (n + c + (n + 1)) • (⊤ : Submodule R Y) →
      x ∈ K ^ n • (⊤ : Submodule R X)) :
    IsHausdorff K Z := by
  constructor
  intro z hz
  obtain ⟨y, rfl⟩ := hg z
  have approx (n : ℕ) : ∃ x, y - f x ∈ K ^ n • (⊤ : Submodule R Y) := by
    have hy := SModEq.zero.mp (hz n)
    rw [← LinearMap.range_eq_top.mpr hg, ← Submodule.map_top, ← Submodule.map_smul''] at hy
    obtain ⟨t, ht, he⟩ := hy
    obtain ⟨x, hx⟩ := (hex (y - t)).mp (by rw [map_sub, he, sub_self])
    exact ⟨x, by rw [hx, sub_sub_cancel]; exact ht⟩
  choose x hx using fun n => approx (n + c + (n + 1))
  have hseq {a b : ℕ} (hab : a ≤ b) :
      x a ≡ x b [SMOD K ^ a • (⊤ : Submodule R X)] := by
    rw [SModEq.sub_mem]
    apply h
    rw [map_sub, ← sub_sub_sub_cancel_left (f (x b)) (f (x a)) y]
    exact sub_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega :
      a + c + (a + 1) ≤ b + c + (b + 1))) (hx b)) (hx a)
  obtain ⟨v, hv⟩ := IsPrecomplete.prec' (I := K) x hseq
  apply (hex y).mpr
  refine ⟨v, Eq.symm (sub_eq_zero.mp (IsHausdorff.haus' (I := K) (y - f v) ?_))⟩
  intro n
  rw [SModEq.zero, ← sub_add_sub_cancel y (f (x n)) (f v), ← map_sub]
  exact add_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega :
    n ≤ n + c + (n + 1))) (hx n)) (map_mem_depth f (SModEq.sub_mem.mp (hv n)))

end Filtration

section Depth

variable {R : Type u} [CommRing R] {p : ℕ} {I : Ideal R}
local notation "K" => (Ideal.span {(p : R)} ⊔ I)

private theorem ideal_depth
    (hb : ∃ c : ℕ, ∀ x : R ⧸ I, (∃ m : ℕ, (p : R ⧸ I) ^ m * x = 0) →
      (p : R ⧸ I) ^ c * x = 0) :
    ∃ c : ℕ, ∀ n (x : I), I.subtype x ∈
      K ^ (n + c + (n + 1)) • (⊤ : Ideal R) →
      x ∈ K ^ n • (⊤ : Submodule R I) := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨c, fun n x hx => ?_⟩
  rw [smul_eq_mul, Ideal.mul_top, Submodule.subtype_apply] at hx
  rw [Submodule.mem_smul_top_iff, smul_eq_mul]
  obtain ⟨a, ha, b, hb', he⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hx)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨t, rfl⟩ := ha
  have ha : (p : R) ^ c * t ∈ I := by
    have ht : (p : R) ^ (n + c) * t ∈ I := by
      rw [eq_sub_of_add_eq he]
      exact sub_mem x.property (Ideal.pow_le_self (Nat.succ_ne_zero _) hb')
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast] at ht ⊢
    exact hc _ ⟨_, ht⟩
  rw [← he, pow_add, mul_assoc]
  refine add_mem (Ideal.mul_mem_mul (Ideal.pow_mem_pow
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) n) ha) ?_
  rw [pow_succ] at hb'
  exact Ideal.mul_mono (Ideal.pow_right_mono le_sup_right n) le_rfl hb'

end Depth

section BaseChange

variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
    {I K : Ideal R}

/-- Separation of the tensor quotient only uses finiteness of the ideal. -/
private theorem tensor_separated [Module.Finite R I] [IsAdicComplete K D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (R ⧸ K ^ n) ((R ⧸ K ^ n) ⊗[R] D))
    (hb : ∃ c : ℕ, ∀ n (x : I), I.subtype x ∈
      K ^ (n + c + (n + 1)) • (⊤ : Ideal R) →
      x ∈ K ^ n • (⊤ : Submodule R I)) :
    IsHausdorff K (D ⊗[R] (R ⧸ I)) := by
  have : IsAdicComplete (K.map (algebraMap R D)) D :=
    (IsAdicComplete.map_algebraMap_iff K D).mpr inferInstance
  have : IsPrecomplete K (D ⊗[R] I) :=
    (IsPrecomplete.map_algebraMap_iff (S := D)).mp (IsPrecomplete.of_finite _ _)
  have : IsHausdorff K (D ⊗[R] R) :=
    IsHausdorff.of_injective K (TensorProduct.rid R D).toLinearMap (TensorProduct.rid R D).injective
  obtain ⟨c, hc⟩ := hb
  have h (n : ℕ) := tensor_depth D (hf (n + c + (n + 1)) (by omega)) I.subtype (K ^ n) (hc n)
  exact separated_cokernel _ _ (lTensor_exact D (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective)
    (LinearMap.lTensor_surjective D I.mkQ_surjective) c h

private theorem no_ideal_torsion [Module.Invertible R I]
    (h : Function.Injective (I.subtype.lTensor D))
    (d : D) (hd : ∀ a ∈ I, algebraMap R D a * d = 0) : d = 0 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (M := D) (α := D ⊗[R] I)
  intro z
  rw [zero_smul]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  | tmul x y =>
    apply h
    apply (TensorProduct.rid R D).injective
    rw [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      Submodule.subtype_apply, smul_eq_mul, Algebra.smul_def, ← mul_assoc, hd _ y.property,
      zero_mul, map_zero, map_zero]

end BaseChange

section Principal

variable {R : Type u} [CommRing R] {K : Ideal R}
    {X D : Type u} [AddCommGroup X] [Module R X] [AddCommGroup D] [Module R D]

/-- In the residue module the joint filtration is the principal filtration.
The extra step in the bound avoids a separate case at zero. -/
private theorem residue_depth (I : Ideal R) (t : R) (n : ℕ) (x : R ⧸ I)
    (hx : x ∈ (Ideal.span {t} ⊔ I) ^ (n + 1) • (⊤ : Submodule R (R ⧸ I))) :
    ∃ y : R ⧸ I, t ^ n • y = x := by
  have h := Submodule.smul_mono_left Ideal.sup_pow_add_le_pow_sup_pow hx
  have hI : I • (⊤ : Submodule R (R ⧸ I)) = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr z _ => ?_)
    rw [Submodule.mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  rw [Submodule.sup_smul, pow_one, hI, sup_bot_eq, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨y, _, hy⟩ := h
  exact ⟨y, hy⟩

/-- For multiplication by a power of the principal parameter, the kernel
embeds at finite precision because the power torsion is bounded. Hence its
tensor image is closed, and tensoring preserves both inclusions. -/
private theorem tensor_power [IsHausdorff K (D ⊗[R] X)] (hfg : K.FG)
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (R ⧸ K ^ n) ((R ⧸ K ^ n) ⊗[R] D))
    {t : R} (ht : t ∈ K)
    (hd : ∀ (n : ℕ) (x : X), x ∈ K ^ (n + 1) • (⊤ : Submodule R X) →
      ∃ y : X, t ^ n • y = x)
    (c : ℕ) (hb : ∀ x : X, (∃ k : ℕ, t ^ k • x = 0) → t ^ c • x = 0)
    (m : ℕ) (f : X →ₗ[R] X) (he : ∀ x, f x = t ^ m • x) :
    Function.Injective (f.ker.subtype.lTensor D) ∧
      Function.Injective (f.range.subtype.lTensor D) := by
  have hker (x : f.ker) (hx : f.ker.subtype x ∈ K ^ (c + 1) • (⊤ : Submodule R X)) : x = 0 := by
    obtain ⟨y, hy⟩ := hd c x hx
    apply Subtype.ext
    exact hy.symm.trans (hb y ⟨m + c, by
      rw [pow_add, mul_smul, hy, ← he]; exact x.property⟩)
  have hk : K ^ (c + 1) • (⊤ : Submodule R f.ker) = ⊥ :=
    eq_bot_iff.mpr fun x hx => hker x (map_mem_depth f.ker.subtype hx)
  have hkt := tensor_annihilated D hk
  have : IsAdicComplete K (D ⊗[R] f.ker) := by
    refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hfg).mpr
      ⟨TauCeti.IsDerivedComplete.of_pow_smul_eq_bot hkt, ⟨fun x hx => ?_⟩⟩
    exact hkt.le (SModEq.zero.mp (hx (c + 1)))
  have hc (n : ℕ) (x : f.ker)
      (hx : f.ker.subtype x ∈ K ^ (n + c + (n + 1)) • (⊤ : Submodule R X)) :
      x ∈ K ^ n • (⊤ : Submodule R f.ker) := by
    rw [hker x (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hx)]
    exact zero_mem _
  refine ⟨tensor_injective_of_depth hf _ c hc, ?_⟩
  have hex : Function.Exact f.ker.subtype f.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  have : IsHausdorff K (D ⊗[R] f.range) :=
    separated_cokernel _ _ (lTensor_exact D hex f.surjective_rangeRestrict)
      (LinearMap.lTensor_surjective D f.surjective_rangeRestrict) c
      (fun n => tensor_depth D (hf (n + c + (n + 1)) (by omega)) _ _ (hc n))
  apply tensor_injective_of_depth hf _ m
  intro n x hx
  obtain ⟨y, hy⟩ := hd (n + m) x
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hx)
  rw [Submodule.mem_smul_top_iff, ← hy, pow_add, mul_smul, ← he]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ht n) (LinearMap.mem_range_self f y)

/-- Since the inclusion of the image of every power stays injective,
all power torsion in the tensor product comes from power torsion in X. -/
private theorem tensor_bound {t : R} (c : ℕ)
    (hb : ∀ x : X, (∃ k : ℕ, t ^ k • x = 0) → t ^ c • x = 0)
    (hi : ∀ m : ℕ, Function.Injective
      ((t ^ m • LinearMap.id : X →ₗ[R] X).range.subtype.lTensor D))
    (z : D ⊗[R] X) (hz : ∃ m : ℕ, t ^ m • z = 0) : t ^ c • z = 0 := by
  obtain ⟨m, hm⟩ := hz
  let f : X →ₗ[R] X := t ^ m • LinearMap.id
  have he : f.rangeRestrict.lTensor D z = 0 := by
    apply hi m
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.subtype_comp_rangeRestrict]
    simpa only [f, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
      LinearMap.id_apply] using hm
  obtain ⟨w, rfl⟩ := (lTensor_exact D f.rangeRestrict.exact_subtype_ker_map
    f.surjective_rangeRestrict z).mp he
  clear hm he
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]
  | tmul d x =>
    have h : t ^ c • (x : X) = 0 := hb x ⟨m, congrArg Subtype.val (LinearMap.mem_ker.mp x.property)⟩
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← TensorProduct.tmul_smul, h, tmul_zero]

end Principal

section TorCriterion

open MonoidalCategory

variable {A : Type u} [CommRing A]

/-- Tensoring by a projective module preserves projectives and homology. The associator
therefore identifies `Torᵢ(M, N ⊗ P)` with `Torᵢ(M, N) ⊗ P`. -/
private theorem tor_vanish_tensor_projective (M N P : ModuleCat.{u} A) [Projective P]
    (i : ℕ) (h : IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj N)) :
    IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj (ModuleCat.of A (N ⊗[A] P))) := by
  have : Module.Projective A P := inferInstance
  have : Module.Flat A P := inferInstance
  have : PreservesFiniteColimits (tensorRight P) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight P)
  have : (tensorRight P).PreservesHomology := Functor.preservesHomologyOfExact _
  have : (tensorRight P).PreservesProjectiveObjects := by
    constructor
    intro X hX
    have : Module.Projective A X := inferInstance
    exact (IsProjective.iff_projective (R := A) (X ⊗[A] P)).mp inferInstance
  let e : tensorLeft M ⋙ tensorRight P ≅ tensorRight P ⋙ tensorLeft M :=
    NatIso.ofComponents (fun X => α_ M X P) (fun f => associator_naturality_middle M f P)
  let t := ((tensorRight P).compLeftDerivedIso (tensorLeft M) i).symm ≪≫
    Functor.leftDerivedIsoOfNatIso e.symm i ≪≫
    (tensorLeft M).leftDerivedCompIso (tensorRight P) i
  exact ((tensorRight P).map_isZero h).of_iso (t.app N)

private theorem tor_one_of_lTensor_injective (M : ModuleCat.{u} A)
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h : IsZero (((Tor (ModuleCat.{u} A) 1).obj M).obj S.X₂))
    (hf : Function.Injective (S.f.hom.lTensor M)) :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj M).obj S.X₃) := by
  have : Mono ((tensorLeft M).map S.f) := (ModuleCat.mono_iff_injective _).mpr hf
  have : Mono (((tensorLeft M).leftDerived 0).map S.f) := by
    rw [← NatIso.naturality_2 (tensorLeft M).leftDerivedZeroIsoSelf S.f]
    infer_instance
  exact ((tensorLeft M).leftDerived_exact_δ₁ hS 0).isZero_X₂ (h.eq_of_src _ _)
    (zero_of_comp_mono _ ((tensorLeft M).leftDerivedδ_comp_map_f hS 0))

/-- Dimension shifting, with injectivity of the tensor map in degree one. -/
private theorem tor_shift (M : ModuleCat.{u} A)
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z]
    {f : X →ₗ[A] Y} {g : Y →ₗ[A] Z} (hex : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hi : Function.Injective (f.lTensor M))
    (n : ℕ) (hy : IsZero (((Tor (ModuleCat A) (n + 1)).obj M).obj (ModuleCat.of A Y)))
    (hx : 0 < n → IsZero (((Tor (ModuleCat A) n).obj M).obj (ModuleCat.of A X))) :
    IsZero (((Tor (ModuleCat A) (n + 1)).obj M).obj (ModuleCat.of A Z)) := by
  let S := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
  have hs := ModuleCat.shortComplex_shortExact S hex hf hg
  cases n with
  | zero => exact tor_one_of_lTensor_injective M hs hy hi
  | succ n =>
    exact ((tensorLeft M).leftDerived_exact_δ₁ hs (n + 1)).isZero_X₂
      (hy.eq_of_src _ _) ((hx (Nat.succ_pos _)).eq_of_tgt _ _)

/-- The truncated form of the base change argument in `FlatDescent.Tor`.
Vanishing through degree i suffices for modules over the quotient. -/
private theorem tor_quotient_le (M : ModuleCat.{u} A) {K : Ideal A}
    (hflat : Module.Flat (A ⧸ K) ((A ⧸ K) ⊗[A] M)) (i : ℕ) (hi : 0 < i)
    (h : ∀ n : ℕ, 0 < n → n ≤ i →
      IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj (ModuleCat.of A (A ⧸ K)))) :
    ∀ (N : Type u) [AddCommGroup N] [Module A N], K • (⊤ : Submodule A N) = ⊥ →
      IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj (ModuleCat.of A N)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    intro N _ _ hN
    rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top] at hN
    have ht := (Module.isTorsionBySet_iff_subset_annihilator A N (s := K)).mpr hN
    let := ht.module
    have : IsScalarTower A (A ⧸ K) N := ht.isScalarTower
    let X := ModuleCat.of A N
    let P : ModuleCat.{u} A := Projective.over X
    let B := A ⧸ K
    let q : B ⊗[A] P →ₗ[B] N := (Projective.π X).hom.liftBaseChange B
    have hq : Function.Surjective q := by
      intro y
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (Projective.π X)).mp inferInstance y
      exact ⟨1 ⊗ₜ[A] x, LinearMap.liftBaseChange_one_tmul B (Projective.π X).hom x⟩
    have ht' : K • (⊤ : Submodule A (B ⊗[A] P)) = ⊥ := by
      refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr x _ => ?_)
      rw [Submodule.mem_bot, ← IsScalarTower.algebraMap_smul B,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]
    have hT := (Module.isTorsionBySet_iff_subset_annihilator A (B ⊗[A] P) (s := K)).mpr
      (by rwa [← Submodule.le_annihilator_iff, Submodule.annihilator_top] at ht')
    let f := q.restrictScalars A
    refine tor_shift M f.exact_subtype_ker_map f.ker.injective_subtype hq
      (tensor_subtype_injective M hflat hT f.ker) j
      (tor_vanish_tensor_projective M (ModuleCat.of A B) P (j + 1) (h _ hi le_rfl)) ?_
    intro hj
    apply ih j (Nat.lt_succ_self _) hj (fun n hn hnj => h n hn (Nat.le_succ_of_le hnj))
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr x _ => ?_)
    exact Subtype.ext (Submodule.smul_le.mp ht'.le r hr x Submodule.mem_top)

private theorem tor_cartier (M : ModuleCat.{u} A) (I : Ideal A) [Module.Projective A I]
    (h : Function.Injective (I.subtype.lTensor M)) (n : ℕ) :
    IsZero (((Tor (ModuleCat A) (n + 1)).obj M).obj (ModuleCat.of A (A ⧸ I))) := by
  have : Projective (ModuleCat.of A I) := (IsProjective.iff_projective (R := A) I).mp inferInstance
  refine tor_shift M (LinearMap.exact_subtype_mkQ I) I.injective_subtype I.mkQ_surjective h n
    ((tensorLeft M).isZero_leftDerived_obj_projective_succ n (ModuleCat.of A A)) ?_
  intro hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (tensorLeft M).isZero_leftDerived_obj_projective_succ k (ModuleCat.of A I)

private theorem principal_exact (I : Ideal A) (t : A)
    (f : (A ⧸ I) →ₗ[A] (A ⧸ I)) (he : ∀ x, f x = t • x) :
    Function.Exact f.range.subtype
      (Submodule.factor (show I ≤ Ideal.span {t} ⊔ I from le_sup_right)) := by
  let K := Ideal.span {t} ⊔ I
  let g := Submodule.factor (show I ≤ K from le_sup_right)
  intro x
  constructor
  · obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    intro h
    have hy : y ∈ K := (Submodule.Quotient.mk_eq_zero K).mp h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨⟨_, LinearMap.mem_range_self f (I.mkQ z)⟩, ?_⟩
    change f (I.mkQ z) = I.mkQ (t * z + b)
    rw [he, map_add, Submodule.mkQ_apply I b,
      (Submodule.Quotient.mk_eq_zero I).mpr hb, add_zero]
    exact (map_smul I.mkQ t z).symm
  · rintro ⟨⟨_, y, rfl⟩, rfl⟩
    change g (f y) = 0
    rw [he, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (show t ∈ K from
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)), zero_mul]

/-- Dimension shift twice along multiplication by t on A/I. Its kernel is
annihilated by K, so only lower degrees of the same assertion are needed. -/
private theorem tor_principal (M : ModuleCat.{u} A) (I : Ideal A) [Module.Projective A I]
    (t : A) (h : Function.Injective (I.subtype.lTensor M))
    (f : (A ⧸ I) →ₗ[A] (A ⧸ I)) (he : ∀ x, f x = t • x)
    (hinj : Function.Injective (f.ker.subtype.lTensor M) ∧
      Function.Injective (f.range.subtype.lTensor M))
    (hflat : Module.Flat (A ⧸ (Ideal.span {t} ⊔ I)) ((A ⧸ (Ideal.span {t} ⊔ I)) ⊗[A] M)) :
    IsCompletelyFlatModule A (Ideal.span {t} ⊔ I) M := by
  let K := Ideal.span {t} ⊔ I
  have hk : K • (⊤ : Submodule A f.ker) = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun a ha x _ => ?_)
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hb
    apply Subtype.ext
    change (t * u + d) • (x : A ⧸ I) = 0
    rw [add_smul, mul_comm t, mul_smul, ← he, LinearMap.mem_ker.mp x.property,
      smul_zero, zero_add, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hd, zero_mul]
  have hex : Function.Exact f.ker.subtype f.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  refine ⟨?_, hflat⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    refine tor_shift M (principal_exact I t f he) f.range.injective_subtype
      (Submodule.factor_surjective _) hinj.2 j (tor_cartier M I h j) ?_
    intro hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    refine tor_shift M hex f.ker.injective_subtype f.surjective_rangeRestrict
      hinj.1 k (tor_cartier M I h k) ?_
    intro hk'
    exact tor_quotient_le M hflat k hk' (fun n hn hnk => ih n (by omega) hn) f.ker hk

/-- Complete flatness for a principal ideal when its generator acts
injectively both on the base and on the algebra. -/
public theorem completelyFlat_principal {D : Type u} [CommRing D] [Algebra A D] (t : A)
    (ha : IsLeftRegular t) (hd : IsLeftRegular (algebraMap A D t))
    (hf : Module.Flat (A ⧸ Ideal.span {t}) ((A ⧸ Ideal.span {t}) ⊗[A] D)) :
    IsCompletelyFlatModule A (Ideal.span {t}) (ModuleCat.of A D) := by
  let I := Ideal.span {t}
  let f : A →ₗ[A] A := t • LinearMap.id
  let M := ModuleCat.of A D
  have hex : Function.Exact f I.mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have hinj : Function.Injective (f.lTensor D) := by
    dsimp only [f]
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]
    intro x y h
    apply (TensorProduct.rid A D).injective
    change t • x = t • y at h
    have e := congrArg (TensorProduct.rid A D) h
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def] at e
    exact hd e
  refine ⟨fun n hn => ?_, hf⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine tor_shift M hex ha I.mkQ_surjective hinj k
    ((tensorLeft M).isZero_leftDerived_obj_projective_succ k (ModuleCat.of A A)) ?_
  intro hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (tensorLeft M).isZero_leftDerived_obj_projective_succ j (ModuleCat.of A A)

end TorCriterion

section CompleteAlgebra

variable {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]
    {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p D]
    (P : Prism p A)

local notation "K" => (Ideal.span {(p : A)} ⊔ P.ideal)

private theorem joint_fg : (K).FG :=
  (Submodule.fg_span_singleton _).sup (Module.Finite.iff_fg.mp inferInstance)

/-- Paper: BS Lemma 3.7(2)–(3), pp. 30–31. Flatness at every finite precision
gives a bounded prism and complete flatness, with no faithfulness condition. -/
public theorem prism_of_flat_reductions (hb : P.IsBounded)
    (hδ : DeltaRing.IsDeltaMap p (algebraMap A D))
    [IsAdicComplete K D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] D)) :
    (∃ Q : Prism p D, Q.IsBounded ∧ Q.ideal = P.ideal.map (algebraMap A D)) ∧
      IsCompletelyFlatModule A K (ModuleCat.of A D) := by
  have hflat := hf
  have depth := ideal_depth (P.isBounded_iff.mp hb)
  have hsep := tensor_separated hflat depth
  have : IsAdicComplete ((K).map (algebraMap A D)) D :=
    (IsAdicComplete.map_algebraMap_iff K D).mpr inferInstance
  have : IsAdicComplete K (D ⊗[A] P.ideal) :=
    (IsAdicComplete.map_algebraMap_iff (S := D) K _).mp
      (IsAdicComplete.of_finite_projective _ _)
  obtain ⟨l, hl⟩ := depth
  have hinj := tensor_injective_of_depth hflat _ l hl
  have hd : IsAdicComplete (Ideal.span {(p : D)} ⊔ P.ideal.map (algebraMap A D)) D := by
    have h := (IsAdicComplete.map_algebraMap_iff (S := D) K D).mpr inferInstance
    rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at h
  let X := A ⧸ P.ideal
  obtain ⟨c, hc⟩ := P.isBounded_iff.mp hb
  have hb' (x : X) (h : ∃ m : ℕ, (p : A) ^ m • x = 0) : (p : A) ^ c • x = 0 := by
    simp only [Algebra.smul_def, map_pow, map_natCast] at h ⊢
    exact hc x h
  have hi (m : ℕ) := tensor_power (joint_fg P) hflat
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (p : A))) (residue_depth P.ideal _)
    c hb' m ((p : A) ^ m • LinearMap.id : X →ₗ[A] X) (fun _ => rfl)
  constructor
  · obtain ⟨Q, hQ⟩ := (P.exists_ideal_eq_map_iff hδ
      TauCeti.IsDerivedComplete.of_isAdicComplete).mpr (no_ideal_torsion hinj)
    refine ⟨Q, Q.isBounded_iff.mpr ?_, hQ⟩
    rw [hQ]
    let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D P.ideal).toLinearEquiv
    refine ⟨c, fun x hx => ?_⟩
    have eq (k : ℕ) : (p : A) ^ k • e x = e ((p : D ⧸ P.ideal.map (algebraMap A D)) ^ k * x) := by
      rw [← IsScalarTower.algebraMap_smul D, map_pow, map_natCast, ← map_smul,
        Algebra.smul_def, map_pow, map_natCast]
    obtain ⟨m, hm⟩ := hx
    apply e.injective
    rw [← eq, map_zero]
    exact tensor_bound c hb' (fun n => (hi n).2) (e x) ⟨m, by rw [eq, hm, map_zero]⟩
  · have h1 := hf 1 le_rfl
    rw [pow_one] at h1
    exact tor_principal (ModuleCat.of A D) P.ideal (p : A) hinj _
      (fun x => by rw [LinearMap.smul_apply, LinearMap.id_apply, pow_one]) (hi 1) h1

end CompleteAlgebra

section Classical

variable {A D : Type u} [CommRing A] [CommRing D] [Algebra A D] {p : ℕ}
    {I : Ideal A} [Module.Finite A I]

local notation "K" => (Ideal.span {(p : A)} ⊔ I)

/-- Regularity of p modulo I transfers through flat reductions, even when
the generator of I is a zero divisor. -/
public theorem regular_of_flat_reductions [IsAdicComplete K D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] D))
    (hp : IsLeftRegular (p : A ⧸ I)) :
    IsLeftRegular (p : D ⧸ I.map (algebraMap A D)) := by
  have hsep : IsHausdorff K (D ⊗[A] (A ⧸ I)) := by
    apply tensor_separated hf
    apply ideal_depth (p := p)
    refine ⟨0, fun x ⟨m,hx⟩ => ?_⟩
    rw [pow_zero, one_mul]
    exact hp.pow m (hx.trans (mul_zero _).symm)
  let f : (A ⧸ I) →ₗ[A] (A ⧸ I) := (p : A) • LinearMap.id
  have hinj : Function.Injective (f.lTensor D) := by
    apply tensor_injective_of_depth hf f 1
    intro n x hx
    obtain ⟨y,hy⟩ := residue_depth I (p : A) (n+1) (f x)
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hx)
    rw [pow_succ', mul_smul] at hy
    have he : (p : A) ^ n • y = x := by
      apply hp
      change (p : A) • _ = (p : A) • x at hy
      simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hy
    rw [← he]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) n) Submodule.mem_top
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D I).toLinearEquiv
  intro x y h
  apply e.injective
  apply hinj
  dsimp only [f]
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul]
  exact congrArg e (by simpa only [nsmul_eq_mul] using h)

end Classical

end Masullo.ADII.Scholze.PComplete.ChEnvelope
