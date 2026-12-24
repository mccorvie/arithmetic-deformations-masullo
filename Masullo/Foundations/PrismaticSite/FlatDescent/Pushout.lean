module

public import Masullo.Foundations.PrismaticSite.Basic
public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.FlatDescent.Tor
public import Masullo.Foundations.PrismaticSite.FlatDescent.Composition
public import Masullo.Foundations.PrismaticSite.FlatDescent.BoundedCompletion
import Masullo.Foundations.PrismaticSite.FlatDescent.Pushout_Imports

/-!
# Completed pushouts along faithfully flat maps of bounded prisms

Bhatt–Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4,
Lemma 3.7(3)–(4) (pp. 30–31) and Corollary 3.12 (p. 33, proof, first paragraph).

For a faithfully flat morphism `a : A ⟶ B` and an arbitrary morphism `g : A ⟶ C`
in `BP.{u} p`, the derived `(p, I_C)`-completion of `B ⊗ᴸ_A C` is discrete, classically
`(p, I_C)`-complete, carries a bounded prism structure with ideal `I_C D`, is
`(p, I_C)`-completely faithfully flat over `C`, and is the pushout of `a` and `g` in `BP.{u} p`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits

universe u

/-!
## Proof by finite reductions

We construct the classical completion of `C ⊗[A] B`, with the factors ordered to
make the `C`-algebra structure canonical. Write `I` for the Cartier ideal of `C`
and `K = (p) + I`. The reductions at every `K^n` are faithfully flat by ordinary
base change. To recover the Tor condition from these reductions we use two
filtration estimates.

* If `p^c` kills the power torsion in `C/I`, then
  `I ∩ K^(2n+c+1) ⊆ K^n I`. Flatness at finite precision transfers this estimate
  to the tensor product. Thus the Cartier inclusion stays injective and its
  cokernel stays separated. The same estimate gives classical completeness
  of arbitrary bounded target prisms by derived Nakayama.
* On `C/I`, the kernel of multiplication by `p^m` embeds at finite precision.
  Both its inclusion and the inclusion of the image stay injective after
  tensoring. This transfers bounded torsion and allows dimension shifting
  through the kernel, which is killed by `K` when `m = 1`.

These arguments establish the properties needed in Corollary 3.12 directly,
without having to compare the classical and derived tensor completions.
-/

open TensorProduct TauCeti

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

section Cartier

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [DeltaRing p R]
    (P : Prism p R)

local notation "K" => (Ideal.span {(p : R)} ⊔ P.ideal)

private theorem joint_fg : (K).FG :=
  (Submodule.fg_span_singleton _).sup (Module.Finite.iff_fg.mp inferInstance)

/-- The bound on torsion modulo the Cartier ideal gives a uniform comparison
of the intrinsic and induced filtrations on the ideal. -/
private theorem ideal_depth (hb : P.IsBounded) :
    ∃ c : ℕ, ∀ n (x : P.ideal), P.ideal.subtype x ∈
      K ^ (n + c + (n + 1)) • (⊤ : Ideal R) →
      x ∈ K ^ n • (⊤ : Submodule R P.ideal) := by
  obtain ⟨c, hc⟩ := P.isBounded_iff.mp hb
  refine ⟨c, fun n x hx => ?_⟩
  rw [smul_eq_mul, Ideal.mul_top, Submodule.subtype_apply] at hx
  rw [Submodule.mem_smul_top_iff, smul_eq_mul]
  obtain ⟨a, ha, b, hb', he⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hx)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨t, rfl⟩ := ha
  have ha : (p : R) ^ c * t ∈ P.ideal := by
    have ht : (p : R) ^ (n + c) * t ∈ P.ideal := by
      rw [eq_sub_of_add_eq he]
      exact sub_mem x.property (Ideal.pow_le_self (Nat.succ_ne_zero _) hb')
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast] at ht ⊢
    exact hc _ ⟨_, ht⟩
  rw [← he, pow_add, mul_assoc]
  refine add_mem (Ideal.mul_mem_mul (Ideal.pow_mem_pow
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) n) ha) ?_
  rw [pow_succ] at hb'
  exact Ideal.mul_mono (Ideal.pow_right_mono le_sup_right n) le_rfl hb'

/-- Paper: BS Lemma 3.7(1), pp. 30–31. In the absence of a global generator,
test membership in the intersection using linear forms on the invertible ideal. -/
private theorem prism_complete (hb : P.IsBounded) : IsAdicComplete K R := by
  have hfg := joint_fg P
  let H := LinearMap.ker (AdicCompletion.of K R)
  have hH : H = ⨅ n : ℕ, K ^ n := by
    simp only [H, AdicCompletion.ker_of, smul_eq_mul, Ideal.mul_top]
  have : IsAdicComplete K (AdicCompletion K R) := AdicCompletion.isAdicComplete hfg
  have hd : TauCeti.IsDerivedComplete K H :=
    P.isDerivedComplete.ker TauCeti.IsDerivedComplete.of_isAdicComplete _
  obtain ⟨c, hc⟩ := ideal_depth P hb
  have hres := residue_complete P hb
  have hdiv : K • (⊤ : Submodule R H) = ⊤ := by
    apply top_unique
    intro x _
    have hx : ∀ n : ℕ, (x : R) ∈ K ^ n := Ideal.mem_iInf.mp (hH ▸ x.property)
    have hi : (x : R) ∈ P.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply IsHausdorff.haus' (I := Ideal.span {(p : R ⧸ P.ideal)})
      intro n
      have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk P.ideal) (hx n)
      simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.map_pow, Ideal.map_sup,
        Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_quotient_self, sup_bot_eq] using h
    let y : P.ideal := ⟨x, hi⟩
    have hy : y ∈ H • (⊤ : Submodule R P.ideal) := by
      apply (Module.forall_dual_apply_mem_iff _ _).mp
      intro φ
      rw [hH]
      apply Ideal.mem_iInf.mpr
      intro n
      exact (Module.forall_dual_apply_mem_iff _ y).mpr
        (hc n y (by rw [smul_eq_mul, Ideal.mul_top]; exact hx _)) φ
    rw [Submodule.mem_smul_top_iff, smul_eq_mul, mul_comm] at hy
    rw [Submodule.mem_smul_top_iff, smul_eq_mul]
    exact Ideal.mul_mono le_sup_right le_rfl hy
  have hzero := Submodule.subsingleton_iff_eq_bot.mp (hd.subsingleton_of_smul_top_eq_top hfg hdiv)
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hfg).mpr
    ⟨P.isDerivedComplete, ⟨fun x hx => (Submodule.eq_bot_iff H).mp hzero x ?_⟩⟩
  rw [hH]
  exact Ideal.mem_iInf.mpr fun n => by
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx n

end Cartier

section BaseChange

variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
    {I K : Ideal R}

/-- Tensoring the ideal sequence preserves the inclusion and gives a separated
residue module. Finite projectivity gives completeness on the left. -/
private theorem tensor_ideal [Module.Invertible R I] [IsAdicComplete K D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (R ⧸ K ^ n) ((R ⧸ K ^ n) ⊗[R] D))
    (hb : ∃ c : ℕ, ∀ n (x : I), I.subtype x ∈
      K ^ (n + c + (n + 1)) • (⊤ : Ideal R) →
      x ∈ K ^ n • (⊤ : Submodule R I)) :
    Function.Injective (I.subtype.lTensor D) ∧ IsHausdorff K (D ⊗[R] (R ⧸ I)) := by
  have : IsAdicComplete (K.map (algebraMap R D)) D :=
    (IsAdicComplete.map_algebraMap_iff K D).mpr inferInstance
  have : IsAdicComplete K (D ⊗[R] I) :=
    (IsAdicComplete.map_algebraMap_iff (S := D) K _).mp
      (IsAdicComplete.of_finite_projective _ _)
  have : IsHausdorff K (D ⊗[R] R) :=
    IsHausdorff.of_injective K (TensorProduct.rid R D).toLinearMap (TensorProduct.rid R D).injective
  obtain ⟨c, hc⟩ := hb
  have h (n : ℕ) := tensor_depth D (hf (n + c + (n + 1)) (by omega)) I.subtype (K ^ n) (hc n)
  refine ⟨tensor_injective_of_depth hf _ c hc, ?_⟩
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

end TorCriterion

section CompleteAlgebra

variable {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]
    {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p D]
    (P : Prism p A)

local notation "K" => (Ideal.span {(p : A)} ⊔ P.ideal)

/-- Paper: BS Lemma 3.7(2)–(3), pp. 30–31, in the case of a classically
complete algebra with faithfully flat finite reductions. -/
private theorem prism_of_flat_reductions (hb : P.IsBounded)
    (hδ : DeltaRing.IsDeltaMap p (algebraMap A D))
    [IsAdicComplete K D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.FaithfullyFlat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] D)) :
    (∃ Q : Prism p D, Q.IsBounded ∧ Q.ideal = P.ideal.map (algebraMap A D)) ∧
      IsCompletelyFaithfullyFlatModule A K (ModuleCat.of A D) := by
  have hflat := fun n hn => (hf n hn).toFlat
  obtain ⟨hinj, hsep⟩ := tensor_ideal hflat (ideal_depth P hb)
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
    exact ⟨tor_principal (ModuleCat.of A D) P.ideal (p : A) hinj _
      (fun x => by rw [LinearMap.smul_apply, LinearMap.id_apply, pow_one]) (hi 1) h1.toFlat, h1⟩

end CompleteAlgebra

section FiniteReductions

variable {A B C U D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing U] [CommRing D]

/-- At each finite precision ordinary base change preserves faithful flatness. -/
private theorem tensor_reduction [Algebra A B] [Algebra A C] {I : Ideal A} {J : Ideal C}
    (h : I.map (algebraMap A C) = J)
    (hf : Module.FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] B)) :
    Module.FaithfullyFlat (C ⧸ J) ((C ⧸ J) ⊗[C] (C ⊗[A] B)) := by
  subst J
  let S := C ⧸ I.map (algebraMap A C)
  let e := (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) S S B).trans
    (AlgebraTensorModule.cancelBaseChange A C S S B).symm
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e.symm

private theorem transfer_reduction [Algebra C U] [Algebra C D] [Algebra U D]
    [IsScalarTower C U D] (I : Ideal C)
    (h : Function.Bijective (Ideal.quotientMap (I.map (algebraMap C D)) (algebraMap U D)
      (show I.map (algebraMap C U) ≤ _ from Ideal.map_le_iff_le_comap.mp
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]))))
    (hf : Module.FaithfullyFlat (C ⧸ I) ((C ⧸ I) ⊗[C] U)) :
    Module.FaithfullyFlat (C ⧸ I) ((C ⧸ I) ⊗[C] D) := by
  let q : (U ⧸ I.map (algebraMap C U)) →ₐ[C ⧸ I] D ⧸ I.map (algebraMap C D) :=
    { Ideal.quotientMap _ (algebraMap U D)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])) with
      commutes' := by
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk _ (algebraMap U D (algebraMap C U x)) =
          Ideal.Quotient.mk _ (algebraMap C D x)
        rw [← IsScalarTower.algebraMap_apply C U D] }
  let e := ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor U I).symm.trans
    (AlgEquiv.ofBijective q h)).trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I)
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e.symm.toLinearEquiv

private theorem completion_reduction [Algebra C U] {I : Ideal C} (hfg : I.FG) (n : ℕ)
    (hf : Module.FaithfullyFlat (C ⧸ I ^ n) ((C ⧸ I ^ n) ⊗[C] U)) :
    Module.FaithfullyFlat (C ⧸ I ^ n)
      ((C ⧸ I ^ n) ⊗[C] AdicCompletion (I.map (algebraMap C U)) U) := by
  let D := AdicCompletion (I.map (algebraMap C U)) U
  refine transfer_reduction (D := D) (I ^ n) ?_ hf
  suffices ∀ h : (I ^ n).map (algebraMap C U) ≤
      ((I ^ n).map (algebraMap C D)).comap (algebraMap U D),
      Function.Bijective (Ideal.quotientMap _ (algebraMap U D) h) from this _
  rw [Ideal.map_pow, Ideal.map_pow, IsScalarTower.algebraMap_eq C U D, ← Ideal.map_map]
  intro h
  exact AdicCompletion.quotientMap_algebraMap_bijective (Ideal.FG.map hfg _) n

private theorem tensor_completion_reductions [Algebra A B] [Algebra A C]
    {I : Ideal A} {J : Ideal C} (h : I.map (algebraMap A C) = J) (hfg : J.FG)
    (ha : IsCompletelyFaithfullyFlatModule A I (ModuleCat.of A B)) (n : ℕ) (hn : 1 ≤ n) :
    let U := C ⊗[A] B
    Module.FaithfullyFlat (C ⧸ J ^ n)
      ((C ⧸ J ^ n) ⊗[C] AdicCompletion (J.map (algebraMap C U)) U) := by
  apply completion_reduction hfg
  exact tensor_reduction (I := I ^ n) (by rw [Ideal.map_pow, h])
    (faithfullyFlat_quotient_pow_of_completelyFaithfullyFlat (ModuleCat.of A B) n hn ha)

end FiniteReductions

section Delta

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B C U E : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing U] [CommRing E]
    [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] [DeltaRing p U] [DeltaRing p E]

/-- The lift of a δ-map from a dense subring commutes with δ. The continuity
estimate of BS Lemma 2.17 loses just one step of the filtration. -/
private theorem delta_of_dense {I : Ideal U} {J : Ideal E} (hfg : I.FG)
    (hp : (p : U) ∈ I) (hp' : (p : E) ∈ J) [IsHausdorff J E]
    [DeltaRing p (AdicCompletion I U)]
    (hj : IsDeltaMap p (algebraMap U (AdicCompletion I U)))
    (F : AdicCompletion I U →+* E) (hF : I.map (F.comp (algebraMap U (AdicCompletion I U))) ≤ J)
    (hd : IsDeltaMap p (F.comp (algebraMap U (AdicCompletion I U)))) : IsDeltaMap p F := by
  let j := algebraMap U (AdicCompletion I U)
  have hmap : (I.map j).map F ≤ J := by rw [Ideal.map_map]; exact hF
  have hpow {n : ℕ} {x : AdicCompletion I U} (h : x ∈ (I.map j) ^ n) : F x ∈ J ^ n := by
    have hh := Ideal.mem_map_of_mem F h
    rw [Ideal.map_pow] at hh
    exact Ideal.pow_right_mono hmap n hh
  have hpj : (p : AdicCompletion I U) ∈ I.map j := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem j hp
  constructor
  intro x
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := J)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg (n + 1) x
  rw [Ideal.map_pow] at ha
  have h1 := hpow (delta_sub_delta_mem_pow hpj ha)
  have h2 := hpow ha
  rw [map_sub] at h1 h2
  have he : F (delta p (j a)) = delta p (F (j a)) := by
    rw [← hj.map_delta]
    exact hd.map_delta a
  rw [← sub_sub_sub_cancel_right _ _ (delta p (F (j a)))]
  exact sub_mem (he ▸ h1) (delta_sub_delta_mem_pow hp' h2)

/-- Tensor product of δ-rings, with the base-change leg on the left. -/
private theorem tensor_lift [Algebra A B] [Algebra A C]
    (ha : IsDeltaMap p (algebraMap A B)) (hg : IsDeltaMap p (algebraMap A C))
    {b : B →+* E} {c : C →+* E} (hb : IsDeltaMap p b) (hc : IsDeltaMap p c)
    (h : b.comp (algebraMap A B) = c.comp (algebraMap A C)) :
    letI := DeltaRing.tensorProduct p hg ha
    ∃ F : C ⊗[A] B →+* E, IsDeltaMap p F ∧
      F.comp Algebra.TensorProduct.includeRight.toRingHom = b ∧
      F.comp (algebraMap C (C ⊗[A] B)) = c := by
  let := DeltaRing.tensorProduct p hg ha
  let := (c.comp (algebraMap A C)).toAlgebra
  let b' : B →ₐ[A] E := { b with commutes' := RingHom.congr_fun h }
  let c' : C →ₐ[A] E := { c with commutes' := fun _ => rfl }
  refine ⟨(Algebra.TensorProduct.productMap c' b').toRingHom,
    isDeltaMap_productMap hg ha (f := c') (g := b') hc hb, ?_, ?_⟩
  · ext x
    change Algebra.TensorProduct.productMap c' b' (1 ⊗ₜ[A] x) = b' x
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
  · ext x
    change Algebra.TensorProduct.productMap c' b' (x ⊗ₜ[A] 1) = c' x
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]

/-- Extend the universal map on the ordinary tensor product through the joint
completion. Its two restrictions determine it, even among ring maps. -/
private theorem completion_lift (i : B →+* U) (j : C →+* U)
    {I : Ideal C} {J : Ideal E} (hfg : I.FG) (hp : (p : U) ∈ I.map j)
    (hp' : (p : E) ∈ J) [IsAdicComplete J E]
    [DeltaRing p (AdicCompletion (I.map j) U)]
    (hd : IsDeltaMap p (algebraMap U (AdicCompletion (I.map j) U)))
    (b : B →+* E) (c : C →+* E) (hc : I.map c ≤ J)
    (F : U →+* E) (hF : IsDeltaMap p F) (h1 : F.comp i = b) (h2 : F.comp j = c)
    (hu : ∀ G : U →+* E, G.comp i = b → G.comp j = c → G = F) :
    let D := AdicCompletion (I.map j) U
    let k := algebraMap U D
    ∃ φ : D →+* E, IsDeltaMap p φ ∧ φ.comp (k.comp i) = b ∧ φ.comp (k.comp j) = c ∧
      ∀ ψ : D →+* E, ψ.comp (k.comp i) = b → ψ.comp (k.comp j) = c → ψ = φ := by
  let D := AdicCompletion (I.map j) U
  let k := algebraMap U D
  have hm : (I.map j).map F ≤ J := by rw [Ideal.map_map, h2]; exact hc
  let φ := AdicCompletion.liftOfComplete F hm
  have he : φ.comp k = F :=
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap F hm)
  refine ⟨φ, delta_of_dense (Ideal.FG.map hfg j) hp hp' hd φ
    (by rw [he]; exact hm) (by rw [he]; exact hF), ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, he, h1]
  · rw [← RingHom.comp_assoc, he, h2]
  · intro ψ hi hj
    have hψ : ψ.comp k = F := hu _ hi hj
    apply AdicCompletion.liftOfComplete_unique (Ideal.FG.map hfg j) F hm _ hψ
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hψ]
    exact hm

end Delta

section UniversalProperty

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B C D : BP.{u} p}

private theorem hom_ext_bp {f g : A ⟶ B} (h : f.hom.toRingHom = g.hom.toRingHom) :
    f = g := ObjectProperty.hom_ext (bounded p) (Prism.Hom.ext h)

private theorem comp_bp (a : A ⟶ B) (b : B ⟶ C) :
    (a ≫ b).hom.toRingHom = b.hom.toRingHom.comp a.hom.toRingHom :=
  PrismCat.comp_toRingHom a.hom b.hom

private theorem joint_map (a : A ⟶ B) :
    (Ideal.span {(p : A.obj.carrier)} ⊔ A.obj.prism.ideal).map a.hom.toRingHom =
      Ideal.span {(p : B.obj.carrier)} ⊔ B.obj.prism.ideal := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, a.hom.map_ideal_eq]

/-- Turn the unique ring map with its δ compatibility into a morphism of
bounded prisms. Preservation of the ideal follows from the leg out of C. -/
private theorem isPushout_of_ring_lifts (a : A ⟶ B) (g : A ⟶ C) (b : B ⟶ D) (c : C ⟶ D)
    (hw : b.hom.toRingHom.comp a.hom.toRingHom = c.hom.toRingHom.comp g.hom.toRingHom)
    (hl : ∀ (E : BP.{u} p) (r : B ⟶ E) (s : C ⟶ E),
      r.hom.toRingHom.comp a.hom.toRingHom = s.hom.toRingHom.comp g.hom.toRingHom →
      ∃ φ : D.obj.carrier →+* E.obj.carrier, IsDeltaMap p φ ∧
        φ.comp b.hom.toRingHom = r.hom.toRingHom ∧ φ.comp c.hom.toRingHom = s.hom.toRingHom ∧
        ∀ ψ : D.obj.carrier →+* E.obj.carrier,
          ψ.comp b.hom.toRingHom = r.hom.toRingHom →
          ψ.comp c.hom.toRingHom = s.hom.toRingHom → ψ = φ) :
    IsPushout a g b c := by
  have hw' : a ≫ b = g ≫ c := by
    apply hom_ext_bp
    rwa [comp_bp, comp_bp]
  have lift (t : PushoutCocone a g) :
      ∃ f : D ⟶ t.pt, b ≫ f = t.inl ∧ c ≫ f = t.inr ∧
        ∀ e : D ⟶ t.pt, b ≫ e = t.inl → c ≫ e = t.inr → e = f := by
    have ht := congrArg (fun f : A ⟶ t.pt => f.hom.toRingHom) t.condition
    rw [comp_bp, comp_bp] at ht
    obtain ⟨φ, hφ, hr, hs, hu⟩ := hl t.pt t.inl t.inr ht
    have hi : D.obj.prism.ideal.map φ ≤ t.pt.obj.prism.ideal := by
      rw [← c.hom.map_ideal_eq, Ideal.map_map, hs]
      exact t.inr.hom.map_ideal_le
    let l : D ⟶ t.pt := ObjectProperty.homMk (Prism.Hom.mk φ hφ hi)
    refine ⟨l, hom_ext_bp ((comp_bp b l).trans hr), hom_ext_bp ((comp_bp c l).trans hs), ?_⟩
    intro e h₁ h₂
    apply hom_ext_bp
    exact hu e.hom.toRingHom (by rw [← comp_bp, h₁]) (by rw [← comp_bp, h₂])
  choose f hf using lift
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw' f
    (fun t => (hf t).1) (fun t => (hf t).2.1) (fun t => (hf t).2.2))

end UniversalProperty

section Assembly

private theorem flat_restrict {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
    (K : Ideal R) (h : IsCompletelyFaithfullyFlatModule R K (ModuleCat.of R D))
    {f : R →+* D} (hf : f = algebraMap R D) :
    IsCompletelyFaithfullyFlatModule R K
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of D D)) := by
  subst f
  rw [← toAlgebra_algebraMap (R := R) (S := D)] at h
  exact h

end Assembly

/-- Paper: BS Lemma 3.7(3)–(4), pp. 30–31, and Corollary 3.12, p. 33 (proof, first paragraph).
The pushout of a faithfully flat morphism `a : A ⟶ B` along an arbitrary morphism `g : A ⟶ C`
exists in the category of bounded prisms `BP.{u} p`, and the base-changed morphism `c : C ⟶ D`
is again faithfully flat. -/
theorem exists_completedPushout
    {p : ℕ} [Fact p.Prime] {A B C : BP.{u} p} (a : A ⟶ B) (g : A ⟶ C)
    (ha : IsFaithfullyFlat a.hom) :
    ∃ (D : BP.{u} p) (b : B ⟶ D) (c : C ⟶ D),
      IsPushout a g b c ∧ IsFaithfullyFlat c.hom := by
  let R := A.obj.carrier
  let S := B.obj.carrier
  let T := C.obj.carrier
  let := a.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  let K : Ideal T := Ideal.span {(p : T)} ⊔ C.obj.prism.ideal
  have hfg : K.FG := joint_fg C.obj.prism
  let U := T ⊗[R] S
  let i : S →+* U := Algebra.TensorProduct.includeRight.toRingHom
  let j := algebraMap T U
  have hδa : DeltaRing.IsDeltaMap p (algebraMap R S) := a.hom.isDeltaMap
  have hδg : DeltaRing.IsDeltaMap p (algebraMap R T) := g.hom.isDeltaMap
  let := DeltaRing.tensorProduct p hδg hδa
  have hδi : DeltaRing.IsDeltaMap p i := DeltaRing.isDeltaMap_includeRight_tensorProduct hδg hδa
  have hδj : DeltaRing.IsDeltaMap p j := DeltaRing.isDeltaMap_includeLeft_tensorProduct hδg hδa
  have hp : (p : U) ∈ K.map j := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem j
      (show (p : T) ∈ K from Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  let V := AdicCompletion (K.map j) U
  let k := algebraMap U V
  let := DeltaRing.adicCompletion hp
  have hδk : DeltaRing.IsDeltaMap p k :=
    ⟨fun x => (DeltaRing.delta_adicCompletion_algebraMap hp x).symm⟩
  have hkj : k.comp j = algebraMap T V := (IsScalarTower.algebraMap_eq T U V).symm
  have hδ : DeltaRing.IsDeltaMap p (algebraMap T V) := hkj ▸ hδk.comp hδj
  have hV : IsAdicComplete K V := (IsAdicComplete.map_algebraMap_iff (S := U) K V).mp
    (AdicCompletion.isAdicComplete (Ideal.FG.map hfg j))
  have hf := tensor_completion_reductions (B := S) (joint_map g) hfg ha
  obtain ⟨⟨Q, hb, hQ⟩, hc⟩ := prism_of_flat_reductions C.obj.prism C.property hδ hf
  let D : BP.{u} p := ⟨PrismCat.of Q, hb⟩
  have hw : (k.comp i).comp a.hom.toRingHom = (k.comp j).comp g.hom.toRingHom := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc]
    exact congrArg (k.comp ·)
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R) (A := T) (B := S)).symm
  rw [← hkj] at hQ
  have hi : B.obj.prism.ideal.map (k.comp i) ≤ Q.ideal := by
    rw [← a.hom.map_ideal_eq, Ideal.map_map, hw, ← Ideal.map_map, g.hom.map_ideal_eq, hQ]
  let b : B ⟶ D := ObjectProperty.homMk (Prism.Hom.mk (k.comp i) (hδk.comp hδi) hi)
  let c : C ⟶ D := ObjectProperty.homMk (Prism.Hom.mk (k.comp j) (hδk.comp hδj) hQ.ge)
  refine ⟨D, b, c, isPushout_of_ring_lifts a g b c hw ?_, flat_restrict K hc hkj⟩
  intro E r s hrs
  let J := Ideal.span {(p : E.obj.carrier)} ⊔ E.obj.prism.ideal
  have hE : IsAdicComplete J E.obj.carrier := prism_complete E.obj.prism E.property
  have hJ : (p : E.obj.carrier) ∈ J := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  obtain ⟨F, hF, h1, h2⟩ := tensor_lift hδa hδg r.hom.isDeltaMap s.hom.isDeltaMap hrs
  have hu (G : U →+* E.obj.carrier) (hGi : G.comp i = r.hom.toRingHom)
      (hGj : G.comp j = s.hom.toRingHom) : G = F :=
    Algebra.TensorProduct.ringHom_ext (hGj.trans h2.symm) (hGi.trans h1.symm)
  exact completion_lift i j hfg hp hJ hδk _ _ (joint_map s).le F hF h1 h2 hu

/-- Paper: BS Corollary 3.12, p. 33 (proof, first paragraph).
Faithfully flat cospan refinement in `BP.{u} p`. -/
theorem bs_3_12_flat_refinement
    {p : ℕ} [Fact p.Prime] {A B C : BP.{u} p} (a : A ⟶ B) (g : A ⟶ C)
    (ha : IsFaithfullyFlat a.hom) :
    ∃ (D : BP.{u} p) (b : B ⟶ D) (c : C ⟶ D),
      a ≫ b = g ≫ c ∧ IsFaithfullyFlat c.hom := by
  obtain ⟨D, b, c, hpo, hc⟩ := exists_completedPushout a g ha
  exact ⟨D, b, c, hpo.w, hc⟩

/-- Paper: BS Corollary 3.12, p. 33. Pullback of flat covers along any morphism `f : P ⟶ Q`
of bounded prisms makes `(Under.map f).op` cocontinuous for the flat test topologies. -/
theorem instCocontinuous_of_bs_3_12
    {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (f : P ⟶ Q) :
    (Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P) :=
  cocontinuous_of_flat_refinement f (fun a g ha => bs_3_12_flat_refinement a g ha)

end Masullo.Foundations.PrismaticSite

end
end
