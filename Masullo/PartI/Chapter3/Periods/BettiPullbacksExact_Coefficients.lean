module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.ZMod.Basic
import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Coefficients_Imports

/-!
# Passage from finite to integral comparisons

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. For a complex of projective
ℤ-modules, take the inverse limit of comparisons modulo `p^k`.
The comparison over `L` in the next degree supplies the bound on
p-primary torsion. This lets us work directly with singular cochains without
choosing finite cellular models for a morphism.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.Coefficients

open scoped TensorProduct
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)

section PadicLimit

open scoped Pointwise
variable {p : Nat.Primes} [Fact p.val.Prime]
  {H : Type} [AddCommGroup H] [Module ℤ H]

/-- Modulo `p^k` every p-adic scalar can be replaced by an integer. -/
private theorem padicApprox (k : ℕ) (z : ℤ_[p.val] ⊗[ℤ] H) :
    ∃ (x : H) (w : ℤ_[p.val] ⊗[ℤ] H),
      z = 1 ⊗ₜ[ℤ] x + (p.val : ℤ_[p.val]) ^ k • w := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    let n := (PadicInt.toZModPow k a).val
    have hd : (p.val : ℤ_[p.val]) ^ k ∣ a - n := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨b, hb⟩ := hd
    refine ⟨n • x, b ⊗ₜ[ℤ] x, ?_⟩
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul' ((p.val : ℤ_[p.val]) ^ k),
      smul_eq_mul, nsmul_eq_mul, mul_one, ← TensorProduct.add_tmul, ← hb, add_sub_cancel]
  | add z w hz hw =>
    obtain ⟨x, a, rfl⟩ := hz
    obtain ⟨y, b, rfl⟩ := hw
    exact ⟨x + y, a + b, by rw [TensorProduct.tmul_add, smul_add, add_add_add_comm]⟩

/-- Vanishing at level `k` detects divisibility by `p^k` on the tensor product. -/
private theorem padicCongruence {E : Type*} [AddCommGroup E] [Module ℤ_[p.val] E]
    {A : Type*} [AddCommGroup A] (k : ℕ) (π : E →+ A)
    (hπ : ∀ y, π ((p.val : ℤ_[p.val]) ^ k • y) = 0)
    (a : ℤ_[p.val] ⊗[ℤ] H →ₗ[ℤ_[p.val]] E)
    (ha : ∀ x, π (a (1 ⊗ₜ[ℤ] x)) = 0 → ∃ y, x = (p.val ^ k) • y)
    (z w : ℤ_[p.val] ⊗[ℤ] H) :
    z ≡ w [SMOD (Ideal.span {(p.val : ℤ_[p.val])}) ^ k • (⊤ : Submodule ℤ_[p.val] _)] ↔
      π (a z) = π (a w) := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, ← sub_eq_zero, ← map_sub, ← map_sub]
  constructor
  · rintro ⟨v, -, hv⟩
    rw [← hv, map_smul, hπ]
  · obtain ⟨x, v, hv⟩ := padicApprox (p := p) k (z - w)
    rw [hv, map_add, map_smul, map_add, hπ, add_zero]
    intro hx
    obtain ⟨y, rfl⟩ := ha x hx
    refine ⟨1 ⊗ₜ[ℤ] y + v, Submodule.mem_top, ?_⟩
    rw [smul_add, TensorProduct.smul_tmul' ((p.val : ℤ_[p.val]) ^ k), smul_eq_mul, mul_one,
      ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_one, Nat.cast_pow]

/-- The finite p-adic module is separated and complete. Hence a map inducing
the right congruences and hitting all projected classes is bijective. -/
private theorem padicBijective {E : Type*} [AddCommGroup E] [Module ℤ_[p.val] E]
    {A : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [Module.Finite ℤ_[p.val] (ℤ_[p.val] ⊗[ℤ] H)]
    (π : ∀ k, E →+ A k) (sep : ∀ x y, (∀ k, π k x = π k y) → x = y)
    (compat : ∀ k x y, π (k + 1) x = π (k + 1) y → π k x = π k y)
    (kill : ∀ k y, π k ((p.val : ℤ_[p.val]) ^ k • y) = 0)
    (a : ℤ_[p.val] ⊗[ℤ] H →ₗ[ℤ_[p.val]] E)
    (ker : ∀ k x, π k (a (1 ⊗ₜ[ℤ] x)) = 0 → ∃ y, x = (p.val ^ k) • y)
    (dense : ∀ k y, ∃ x, π k (a (1 ⊗ₜ[ℤ] x)) = π k y) :
    Function.Bijective a := by
  let I := Ideal.span {(p.val : ℤ_[p.val])}
  have : IsAdicComplete I ℤ_[p.val] := by
    rw [show I = IsLocalRing.maximalIdeal _ from PadicInt.maximalIdeal_eq_span_p.symm]
    infer_instance
  have := IsAdicComplete.of_finite I (ℤ_[p.val] ⊗[ℤ] H)
  have key := fun k => padicCongruence (p := p) k (π k) (kill k) a (ker k)
  constructor
  · intro z w h
    apply sub_eq_zero.mp
    refine IsHausdorff.haus' (I := I) _ fun k => SModEq.zero.mpr (SModEq.sub_mem.mp ?_)
    exact (key k z w).mpr (congrArg _ h)
  · intro y
    choose x hx using fun k => dense k y
    have hy (k n : ℕ) (h : k ≤ n) : π k (a (1 ⊗ₜ[ℤ] x n)) = π k y := by
      induction h using Nat.decreasingInduction with
      | self => exact hx n
      | of_succ k _ ih => exact compat k _ _ ih
    obtain ⟨w, hw⟩ := IsPrecomplete.prec' (I := I) (fun n => (1 : ℤ_[p.val]) ⊗ₜ[ℤ] x n)
      (fun {k n} h => (key k _ _).mpr ((hx k).trans (hy k n h).symm))
    exact ⟨w, sep _ _ fun k => ((key k _ _).mp (hw k)).symm.trans (hx k)⟩

end PadicLimit

section Bockstein

/-- A finite module over a Noetherian ring has no nonzero infinitely
p-divisible sequence of p-primary torsion elements. -/
private theorem vanishTower {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (p : ℕ) (z : ℕ → M) (hk : ∀ k, (p ^ k) • z k = 0)
    (hr : ∀ k, z k = p • z (k + 1)) (k : ℕ) : z k = 0 := by
  let K (n : ℕ) := LinearMap.ker ((p ^ n) • (LinearMap.id : M →ₗ[R] M))
  obtain ⟨J, ⟨d, rfl⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun J : Submodule R M => ∃ n, K n = J) ⟨_, 0, rfl⟩
  have hle : K d ≤ K (k + d) := by
    intro y hy
    change (p ^ (k + d)) • y = 0
    rw [pow_add, mul_smul, show (p ^ d) • y = 0 from hy, smul_zero]
  have h (n : ℕ) : z k = (p ^ n) • z (k + n) := by
    induction n with
    | zero => rw [pow_zero, one_smul, Nat.add_zero]
    | succ n ih => rw [ih, hr (k + n), pow_succ, mul_smul, Nat.add_assoc]
  rw [h d]
  exact hmax ⟨_, rfl⟩ hle (show z (k + d) ∈ K (k + d) from hk _)

/-- Align the integral actions on the tensor product with the localization
action before applying the zero criterion for a localized module. -/
private theorem tensorZeroAway {B H : Type} [CommRing B] [mB : Module ℤ B]
    [AddCommGroup H] [mH : Module ℤ H] (n : ℤ) (hl : ∃ _ : Algebra ℤ B, IsLocalization.Away n B)
    (x : H) (hz : (1 : B) ⊗ₜ[ℤ] x = 0) : ∃ d : ℕ, n ^ d • x = 0 := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  obtain ⟨A, hA⟩ := hl
  obtain rfl : mB = @Algebra.toModule ℤ B _ _ A := Subsingleton.elim _ _
  have hloc := IsLocalization.tensorProduct_isLocalizedModule (Submonoid.powers n) B (M := H)
  obtain ⟨⟨_, d, rfl⟩, hd⟩ :=
    (@IsLocalizedModule.eq_zero_iff ℤ _ _ H _ _ _ _ (@TensorProduct.instModule ℤ _ B H _ _
      (@Algebra.toModule ℤ B _ _ A) _) _ hloc x).mp hz
  exact ⟨d, hd⟩

/-- The constant coefficient projects `L` onto `B`. A class killed on
tensoring with `L` is thus killed by a power of `N`, prime to `p`. -/
private theorem detectPrimary {N : ℕ+} (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val)
    {H : Type} [AddCommGroup H] [mH : Module ℤ H] (x : H) (k : ℕ)
    (hx : (p.val ^ k) • x = 0) (hz : (1 : L(N)) ⊗ₜ[ℤ] x = 0) : x = 0 := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  let u : L(N) →+ B(N) := HahnSeries.coeff.addMonoidHom (0 : ℤ)
  have h1 : u 1 = 1 := HahnSeries.coeff_one.trans (by simp only [ite_true])
  have h := congrArg (LinearMap.rTensor H u.toIntLinearMap) hz
  rw [LinearMap.rTensor_tmul, AddMonoidHom.coe_toIntLinearMap, h1, map_zero] at h
  obtain ⟨d, hd'⟩ := tensorZeroAway (N.val : ℤ) (B := B(N)) ⟨inferInstance, inferInstance⟩ x h
  have hc := (p.property.coprime_iff_not_dvd.mpr hpN).isCoprime.pow (m := k) (n := d)
  obtain ⟨a, b, hab⟩ := hc
  have hx' : (p.val : ℤ) ^ k • x = 0 := by rw [← Nat.cast_pow, natCast_zsmul, hx]
  calc
    x = (1 : ℤ) • x := (one_smul _ _).symm
    _ = 0 := by rw [← hab, add_smul, mul_smul, mul_smul, hx', hd', smul_zero, smul_zero, add_zero]

end Bockstein

section Reduction

private theorem extendInt {R H E : Type*} [CommRing R]
    [mR : Module ℤ R] [@SMulCommClass ℤ R R mR.toSMul _]
    [AddCommGroup H] [mH : Module ℤ H] [AddCommGroup E] [Module R E] (a : H →+ E) :
    ∃ b : R ⊗[ℤ] H →ₗ[R] E, ∀ x, b (1 ⊗ₜ[ℤ] x) = a x := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  obtain rfl : mR = AddCommGroup.toIntModule R := Subsingleton.elim _ _
  refine ⟨LinearMap.liftBaseChange R a.toIntLinearMap, fun x => ?_⟩
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

open CategoryTheory Limits HomologicalComplex

variable (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (p : Nat.Primes) (i k : ℕ)

/-- Cochains on the integral chains `C` with values in the abelian group `R`. -/
@[expose] public def cochains (R : Type) [AddCommGroup R] :
    CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun j => ModuleCat.of ℤ (C.X j →ₗ[ℤ] R))
    (fun j => ModuleCat.ofHom {
      toFun := fun f => f.comp (C.d (j + 1) j).hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })
    (fun j => by
      ext f x
      change f ((C.d (j + 1) j).hom ((C.d (j + 1 + 1) (j + 1)).hom x)) = 0
      exact (congrArg f (congrArg (fun m => m.hom x)
        (C.d_comp_d (j + 1 + 1) (j + 1) j))).trans (map_zero f))

/-- Change coefficients by postcomposition. -/
@[expose] public def postcompose {R S : Type} [AddCommGroup R]
    [AddCommGroup S] (a : R →ₗ[ℤ] S) :
    cochains C R ⟶ cochains C S :=
  CochainComplex.ofHom (fun j => ModuleCat.ofHom (a.compRight ℤ (M := C.X j))) (by
    intro j
    simp only [cochains, CochainComplex.of_d]
    rfl)

local notation "K" => cochains C ℤ
local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)

/-- Reduction of cochains modulo `p^k`. -/
@[expose] public def reduction : K ⟶ cochains C M(p,k) :=
  postcompose C (Int.castRingHom M(p,k)).toAddMonoidHom.toIntLinearMap

/-- Transition on cochains with finite coefficients. -/
@[expose] public def transition : cochains C M(p,k+1) ⟶ cochains C M(p,k) :=
  postcompose C (ZMod.castHom (pow_dvd_pow p.val k.le_succ) M(p,k)).toAddMonoidHom.toIntLinearMap

private theorem transition_π :
    reduction C p (k + 1) ≫ transition C p k = reduction C p k := by
  refine HomologicalComplex.Hom.ext (funext fun j => ModuleCat.hom_ext
    (LinearMap.ext fun (f : C.X j →ₗ[ℤ] ℤ) => LinearMap.ext fun x => ?_))
  change ZMod.castHom (pow_dvd_pow p.val k.le_succ) M(p,k)
    ((f : C.X j →ₗ[ℤ] ℤ) x : M(p,k+1)) = _
  rw [map_intCast]
  rfl

private theorem powerSquare :
    (p.val • 𝟙 K) ≫ (p.val ^ k • 𝟙 K) = (p.val ^ (k + 1) • 𝟙 K) ≫ 𝟙 K := by
  rw [Category.comp_id, Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, pow_succ']

private theorem reduction_zero : (p.val ^ k • 𝟙 K) ≫ reduction C p k = 0 := by
  refine HomologicalComplex.Hom.ext (funext fun j => ModuleCat.hom_ext
    (LinearMap.ext fun (f : C.X j →ₗ[ℤ] ℤ) => LinearMap.ext fun x => ?_))
  change (((p.val ^ k) • (f : C.X j →ₗ[ℤ] ℤ) x : ℤ) : M(p,k)) = 0
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private def sequence := ShortComplex.mk _ _ (reduction_zero C p k)

/-- A functional vanishing modulo `n` lifts through multiplication by `n`. -/
private theorem lift_mul {A : Type} [AddCommGroup A] [Module ℤ A] [Module.Projective ℤ A]
    (n : ℕ) (f : A →ₗ[ℤ] ℤ) (hf : ∀ x, (f x : ZMod n) = 0) :
    ∃ g : A →ₗ[ℤ] ℤ, n • g = f := by
  let m := n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have h (x : A) : f x ∈ m.range := by
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hf x)
    exact ⟨a, (nsmul_eq_mul n a).trans ha.symm⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property m.rangeRestrict
    (f.codRestrict m.range h) m.surjective_rangeRestrict
  exact ⟨g, LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)⟩

private theorem reduction_exact (ht : ∀ j, Module.Projective ℤ (C.X j)) :
    (sequence C p k).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro j
  have := ht j
  refine { exact := (ShortComplex.moduleCat_exact_iff _).mpr ?_
           mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
           epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · intro x hx
    exact lift_mul (p.val ^ k) (x : C.X j →ₗ[ℤ] ℤ)
      (fun a => LinearMap.congr_fun (show ((Int.castRingHom M(p,k)).toAddMonoidHom.toIntLinearMap
        ∘ₗ (x : C.X j →ₗ[ℤ] ℤ)) = 0 from hx) a)
  · change Function.Injective fun x : C.X j →ₗ[ℤ] ℤ => (p.val ^ k) • x
    intro x y h
    exact LinearMap.ext fun z => nsmul_right_injective (pow_ne_zero k p.property.ne_zero)
      (LinearMap.congr_fun h z)
  · intro x
    exact Module.projective_lifting_property (Int.castRingHom M(p,k)).toAddMonoidHom.toIntLinearMap
      (x : C.X j →ₗ[ℤ] M(p,k)) ZMod.intCast_surjective

private theorem homology_mul (n : ℕ) :
    homologyMap (n • 𝟙 K) i = n • 𝟙 ((K).homology i) := by
  change (homologyFunctor _ _ i).map (n • 𝟙 K) = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

/-- The kernel of integral reduction consists of the classes divisible by `p^k`. -/
private theorem reduction_ker (ht : ∀ j, Module.Projective ℤ (C.X j))
    (x : (K).homology i) (hx : homologyMap (reduction C p k) i x = 0) :
    ∃ y, x = (p.val ^ k) • y := by
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((reduction_exact C p k ht).homology_exact₂ i) x hx
  change homologyMap (p.val ^ k • 𝟙 K) i y = x at hy
  rw [homology_mul] at hy
  exact ⟨y, hy.symm⟩

private def boundary (ht : ∀ j, Module.Projective ℤ (C.X j)) :
    (cochains C M(p,k)).homology i ⟶ (K).homology (i + 1) :=
  (reduction_exact C p k ht).δ i (i + 1) rfl

private theorem boundary_killed (ht : ∀ j, Module.Projective ℤ (C.X j))
    (x : (cochains C M(p,k)).homology i) :
    (p.val ^ k) • boundary C p i k ht x = 0 := by
  have h : boundary C p i k ht ≫ homologyMap (p.val ^ k • 𝟙 K) (i + 1) = 0 :=
    (reduction_exact C p k ht).δ_comp i (i + 1) rfl
  rw [homology_mul] at h
  exact congrArg (fun f => f.hom x) h

/-- The left map in the morphism of short exact sequences is multiplication
by `p`. Consequently reducing a class multiplies the boundary by `p`. -/
private theorem boundary_transition (ht : ∀ j, Module.Projective ℤ (C.X j))
    (x : (cochains C M(p,k+1)).homology i) :
    boundary C p i k ht (homologyMap (transition C p k) i x) =
      p.val • boundary C p i (k + 1) ht x := by
  let φ : sequence C p (k + 1) ⟶
      sequence C p k :=
    ShortComplex.homMk (p.val • 𝟙 K) (𝟙 K) (transition C p k) (powerSquare C p k)
      ((Category.id_comp _).trans (transition_π C p k).symm)
  have h : boundary C p i (k + 1) ht ≫ homologyMap (p.val • 𝟙 K) (i + 1) =
      homologyMap (transition C p k) i ≫ boundary C p i k ht :=
    HomologySequence.δ_naturality φ (reduction_exact C p (k + 1) ht)
      (reduction_exact C p k ht) i (i + 1) rfl
  rw [homology_mul] at h
  exact congrArg (fun f => f.hom x) h.symm

/-- A compatible family of classes with finite coefficients lifts levelwise to
integral cohomology. Finiteness is only needed in the next degree over `L`. -/
private theorem lift_level {N : ℕ+} (hpN : ¬ p.val ∣ N.val)
    [IsNoetherian L(N) (L(N) ⊗[ℤ] (K).homology (i + 1))]
    (ht : ∀ j, Module.Projective ℤ (C.X j))
    (y : ∀ k, (cochains C M(p,k)).homology i)
    (hy : ∀ k, homologyMap (transition C p k) i (y (k + 1)) = y k) :
    ∃ x, homologyMap (reduction C p k) i x = y k := by
  let z (n : ℕ) := boundary C p i n ht (y n)
  let u := TensorProduct.mk ℤ L(N) ((K).homology (i + 1)) 1
  have hk (n : ℕ) : (p.val ^ n) • z n = 0 := boundary_killed C p i n ht (y n)
  have hr (n : ℕ) : z n = p.val • z (n + 1) :=
    (congrArg (boundary C p i n ht).hom (hy n)).symm.trans (boundary_transition C p i n ht _)
  apply (ShortComplex.moduleCat_exact_iff _).mp
    ((reduction_exact C p k ht).homology_exact₃ i (i + 1) rfl) (y k)
  refine detectPrimary p hpN (z k) k (hk k) ?_
  exact vanishTower (R := L(N)) p.val (fun n => u (z n))
    (fun n => by rw [← map_nsmul, hk, map_zero])
    (fun n => by rw [hr n, map_nsmul]) k

variable {A : ℕ → Type 2} [∀ k, AddCommGroup (A k)]
  {E : Type 2} [AddCommGroup E] [Fact p.val.Prime] [Module ℤ_[p.val] E]

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Pass from a compatible
system of finite coefficient comparisons to a p-adic comparison. Keep the
formula on integral classes to check naturality after taking limits. -/
public theorem compare {N : ℕ+} (hpN : ¬ p.val ∣ N.val)
    (ht : ∀ j, Module.Projective ℤ (C.X j))
    [IsNoetherian L(N) (L(N) ⊗[ℤ] (K).homology (i + 1))]
    [Module.Finite ℤ_[p.val] (ℤ_[p.val] ⊗[ℤ] (K).homology i)]
    (π : ∀ k, E →+ A k) (r : ∀ k, A (k + 1) →+ A k)
    (compat : ∀ k x, r k (π (k + 1) x) = π k x)
    (sep : ∀ x y, (∀ k, π k x = π k y) → x = y)
    (kill : ∀ k y, π k ((p.val : ℤ_[p.val]) ^ k • y) = 0)
    (lift : ∀ a : ∀ k, (K).homology i →+ A k, (∀ k x, r k (a (k + 1) x) = a k x) →
      ∃ b : (K).homology i →+ E, ∀ k x, π k (b x) = a k x)
    (e : ∀ k, (cochains C M(p,k)).homology i ≃+ A k)
    (he : ∀ k y, r k (e (k + 1) y) = e k (homologyMap (transition C p k) i y)) :
    ∃ g : (ℤ_[p.val] ⊗[ℤ] (K).homology i) ≃ₗ[ℤ_[p.val]] E, ∀ k x,
      π k (g (1 ⊗ₜ[ℤ] x)) = e k (homologyMap (reduction C p k) i x) := by
  let ρ (k : ℕ) := (e k).toAddMonoidHom.comp
    (homologyMap (reduction C p k) i).hom.toAddMonoidHom
  have hρ (n : ℕ) (x : (K).homology i) : r n (ρ (n + 1) x) = ρ n x := by
    refine (he n _).trans (congrArg (e n) ?_)
    exact congrArg (fun f => f.hom x)
      ((homologyMap_comp _ _ i).symm.trans (congrArg (fun f => homologyMap f i)
        (transition_π C p n)))
  obtain ⟨a, ha⟩ := lift ρ hρ
  obtain ⟨b, hb'⟩ := extendInt (R := ℤ_[p.val]) a
  have hb (k : ℕ) (x : (K).homology i) :
      π k (b (1 ⊗ₜ[ℤ] x)) = e k (homologyMap (reduction C p k) i x) :=
    (congrArg (π k) (hb' x)).trans (ha k x)
  refine ⟨LinearEquiv.ofBijective b ?_, hb⟩
  refine padicBijective (p := p) π sep ?_ kill b ?_ ?_
  · intro n x y h
    rw [← compat n x, ← compat n y, h]
  · intro n x hx
    exact reduction_ker C p i n ht x ((e n).injective
      (((hb n x).symm.trans hx).trans (map_zero (e n)).symm))
  · intro n y
    let z (j : ℕ) := (e j).symm (π j y)
    have hz (j : ℕ) : homologyMap (transition C p j) i (z (j + 1)) = z j := by
      apply (e j).injective
      rw [← he]
      simp only [z, AddEquiv.apply_symm_apply, compat]
    obtain ⟨x, hx⟩ := lift_level C p i n hpN ht z hz
    exact ⟨x, (hb n x).trans ((congrArg (e n) hx).trans ((e n).apply_symm_apply _))⟩

end Reduction

end Masullo.Complete.BettiLattices.Coefficients
