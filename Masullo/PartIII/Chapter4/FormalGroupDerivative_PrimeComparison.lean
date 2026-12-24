module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_WeightRecursion
public import Masullo.PartIII.Chapter4.FormalGroupDerivative_Arithmetic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrimeComparison_Imports

/-! The primewise comparison and its arithmetic overlap, Complete (III.4.1.2.7–9),
p. 307. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open CategoryTheory CochainComplex HomComplex
open scoped Pointwise TensorProduct nonZeroDivisors

universe u
variable {S : Type u} [CommRing S]
variable {K L V W : CochainComplex (ModuleCat.{u} S) ℤ}
local notation "Pr" => {p : ℕ // p.Prime}

section Rational
variable (param : S) (M : ModuleCat.{u} S)
local notation "I" => Ideal.span (Singleton.singleton param)
local notation "Q" => parameterRationalModules S param
local notation "η" => parameterRationalUnit S param
local notation "T" => integerDenominators S
local notation "U" => Localization (integerDenominators S) ⊗[S] M

private theorem rational_complete :
    IsAdicComplete I ((Q).obj M) := by
  obtain ⟨e,_⟩ := parameterRationalCoordinates param M
  have : IsAdicComplete I (AdicCompletion I (U)) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton param)
  exact IsAdicComplete.of_linearEquiv e.symm

private theorem rational_regular (hr : IsSMulRegular M param) :
    IsSMulRegular ((Q).obj M) param := by
  obtain ⟨e,_⟩ := parameterRationalCoordinates param M
  have : Module.Flat S (Localization T) := IsLocalization.flat _ T
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := Localization T)
    (param • (LinearMap.id : M →ₗ[S] M)) hr
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id] at hi
  have hu : IsSMulRegular (U) param := hi
  exact (e.isSMulRegular_congr param).mpr hu.adicCompletion

private theorem denom_nat (t : T) : ∃ m : ℕ, m ≠ 0 ∧ (t : S) = (m : S) := by
  have ht : (t : S) ∈ (nonZeroDivisors ℕ).map (Nat.castRingHom S).toMonoidHom := t.property
  obtain ⟨m, hm, he⟩ := Submonoid.mem_map.mp ht
  exact ⟨m, mem_nonZeroDivisors_iff_ne_zero.mp hm, he.symm⟩

private theorem rational_bijective (t : T) :
    Function.Bijective (fun x : (Q).obj M ↦ (t : S) • x) := by
  obtain ⟨e,_⟩ := parameterRationalCoordinates param M
  let u := TensorProduct.mk S (Localization T) M 1
  let f := (t : S) • (LinearMap.id : (U) →ₗ[S] (U))
  have hf : Function.Bijective f := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units u t)
  let g := AdicCompletion.congr I (LinearEquiv.ofBijective f hf)
  have hg (x : AdicCompletion I (U)) : g x = (t : S) • x := by
    change AdicCompletion.map I f x = (t : S) • x
    rw [show f = (t : S) • (LinearMap.id : (U) →ₗ[S] (U)) from rfl,
      map_smul, LinearMap.smul_apply, AdicCompletion.map_id]
    rfl
  have he : (fun x : (Q).obj M ↦ (t : S) • x) = e.symm ∘ g ∘ e := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, hg, map_smul, LinearEquiv.symm_apply_apply]
  rw [he]
  exact e.symm.bijective.comp (g.bijective.comp e.bijective)

private theorem rational_factor (a : S) (ha : ∃ n : ℕ, n ≠ 0 ∧ param ∣ a - n) :
    Function.Bijective (fun y : (Q).obj M ↦ a • y) := by
  obtain ⟨n, hn, c, hc⟩ := ha
  have := rational_complete param M
  have hd : TauCeti.IsDerivedComplete I ((Q).obj M) := .of_isAdicComplete
  let t : T := ⟨(n : S), Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn, rfl⟩⟩
  let f : Module.End S ((Q).obj M) := (n : S) • LinearMap.id
  have hf : Function.Bijective f := rational_bijective param M t
  rw [sub_eq_iff_eq_add.mp hc, add_comm]
  have he : (fun y : (Q).obj M ↦ ((n : S) + param*c) • y) =
      ⇑(f + param • (c • LinearMap.id : Module.End S ((Q).obj M))) := by
    funext y
    rw [add_smul, mul_smul]
    rfl
  rw [he]
  exact hd.bijective_add_smul (Ideal.mem_span_singleton_self param) hf _

/-- Linearity of parameter-completed rationalization. -/
public theorem parameterRational_linear : (Q).Linear S := by
  constructor
  intro A B f r
  have := rational_complete param B
  apply rationalCompletion_ext param
    (fun t ↦ (Module.End.isUnit_iff _).mpr (rational_bijective param B t))
  rw [← NatTrans.naturality, Linear.comp_smul, ← NatTrans.naturality, Functor.id_map,
    Functor.id_map, Linear.smul_comp]

private theorem rational_clear (x : (Q).obj M) (n : ℕ) :
    ∃ (t : T) (a : M) (y : (Q).obj M),
      (t : S) • x - (η).app M a = param ^ n • y := by
  obtain ⟨e,he⟩ := parameterRationalCoordinates param M
  let u := TensorProduct.mk S (Localization T) M 1
  obtain ⟨z,hz⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I (U) n (e x))
  have hx : e x - AdicCompletion.of I (U) z ∈ (AdicCompletion.eval I (U) n).ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.eval_of]
    exact hz.symm
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton param),
    mem_principal_pow] at hx
  obtain ⟨w,hw⟩ := hx
  obtain ⟨⟨a,t⟩,ha⟩ := IsLocalizedModule.surj T u z
  have ha' : (t : S) • z = (1 : Localization T) ⊗ₜ[S] a := ha
  refine ⟨t, a, e.symm ((t : S) • w), e.injective ?_⟩
  rw [map_sub, map_smul, he, ← ha', map_smul, ← smul_sub, hw, smul_comm,
    map_smul, LinearEquiv.apply_symm_apply]

private theorem rational_saturated (n : ℕ)
    (hp : ∀ m : ℕ, m ≠ 0 → IsSMulRegular (M ⧸ (I ^ n • ⊤ : Submodule S M)) (m : S))
    (x : M) (hx : ∃ y : (Q).obj M, (η).app M x = param ^ n • y) :
    ∃ a : M, x = param ^ n • a := by
  obtain ⟨e,he⟩ := parameterRationalCoordinates param M
  obtain ⟨y,hy⟩ := hx
  let u := TensorProduct.mk S (Localization T) M 1
  have hmem : AdicCompletion.of I (U) (u x) ∈
      (I ^ n • ⊤ : Submodule S (AdicCompletion I (U))) :=
    (mem_principal_pow param n _).mpr ⟨e y, (he x).symm.trans (by rw [hy, map_smul])⟩
  obtain ⟨z,hz⟩ := (mem_principal_pow param n _).mp
    (AdicCompletion.of_mem_pow_smul_top_iff.mp hmem)
  obtain ⟨⟨a,t⟩,ha⟩ := IsLocalizedModule.surj T u z
  have ha' : (t : S) • z = u a := ha
  have heq : u ((t : S) • x) = u (param ^ n • a) := by
    rw [map_smul, hz, smul_comm, ha', map_smul]
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists T u).mp heq
  have hd (s : T) : IsSMulRegular (M ⧸ (I ^ n • ⊤ : Submodule S M)) (s : S) := by
    obtain ⟨m, hm, he'⟩ := denom_nat s
    rw [he']
    exact hp m hm
  have hr := (hd c).mul (hd t)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hr
  apply (mem_principal_pow param n x).mp
  apply hr
  rw [mul_smul, mem_principal_pow]
  exact ⟨(c : S) • a, hc.trans (smul_comm (c : S) (param ^ n) a)⟩

end Rational

section Lattices

variable (param : S) (M : ModuleCat.{u} S)
local notation "I" => Ideal.span (Singleton.singleton param)
local notation "Q" => parameterRationalModules S param
local notation "η" => parameterRationalUnit S param

/-- Completeness and the regularity needed to detect integrality in finite
parameter quotients. -/
public structure ComparisonLattice (param : S) (M : ModuleCat.{u} S) : Prop where
  complete : IsAdicComplete (Ideal.span {param}) M
  regular : IsSMulRegular M param
  torsion : ∀ n m : ℕ, m ≠ 0 →
    IsSMulRegular (M ⧸ ((Ideal.span {param}) ^ n • ⊤ : Submodule S M)) (m : S)

private theorem lift_mod_prime (p : S) (x : AdicCompletion (Ideal.span {p}) M) :
    ∃ (y : M) (z : AdicCompletion (Ideal.span {p}) M),
      x - AdicCompletion.of (Ideal.span {p}) M y = p • z := by
  let J := Ideal.span {p}
  obtain ⟨y,hy⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval J M 1 x)
  have hx : x - AdicCompletion.of J M y ∈ (AdicCompletion.eval J M 1).ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.eval_of]
    exact hy.symm
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton p),
    mem_principal_pow, pow_one] at hx
  exact ⟨y,hx⟩

private theorem weak_pair_completion (H : ComparisonLattice param M) (p : Pr) :
    RingTheory.Sequence.IsWeaklyRegular (AdicCompletion (Ideal.span {(p.val : S)}) M)
      [(p.val : S), param] := by
  let r := (p.val : S)
  let J := Ideal.span {r}
  have hm : IsSMulRegular M r := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    apply IsHausdorff.haus H.complete.toIsHausdorff x
    intro n
    rw [SModEq.zero, ← Submodule.Quotient.mk_eq_zero]
    apply (H.torsion n p.val p.property.ne_zero).right_eq_zero_of_smul
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk hx
  have hs : RingTheory.Sequence.IsWeaklyRegular M [param,r] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨H.regular, ?_⟩
    have ht := H.torsion 1 p.val p.property.ne_zero
    rw [pow_one, Submodule.ideal_span_singleton_smul] at ht
    exact ht
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨hm.adicCompletion, TauCeti.isSMulRegular_quotSMulTop_iff.mpr ?_⟩
  intro x c hc
  obtain ⟨y,z,hz⟩ := lift_mod_prime M r x
  let f := AdicCompletion.of J M
  have he : f (param • y) ∈ (J ^ 1 • ⊤ : Submodule S (AdicCompletion J M)) := by
    rw [mem_principal_pow, pow_one, map_smul]
    refine ⟨c - param • z, ?_⟩
    change x - f y = r • z at hz
    rw [smul_sub, hc, smul_comm r param, ← hz, smul_sub, sub_sub_cancel]
  have hr := hs.isSMulRegular_quotient_pow_smul_top 1
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hr
  obtain ⟨a,ha⟩ := (mem_principal_pow r 1 _).mp
    (hr y (AdicCompletion.of_mem_pow_smul_top_iff.mp he))
  rw [pow_one] at ha
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨f a + z, trivial, ?_⟩
  rw [smul_add, ← map_smul, ← ha]
  exact (sub_eq_iff_eq_add'.mp hz).symm

private theorem coprime_on_completion (p q : S) (hp : IsCoprime q p) :
    Function.Surjective (fun x : AdicCompletion (Ideal.span {p}) M ↦ q • x) := by
  let N := AdicCompletion (Ideal.span {p}) M
  have : IsAdicComplete (Ideal.span {p}) N :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton p)
  have hd : TauCeti.IsDerivedComplete (Ideal.span {p}) N := .of_isAdicComplete
  obtain ⟨a,b,hab⟩ := hp
  intro x
  obtain ⟨y,hy⟩ := (hd.bijective_one_sub_smul (Ideal.mem_span_singleton_self p)
    (b • (LinearMap.id : N →ₗ[S] N))).surjective x
  change y - p • b • y = x at hy
  refine ⟨a • y, ?_⟩
  change q • a • y = x
  rw [← hy, eq_sub_iff_add_eq, ← mul_smul, ← mul_smul, mul_comm q, mul_comm p, ← add_smul,
    hab, one_smul]

private theorem prime_lattice (H : ComparisonLattice param M) (p : Pr) :
    ComparisonLattice param (ModuleCat.of S (AdicCompletion (Ideal.span {(p.val : S)}) M)) := by
  let r := (p.val : S)
  let N := AdicCompletion (Ideal.span {r}) M
  have hs := weak_pair_completion param M H p
  have hr : IsSMulRegular N param := by
    have hs' : RingTheory.Sequence.IsWeaklyRegular M [param,r] := by
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      refine ⟨H.regular, ?_⟩
      have ht := H.torsion 1 p.val p.property.ne_zero
      rw [pow_one, Submodule.ideal_span_singleton_smul] at ht
      exact ht
    exact hs'.isSMulRegular_adicCompletion
  refine ⟨arithmeticPrime_complete param M H.complete H.regular H.torsion p, hr, ?_⟩
  intro n m hm
  change IsSMulRegular (N ⧸ (I ^ n • ⊤ : Submodule S N)) (m : S)
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => intro x y he; simpa only [Nat.cast_one, one_smul] using he
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha (left_ne_zero_of_mul hm)).mul (hb (right_ne_zero_of_mul hm))
  | prime q hq =>
    by_cases he : q = p.val
    · rw [he]
      exact hs.isSMulRegular_quotient_pow_smul_top n
    have hcop : IsCoprime (q : S) r := ((Nat.coprime_primes hq p.property).mpr he).cast
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro x hx
    obtain ⟨y,hy⟩ := (mem_principal_pow param n _).mp hx
    obtain ⟨z,rfl⟩ := coprime_on_completion M r q hcop y
    apply (mem_principal_pow param n _).mpr
    exact ⟨z, (AdicCompletion.isSMulRegular_of_isCoprime hcop)
      (hy.trans (smul_comm (param ^ n) (q : S) z))⟩

end Lattices

section Products

/-- The single rational-prime completion in (III.4.1.2.9), with differential
induced by the differential of the original complex. -/
@[expose] public def primeComplex (p : Pr) (L : CochainComplex (ModuleCat.{u} S) ℤ) :
    CochainComplex (ModuleCat.{u} S) ℤ where
  X i := ModuleCat.of S (AdicCompletion (Ideal.span {(p.val : S)}) (L.X i))
  d i j := ModuleCat.ofHom
    ((AdicCompletion.map (Ideal.span {(p.val : S)}) (L.d i j).hom).restrictScalars S)
  shape i j hij := by
    rw [L.shape _ _ hij, ModuleCat.hom_zero, map_zero, LinearMap.restrictScalars_zero]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change AdicCompletion.map _ (L.d j k).hom (AdicCompletion.map _ (L.d i j).hom x) = 0
    rw [AdicCompletion.map_comp_apply, ← ModuleCat.hom_comp, L.d_comp_d, ModuleCat.hom_zero,
      map_zero, LinearMap.zero_apply]

/-- Canonical map into one prime completion. -/
@[expose] public def toPrime (p : Pr) (L : CochainComplex (ModuleCat.{u} S) ℤ) :
    L ⟶ primeComplex p L where
  f i := ModuleCat.ofHom (AdicCompletion.of _ _)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact AdicCompletion.map_of _ (L.d i j).hom x

private structure ProductCoordinates (L : CochainComplex (ModuleCat.{u} S) ℤ) where
  e : ∀ i, (arithmeticIntegral L).X i ≃ₗ[S] (∀ p : Pr, (primeComplex p L).X i)
  unit : ∀ i (x : L.X i) p, e i ((arithmeticToIntegral L).f i x) p = (toPrime p L).f i x
  comm : ∀ i j (x : (arithmeticIntegral L).X i) p,
    e j ((arithmeticIntegral L).d i j x) p = (primeComplex p L).d i j (e i x p)

private theorem coordinates_exist (L : CochainComplex (ModuleCat.{u} S) ℤ) :
    Nonempty (ProductCoordinates L) := by
  obtain ⟨e,he,hd⟩ := arithmeticIntegralCoordinates L
  exact ⟨e,he,hd⟩

namespace ProductCoordinates

variable (C : ProductCoordinates L)

private def proj (p : Pr) : arithmeticIntegral L ⟶ primeComplex p L where
  f i := ModuleCat.ofHom ((LinearMap.proj p).comp (C.e i).toLinearMap)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x ↦ (C.comm i j x p).symm

private theorem proj_unit (p : Pr) : arithmeticToIntegral L ≫ C.proj p = toPrime p L := by
  ext i : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ C.unit i x p)

private theorem lift (f : ∀ p : Pr, K ⟶ primeComplex p L) :
    ∃ g : K ⟶ arithmeticIntegral L, ∀ p, g ≫ C.proj p = f p := by
  let a (i : ℤ) : K.X i ⟶ (arithmeticIntegral L).X i :=
    ModuleCat.ofHom ((C.e i).symm.toLinearMap.comp (LinearMap.pi (fun p ↦ ((f p).f i).hom)))
  have ha (i : ℤ) (x : K.X i) (p : Pr) : C.e i (a i x) p = (f p).f i x :=
    congrFun ((C.e i).apply_symm_apply _) p
  have hd (i j : ℤ) : a i ≫ (arithmeticIntegral L).d i j = K.d i j ≫ a j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (C.e j).injective
    funext p
    change C.e j ((arithmeticIntegral L).d i j (a i x)) p = C.e j (a j (K.d i j x)) p
    rw [C.comm, ha, ha]
    exact congrArg (fun m : K.X i ⟶ (primeComplex p L).X j ↦ m x) ((f p).comm i j)
  refine ⟨⟨a,fun i j _ ↦ hd i j⟩, fun p ↦ ?_⟩
  ext i : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ ha i x p)

private theorem split (p : Pr) :
    ∃ g : primeComplex p L ⟶ arithmeticIntegral L, g ≫ C.proj p = 𝟙 _ ∧
      ∀ q, p ≠ q → g ≫ C.proj q = 0 := by
  classical
  let f (q : Pr) : primeComplex p L ⟶ primeComplex q L :=
    if e : p = q then eqToHom (congrArg (fun a ↦ primeComplex a L) e) else 0
  obtain ⟨g,hg⟩ := C.lift f
  refine ⟨g, by rw [hg]; simp only [f, dite_eq_left rfl, eqToHom_refl], fun q hq ↦ ?_⟩
  rw [hg]
  exact dite_eq_right hq

private theorem powers (param : S) (i : ℤ) (x : (arithmeticIntegral L).X i) (n : ℕ)
    (hx : ∀ p, ∃ a, (C.proj p).f i x = param ^ n • a) : ∃ a, x = param ^ n • a := by
  choose y hy using hx
  refine ⟨(C.e i).symm y, (C.e i).injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact funext hy

end ProductCoordinates
end Products

section Closed

variable (param : S) (M : ModuleCat.{u} S)
local notation "Ih" => Ideal.span (Singleton.singleton param)
local notation "Q" => parameterRationalModules S param
local notation "η" => parameterRationalUnit S param

private theorem rational_closed (H : ComparisonLattice param M) (x : (Q).obj M)
    (hx : ∀ n : ℕ, ∃ (a : M) (y : (Q).obj M), x = (η).app M a + param ^ n • y) :
    ∃ a : M, x = (η).app M a := by
  choose a y ha using hx
  have he {m n : ℕ} (hmn : m ≤ n) : a m ≡ a n [SMOD (Ih ^ m • ⊤ : Submodule S M)] := by
    rw [SModEq.sub_mem, mem_principal_pow]
    apply rational_saturated param M m (H.torsion m)
    refine ⟨param ^ (n-m) • y n - y m, ?_⟩
    rw [map_sub, smul_sub, ← mul_smul, ← pow_add, Nat.add_sub_of_le hmn]
    exact sub_eq_sub_iff_add_eq_add.mpr ((ha m).symm.trans ((ha n).trans (add_comm _ _)))
  obtain ⟨b,hb⟩ := IsPrecomplete.prec H.complete.toIsPrecomplete he
  have := rational_complete param M
  refine ⟨b, (IsHausdorff.eq_iff_smodEq (I := Ih)).mpr fun n ↦ ?_⟩
  obtain ⟨z,hz⟩ := (mem_principal_pow param n _).mp (SModEq.sub_mem.mp (hb n))
  rw [SModEq.sub_mem, mem_principal_pow]
  refine ⟨(η).app M z + y n, ?_⟩
  rw [smul_add, ← map_smul, ← hz, map_sub, ha n, add_sub_right_comm]

private theorem rational_injective (H : ComparisonLattice param M) :
    Function.Injective ((η).app M) := by
  have := H.complete
  intro x y hxy
  apply (IsHausdorff.eq_iff_smodEq (I := Ih) (M := M)).mpr
  intro n
  rw [SModEq.sub_mem, mem_principal_pow]
  exact rational_saturated param M n (H.torsion n) _
    ⟨0, by rw [map_sub, hxy, sub_self, smul_zero]⟩

variable (C : ProductCoordinates L)
local notation "P" => arithmeticIntegral L

private theorem product_regular (i : ℤ)
    (hi : ∀ p : Pr, ComparisonLattice param ((primeComplex p L).X i)) :
    IsSMulRegular ((P).X i) param := by
  obtain ⟨D⟩ := coordinates_exist L
  exact ((D.e i).isSMulRegular_congr param).mpr (IsSMulRegular.pi fun p ↦ (hi p).regular)

private theorem proj_natural (p : Pr) (i : ℤ) (x : (P).X i) :
    (Q).map ((C.proj p).f i) ((η).app ((P).X i) x) =
      (η).app ((primeComplex p L).X i) ((C.proj p).f i x) :=
  congrArg (fun f : (P).X i ⟶ (Q).obj ((primeComplex p L).X i) ↦ f x)
    ((η).naturality ((C.proj p).f i)).symm

private theorem rational_product_ext (i : ℤ)
    (hi : ∀ p : Pr, ComparisonLattice param ((primeComplex p L).X i))
    (x y : (Q).obj ((P).X i))
    (hxy : ∀ p : Pr, (Q).map ((C.proj p).f i) x = (Q).map ((C.proj p).f i) y) : x = y := by
  let A := (P).X i
  have := rational_complete param A
  apply (IsHausdorff.eq_iff_smodEq (I := Ih)).mpr
  intro n
  obtain ⟨t,a,z,ha⟩ := rational_clear param A (x-y) n
  have hd (p : Pr) : ∃ b, (C.proj p).f i a = param ^ n • b := by
    apply rational_saturated param _ n ((hi p).torsion n)
    let g := (Q).map ((C.proj p).f i)
    have hh := congrArg g.hom ha
    have hp : g x = g y := hxy p
    rw [map_sub, map_smul, map_sub, hp, sub_self, smul_zero, zero_sub, map_smul] at hh
    refine ⟨-g z, ?_⟩
    rw [smul_neg, ← proj_natural param C p i a]
    exact neg_eq_iff_eq_neg.mp hh
  obtain ⟨b,hb⟩ := C.powers param i a n hd
  obtain ⟨w,hw⟩ := (rational_bijective param A t).surjective (z + (η).app A b)
  rw [SModEq.sub_mem, mem_principal_pow]
  refine ⟨w,(rational_bijective param A t).injective ?_⟩
  change (t : S) • (x-y) = (t : S) • param ^ n • w
  rw [smul_comm, show (t : S) • w = _ from hw, smul_add, ← map_smul, ← hb]
  exact sub_eq_iff_eq_add.mp ha

end Closed

section RestrictedProduct

private def post {j : ℤ} (K : CochainComplex (ModuleCat.{u} S) ℤ) (f : V ⟶ W) :
    Cochain K V j →ₗ[S] Cochain K W j where
  toFun z := z.comp (Cochain.ofHom f) (add_zero _)
  map_add' _ _ := Cochain.add_comp ..
  map_smul' _ _ := Cochain.smul_comp ..

private theorem post_comp {j : ℤ} (x : Cochain K L j) (f : L ⟶ V) (g : V ⟶ W) :
    post K g (post K f x) = post K (f ≫ g) x := by
  simp only [post, LinearMap.coe_mk, AddHom.coe_mk, Cochain.ofHom_comp,
    Cochain.comp_assoc_of_second_is_zero_cochain]

private theorem post_delta (x : Cochain K V (-1)) (f : V ⟶ W) :
    post K f (δ (-1) 0 x) = δ (-1) 0 (post K f x) := by
  simp only [post, LinearMap.coe_mk, AddHom.coe_mk, δ_comp_zero_cochain x _ 0 (by decide),
    δ_ofHom, Cochain.comp_zero, zero_add]

variable (param : S) (C : ProductCoordinates L)
local notation "QZ" => Functor.mapHomologicalComplex (parameterRationalModules S param) (ComplexShape.up ℤ)
local notation "P" => arithmeticIntegral L

private theorem prime_assemble
    (hp : ∀ i (p : Pr), ComparisonLattice param ((primeComplex p L).X i))
    (w : ∀ p : Pr, Cochain K ((QZ).obj (primeComplex p L)) (-1)) :
    ∃ z : Cochain K ((QZ).obj (P)) (-1), ∀ p : Pr,
      post K ((QZ).map (C.proj p)) (param • z) = param ^ (p.val - 1) • w p := by
  classical
  choose g hg hx using C.split
  let f (n : ℕ) : Cochain K ((QZ).obj (P)) (-1) :=
    if hn : (n+2).Prime then param ^ n • post K ((QZ).map (g ⟨n+2,hn⟩)) (w ⟨n+2,hn⟩) else 0
  have hf (n : ℕ) : ∃ x, f n = param ^ n • x := by
    dsimp only [f]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0,(smul_zero _).symm⟩
  have := cochain_complete (X := K) (Y := (QZ).obj (P)) param
    (fun i ↦ rational_complete param _) (fun i ↦ rational_regular param _ (product_regular param i (hp i))) (-1)
  obtain ⟨z,hz⟩ := sum_powers param f hf
  refine ⟨z, fun p ↦ ?_⟩
  let π := post (j := -1) K ((QZ).map (C.proj p))
  have htwo := p.property.two_le
  have hmain : π (f (p.val - 2)) = param ^ (p.val - 2) • w p := by
    obtain ⟨k,hk⟩ : ∃ k, p.val = k + 2 := ⟨p.val - 2, by omega⟩
    obtain ⟨m,hm⟩ := p
    dsimp only at hk
    subst m
    dsimp only [f]
    rw [Nat.add_sub_cancel]
    rw [dite_eq_left hm, map_smul]
    dsimp only [π]
    rw [post_comp, ← Functor.map_comp, hg, CategoryTheory.Functor.map_id]
    exact congrArg (fun u ↦ param ^ k • u) (Cochain.comp_id (w ⟨k+2,hm⟩))
  have hzero (k : ℕ) (hk : k ≠ p.val - 2) : π (f k) = 0 := by
    dsimp only [π,f]
    split
    · next hpk =>
      have hne : (⟨k+2,hpk⟩ : Pr) ≠ p := fun he ↦ hk (by rw [← he]; exact (Nat.add_sub_cancel _ _).symm)
      rw [map_smul, post_comp, ← Functor.map_comp, hx _ _ hne, Functor.map_zero]
      simp only [post, LinearMap.coe_mk, AddHom.coe_mk, Cochain.ofHom_zero, Cochain.comp_zero,
        smul_zero]
    · exact map_zero _
  have := cochain_complete (X := K) (Y := (QZ).obj (primeComplex p L)) param
    (fun i ↦ rational_complete param _) (fun i ↦ rational_regular param _ (hp i p).regular) (-1)
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {param})).mpr
  intro n
  obtain ⟨v,hv⟩ := hz (n+p.val)
  change π (param • z) ≡ _ [SMOD _]
  rw [hv, map_smul, map_add, map_sum, Finset.sum_eq_single_of_mem (p.val-2)
    (Finset.mem_range.mpr (by omega)) (fun k _ hk ↦ hzero k hk),
    hmain, smul_add, ← mul_smul, ← pow_succ', show p.val-2+1 = p.val-1 by omega,
    SModEq.sub_mem, add_sub_cancel_left, mem_principal_pow, map_smul, pow_add, mul_smul]
  exact ⟨_,smul_comm _ _ _⟩

end RestrictedProduct

section IntegralLift

variable (param : S)
local notation "Q" => parameterRationalModules S param
local notation "η" => parameterRationalUnit S param
local notation "QZ" => Functor.mapHomologicalComplex (parameterRationalModules S param) (ComplexShape.up ℤ)

private theorem rational_naturality (f : V ⟶ W) :
    comparisonUnit (Q) (η) V ≫ (QZ).map f = f ≫ comparisonUnit (Q) (η) W := by
  ext i : 1
  exact ((η).naturality (f.f i)).symm

private theorem post_hom (f : K ⟶ V) (g : V ⟶ W) :
    post K g (Cochain.ofHom f) = Cochain.ofHom (f ≫ g) :=
  (Cochain.ofHom_comp f g).symm

private theorem cochain_factor (e : V ⟶ W) (he : ∀ j, Function.Injective (e.f j))
    (f : K ⟶ W) (hf : ∀ i (x : K.X i), ∃ y, f.f i x = e.f i y) :
    ∃ g : K ⟶ V, g ≫ e = f := by
  choose a ha using hf
  let b (i : ℤ) : K.X i →ₗ[S] V.X i :=
    { toFun := a i
      map_add' := fun x y ↦ he i (by rw [map_add, ← ha, ← ha, ← ha, map_add])
      map_smul' := fun c x ↦ he i (by rw [map_smul, ← ha, ← ha, map_smul]; rfl) }
  let g (i : ℤ) : K.X i ⟶ V.X i := ModuleCat.ofHom (b i)
  have hg (i : ℤ) : g i ≫ e.f i = f.f i :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ (ha i x).symm)
  refine ⟨⟨g, ?_⟩, HomologicalComplex.Hom.ext (funext hg)⟩
  intro i j _
  have : Mono (e.f j) := (ModuleCat.mono_iff_injective _).mpr (he j)
  apply (cancel_mono (e.f j)).mp
  rw [Category.assoc, ← e.comm, ← Category.assoc, hg, Category.assoc, hg, f.comm]

private theorem cochain_integral (H : ∀ i, ComparisonLattice param (V.X i))
    (x : K ⟶ (QZ).obj V) (w : Cochain K ((QZ).obj V) (-1))
    (ha : ∀ n : ℕ, ∃ (u : Cochain K V 0) (v : Cochain K ((QZ).obj V) 0),
      δ (-1) 0 w + Cochain.ofHom x =
        post K (comparisonUnit (Q) (η) V) u + param ^ n • v) :
    ∃ g : K ⟶ V, δ (-1) 0 w + Cochain.ofHom x =
      Cochain.ofHom (g ≫ comparisonUnit (Q) (η) V) := by
  let u := comparisonUnit (Q) (η) V
  have hex : ∃ f : K ⟶ (QZ).obj V, δ (-1) 0 w + Cochain.ofHom x = Cochain.ofHom f := by
    rw [δ_neg_one_cochain, ← Cochain.ofHom_add]
    exact ⟨_, rfl⟩
  obtain ⟨f,hf⟩ := hex
  have hpt (i : ℤ) (z : K.X i) : ∃ y, f.f i z = u.f i y := by
    apply rational_closed param _ (H i)
    intro n
    obtain ⟨a,b,hab⟩ := ha n
    rw [hf] at hab
    refine ⟨a.v i i (add_zero i) z,b.v i i (add_zero i) z,?_⟩
    have he := Cochain.congr_v hab i i (add_zero i)
    simp only [Cochain.ofHom_v, Cochain.add_v, Cochain.smul_v, post, LinearMap.coe_mk,
      AddHom.coe_mk, Cochain.comp_zero_cochain_v] at he
    exact congrArg (fun k : K.X i ⟶ ((QZ).obj V).X i ↦ k z) he
  obtain ⟨g,hg⟩ := cochain_factor u (fun i ↦ rational_injective param _ (H i)) f hpt
  exact ⟨g,hf.trans (congrArg Cochain.ofHom hg.symm)⟩

/-- Paper: Complete (III.4.1.2.6), p. 306. At a single prime the restricted
rational map admits integral approximations in each degree, uniformly to a
precision growing with the level and with the prime. No compatibility of
these approximations is required. -/
@[expose] public def PrimeEstimate (p : Pr) {s : ℕ → S}
    (P : WeightTower s (primeComplex p K)) (T : WeightTower s (primeComplex p L))
    (x : K ⟶ (QZ).obj L) : Prop :=
  ∃ A : primeComplex p K ⟶ (QZ).obj (primeComplex p L),
    toPrime p K ≫ A = x ≫ (QZ).map (toPrime p L) ∧
    ∀ a, WeightApproximation P T (Q) (η) param a (max (a+1) (p.val-1)) A

private theorem prime_lift (p : Pr) {s : ℕ → S}
    (P : WeightTower s (primeComplex p K)) (T : WeightTower s (primeComplex p L))
    (x : K ⟶ (QZ).obj L) (H : ∀ i, ComparisonLattice param ((primeComplex p L).X i))
    (hs : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ param ∣ s a - m)
    (he : PrimeEstimate param p P T x) :
    ∃ (w : Cochain K ((QZ).obj (primeComplex p L)) (-1)) (y : K ⟶ primeComplex p L),
      δ (-1) 0 (param ^ (p.val - 1) • w) + Cochain.ofHom (x ≫ (QZ).map (toPrime p L)) =
        Cochain.ofHom (y ≫ comparisonUnit (Q) (η) (primeComplex p L)) := by
  have := parameterRational_linear param
  obtain ⟨A,hA,ha⟩ := he
  have hl := weight_recursion P T (Q) (η) param (p.val-1) (fun i ↦ max (i+1) (p.val-1))
    (fun i ↦ le_trans (Nat.le_succ i) (le_max_left _ _)) (fun i ↦ le_max_right _ _) A ha
    (fun a i ↦ rational_factor param _ (s a) (hs a)) (fun i ↦ rational_complete param _)
    (fun i ↦ rational_regular param _ (H i).regular)
  obtain ⟨w,hw⟩ := hl
  obtain ⟨g,hg⟩ := cochain_integral param H A _ hw
  let k := toPrime p K
  refine ⟨(Cochain.ofHom k).comp w (zero_add _), k ≫ g, ?_⟩
  rw [← hA, Category.assoc, Cochain.ofHom_comp k (g ≫ comparisonUnit (Q) (η) _), ← Cochain.comp_smul,
    δ_zero_cochain_comp _ _ 0 (by decide), δ_ofHom, Cochain.zero_comp, smul_zero, add_zero]
  change _ + Cochain.ofHom (k ≫ A) = _
  rw [Cochain.ofHom_comp k A, ← Cochain.comp_add, hg]

end IntegralLift

section Glue

variable (param : S)
local notation "Q" => parameterRationalModules S param
local notation "η" => parameterRationalUnit S param
local notation "QZ" => Functor.mapHomologicalComplex (parameterRationalModules S param) (ComplexShape.up ℤ)
local notation "U" => comparisonUnit (parameterRationalModules S param) (parameterRationalUnit S param)
local notation "P" => arithmeticIntegral L

private theorem cochain_product_ext (C : ProductCoordinates L)
    (hi : ∀ i (p : Pr), ComparisonLattice param ((primeComplex p L).X i))
    (x y : Cochain K ((QZ).obj (P)) 0)
    (hxy : ∀ p, post K ((QZ).map (C.proj p)) x = post K ((QZ).map (C.proj p)) y) : x = y := by
  apply Cochain.ext₀
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply rational_product_ext param C i (hi i)
  intro p
  have he := Cochain.congr_v (hxy p) i i (add_zero i)
  simp only [post, LinearMap.coe_mk, AddHom.coe_mk, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v] at he
  exact congrArg (fun f : K.X i ⟶ ((QZ).obj (primeComplex p L)).X i ↦ f z) he

private theorem prime_overlap
    (hi : ∀ i (p : Pr), ComparisonLattice param ((primeComplex p L).X i))
    (x : K ⟶ (QZ).obj L)
    (he : ∀ p : Pr, ∃ (w : Cochain K ((QZ).obj (primeComplex p L)) (-1))
        (y : K ⟶ primeComplex p L),
      δ (-1) 0 (param ^ (p.val - 1) • w) + Cochain.ofHom (x ≫ (QZ).map (toPrime p L)) =
        Cochain.ofHom (y ≫ U (primeComplex p L))) :
    ∃ (z : Cochain K ((QZ).obj (P)) (-1)) (g : K ⟶ (P)),
      δ (-1) 0 (param • z) + Cochain.ofHom (x ≫ (QZ).map (arithmeticToIntegral L)) =
        Cochain.ofHom (g ≫ U (P)) := by
  obtain ⟨C⟩ := coordinates_exist L
  choose w y hw using he
  obtain ⟨z,hz⟩ := prime_assemble param C hi w
  obtain ⟨g,hg⟩ := C.lift y
  refine ⟨z,g,cochain_product_ext param C hi _ _ (fun p ↦ ?_)⟩
  rw [map_add, post_delta, hz, post_hom, post_hom, Category.assoc, ← Functor.map_comp,
    C.proj_unit, hw, Category.assoc, rational_naturality, ← Category.assoc, hg]

variable {B : Type u} [CommRing B] (q : S →+* B)
local notation "E" => ModuleCat.extendScalars q
local notation "EZ" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q)
  (ComplexShape.up ℤ)

private theorem fibre_kills {M N : ModuleCat.{u} S}
    (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {param}) (f : M ⟶ N) :
    (E).map (param • f) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (fibre_unit_exact q param hs hk M).2 x
  have hn : (E).map (param • f) ((fibreAdjUnit q).app M a) =
      (fibreAdjUnit q).app N (param • f a) :=
    congrArg (fun m : M ⟶ (ModuleCat.restrictScalars q).obj ((E).obj N) ↦ m a)
      ((fibreAdjUnit q).naturality (param • f)).symm
  exact hn.trans ((fibre_unit_exact q param hs hk N).1 _ |>.mpr ⟨f a,rfl⟩)

private theorem fibre_injective (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {param})
    (hi : ∀ i (p : Pr), ComparisonLattice param ((primeComplex p L).X i)) (i : ℤ) :
    Function.Injective ((E).map ((U (P)).f i)) := by
  obtain ⟨C⟩ := coordinates_exist L
  let A := (P).X i
  let u : A ⟶ (Q).obj A := (U (P)).f i
  apply (injective_iff_map_eq_zero ((E).map u).hom).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := (fibre_unit_exact q param hs hk A).2 x
  have hn : (fibreAdjUnit q).app ((Q).obj A) (u a) = 0 := by
    have he : (fibreAdjUnit q).app ((Q).obj A) (u a) =
        (E).map u ((fibreAdjUnit q).app A a) :=
      congrArg (fun m : A ⟶ (ModuleCat.restrictScalars q).obj ((E).obj ((Q).obj A)) ↦ m a)
        ((fibreAdjUnit q).naturality u)
    exact he.trans hx
  obtain ⟨b,hb⟩ := ((fibre_unit_exact q param hs hk ((Q).obj A)).1 _).mp hn
  have hd (p : Pr) : ∃ y, (C.proj p).f i a = param ^ 1 • y := by
    apply rational_saturated param _ 1 ((hi i p).torsion 1)
    refine ⟨(Q).map ((C.proj p).f i) b, ?_⟩
    rw [pow_one, ← map_smul, ← proj_natural param C p i a]
    exact congrArg ((Q).map ((C.proj p).f i)) hb.symm
  obtain ⟨c,hc⟩ := C.powers param i a 1 hd
  rw [pow_one] at hc
  exact ((fibre_unit_exact q param hs hk A).1 _).mpr ⟨c,hc.symm⟩

private theorem fibre_comparison (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {param})
    (hi : ∀ i (p : Pr), ComparisonLattice param ((primeComplex p L).X i))
    (x : K ⟶ (QZ).obj L) (z : Cochain K ((QZ).obj (P)) (-1)) (g : K ⟶ (P))
    (hz : δ (-1) 0 (param • z) + Cochain.ofHom (x ≫ (QZ).map (arithmeticToIntegral L)) =
        Cochain.ofHom (g ≫ U (P)))
    (α : (EZ).obj K ⟶ (EZ).obj L) (hx : (EZ).map x = α ≫ (EZ).map (U L)) :
    (EZ).map g = α ≫ (EZ).map (arithmeticToIntegral L) := by
  let D := ModuleCat.extendScalars.{u,u,u} q
  let : D.Additive := (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  let F := D.mapHomologicalComplex (ComplexShape.up ℤ)
  have hcomm : F.map (g ≫ U (P)) = F.map (x ≫ (QZ).map (arithmeticToIntegral L)) := by
    rw [δ_smul] at hz
    ext i : 1
    have he := Cochain.congr_v hz i i (add_zero i)
    rw [Cochain.add_v, Cochain.smul_v, Cochain.ofHom_v, Cochain.ofHom_v] at he
    rw [Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f,
      ← he, Functor.map_add, fibre_kills param q hs hk, zero_add]
  have hmono : Mono (F.map (U (P))) := by
    have (i : ℤ) : Mono ((F.map (U (P))).f i) :=
      (ModuleCat.mono_iff_injective _).mpr (fibre_injective param q hs hk hi i)
    exact HomologicalComplex.mono_of_mono_f _ this
  apply (cancel_mono (F.map (U (P)))).mp
  change F.map g ≫ F.map (U (P)) = (α ≫ F.map (arithmeticToIntegral L)) ≫ F.map (U (P))
  rw [← Functor.map_comp, hcomm, Functor.map_comp, hx, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, rational_naturality]

/-- Paper: Complete (III.4.1.2.7–9), p. 307. Local weight projections and
graded approximations suffice for compatible actual maps into the arithmetic
cocone. At precision `n` only primes `p ≤ n` can contribute to its homotopy. -/
public theorem finite_of_prime_estimates
    (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {param})
    (H : ∀ i, ComparisonLattice param (L.X i))
    (α : (EZ).obj K ⟶ (EZ).obj L) (x : K ⟶ arithmeticRational param L)
    (hx : (EZ).map x = α ≫ (EZ).map (arithmeticToRational param L))
    (s : Pr → ℕ → S) (hf : ∀ p a, ∃ m : ℕ, m ≠ 0 ∧ param ∣ s p a - m)
    (he : ∀ p, ∃ (A : WeightTower (s p) (primeComplex p K))
        (D : WeightTower (s p) (primeComplex p L)), PrimeEstimate param p A D x) :
    let J := Ideal.span {param}
    let W := arithmeticCocone param L
    ∃ a : ∀ n : ℕ, K ⟶ powQuotientComplex J n W,
      (∀ m n (hmn : m ≤ n), a n ≫ powQuotientComplexTransition J hmn W = a m) ∧
      (∀ n, a n ≫ powQuotientComplexMap J n (arithmeticCoconeRationalProjection param L) =
        x ≫ powQuotientComplexUnit J n (arithmeticRational param L)) ∧
      ((EZ).map (a 1) = α ≫ (EZ).map (arithmeticCoconeUnit param L ≫ powQuotientComplexUnit J 1 W)) := by
  have hi (i : ℤ) (p : Pr) : ComparisonLattice param ((primeComplex p L).X i) :=
    prime_lattice param _ (H i) p
  choose A D hD using he
  obtain ⟨z,g,hz⟩ := prime_overlap param hi x (fun p ↦
    prime_lift param p (A p) (D p) x (fun i ↦ hi i p) (hf p) (hD p))
  have hg := fibre_comparison param q hs hk hi x z g hz α hx
  let F := ModuleCat.extendScalars.{u,u,u} q
  let : F.Additive := (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  exact finite_of_overlap F param L α x g (param • z) hz hx hg fun i j e ↦
    fibre_kills param q hs hk (z.v i j e)

end Glue

section Numerators

variable {A B D : ModuleCat.{u} S}
variable {param : S} {n : ℕ}
local notation "Q" => parameterRationalModules S param
local notation "η" => parameterRationalUnit S param
local notation "Ih" => Ideal.span (Singleton.singleton param)

private theorem hom_div {s : S} (hs : IsSMulRegular B s) (f : A ⟶ B)
    (hf : ∀ x : A, ∃ y : B, f x = s • y) : ∃ g : A ⟶ B, f = s • g := by
  choose b hb using hf
  let g : A →ₗ[S] B :=
    { toFun := b
      map_add' := fun x y ↦ hs (by
        change s • b (x+y) = s • (b x + b y)
        rw [smul_add, ← hb, ← hb, ← hb, map_add])
      map_smul' := fun r x ↦ hs (by
        change s • b (r • x) = s • r • b x
        rw [smul_comm s r, ← hb, ← hb, map_smul]) }
  exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (LinearMap.ext hb)⟩

private theorem hom_smod (reg : IsSMulRegular B param) (f g : A ⟶ B) :
    f ≡ g [SMOD (Ih ^ n • ⊤ : Submodule S (A ⟶ B))] ↔
    ∀ x : A, f x ≡ g x [SMOD (Ih ^ n • ⊤ : Submodule S B)] := by
  simp only [SModEq.sub_mem, mem_principal_pow]
  constructor
  · rintro ⟨b, hb⟩ x
    exact ⟨b x, congrArg (fun a : A ⟶ B ↦ a x) hb⟩
  · exact hom_div (reg.pow n) (f-g)

private theorem hom_complete (A : ModuleCat.{u} S) (hc : IsAdicComplete Ih B)
    (reg : IsSMulRegular B param) : IsAdicComplete Ih (A ⟶ B) where
  toIsHausdorff := ⟨fun f hf ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact IsHausdorff.haus hc.toIsHausdorff (f x) fun k ↦
      (hom_smod reg f 0).mp (hf k) x⟩
  toIsPrecomplete := ⟨fun f hf ↦ by
    have := hc
    let a (k : ℕ) : A →ₗ[S] B ⧸ (Ih ^ k • ⊤ : Submodule S B) :=
      (Submodule.mkQ _).comp (f k).hom
    have ha {m k : ℕ} (hm : m ≤ k) : Submodule.factorPow Ih B hm ∘ₗ a k = a m := by
      apply LinearMap.ext
      intro x
      exact ((hom_smod reg _ _).mp (hf hm) x).symm
    refine ⟨ModuleCat.ofHom (IsAdicComplete.lift Ih a ha), fun k ↦ (hom_smod reg _ _).mpr ?_⟩
    intro x
    exact (IsAdicComplete.mk_lift Ih ha k x).symm⟩

/-- Approximation by an integral numerator with a positive integer denominator.
The error is taken in the parameter-completed rational target. -/
@[expose] public def HasNumerator (param : S) (n : ℕ) (x : A ⟶ (parameterRationalModules S param).obj B)
    (m : ℕ) (f : A ⟶ B) : Prop :=
  (m : S) • x ≡ f ≫ (parameterRationalUnit S param).app B
    [SMOD ((Ideal.span {param}) ^ n • ⊤ : Submodule S (A ⟶ (parameterRationalModules S param).obj B))]

private theorem num_lower {l m : ℕ} {x : A ⟶ (Q).obj B} {f : A ⟶ B}
    (hf : HasNumerator param n x m f) (hle : l ≤ n) : HasNumerator param l x m f :=
  hf.mono (Submodule.pow_smul_top_le _ _ hle)

private theorem num_pre {m : ℕ} {x : A ⟶ (Q).obj B} {f : A ⟶ B}
    (hf : HasNumerator param n x m f) (g : D ⟶ A) : HasNumerator param n (g ≫ x) m (g ≫ f) := by
  rw [HasNumerator, SModEq.sub_mem, mem_principal_pow] at hf ⊢
  obtain ⟨y,hy⟩ := hf
  exact ⟨g ≫ y, by rw [Category.assoc, ← Linear.comp_smul, ← Linear.comp_smul,
    ← Preadditive.comp_sub, hy]⟩

private theorem num_post {m : ℕ} {x : A ⟶ (Q).obj B} {f : A ⟶ B}
    (hf : HasNumerator param n x m f) (g : B ⟶ D) :
    HasNumerator param n (x ≫ (Q).map g) m (f ≫ g) := by
  rw [HasNumerator, SModEq.sub_mem, mem_principal_pow] at hf ⊢
  obtain ⟨y,hy⟩ := hf
  refine ⟨y ≫ (Q).map g, ?_⟩
  rw [← Linear.smul_comp, ← Linear.smul_comp, Category.assoc, ← Functor.id_map g,
    NatTrans.naturality, Functor.id_map, ← Category.assoc, ← Preadditive.sub_comp, hy]

variable (param) in
private theorem nat_bijective (A B : ModuleCat.{u} S) {m : ℕ} (hm : m ≠ 0) :
    Function.Bijective (fun f : A ⟶ (Q).obj B ↦ (m : S) • f) := by
  have hb := rational_bijective param B
    (⟨(m : S), Submonoid.mem_map.mpr ⟨m, mem_nonZeroDivisors_iff_ne_zero.mpr hm,rfl⟩⟩)
  constructor
  · intro f g e
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      hb.injective (congrArg (fun a : A ⟶ (Q).obj B ↦ a x) e)
  · intro f
    obtain ⟨g,hg⟩ := hom_div (s := (m : S)) hb.injective f fun x ↦
      (hb.surjective (f x)).imp fun _ hy ↦ hy.symm
    exact ⟨g,hg.symm⟩

private theorem num_unique {x y : A ⟶ (Q).obj B}
    {m : ℕ} (hm : m ≠ 0) {f : A ⟶ B} (hx : HasNumerator param n x m f)
    (hy : HasNumerator param n y m f) :
    x ≡ y [SMOD (Ih ^ n • ⊤ : Submodule S (A ⟶ (Q).obj B))] := by
  have ht := (SModEq.trans hx (SModEq.symm hy))
  rw [SModEq.sub_mem, mem_principal_pow, ← smul_sub] at ht
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,hv⟩ := (nat_bijective param A B hm).surjective u
  rw [SModEq.sub_mem, mem_principal_pow]
  refine ⟨v,(nat_bijective param A B hm).injective ?_⟩
  change (m : S) • (x - y) = (m : S) • param ^ n • v
  rw [hu, smul_comm, show (m : S) • v = u from hv]

private theorem num_cross (H : ComparisonLattice param B) {x : A ⟶ (Q).obj B} {m l : ℕ}
    {f g : A ⟶ B} (hf : HasNumerator param n x m f) (hg : HasNumerator param n x l g) :
    (l : S) • f ≡ (m : S) • g [SMOD (Ih ^ n • ⊤ : Submodule S (A ⟶ B))] := by
  have hc := (SModEq.symm hf).smul (l : S)
  rw [smul_comm (l : S) (m : S)] at hc
  have hd := hc.trans (SModEq.smul hg (m : S))
  rw [SModEq.sub_mem, mem_principal_pow, ← Linear.smul_comp, ← Linear.smul_comp,
    ← Preadditive.sub_comp] at hd
  obtain ⟨u,hu⟩ := hd
  rw [SModEq.sub_mem, mem_principal_pow]
  apply hom_div (H.regular.pow n)
  intro z
  apply rational_saturated param B n (H.torsion n)
  exact ⟨u z, congrArg (fun f : A ⟶ (Q).obj B ↦ f z) hu⟩

private theorem num_transport {x : A ⟶ (Q).obj B} {m l : ℕ} {f g : A ⟶ B} (hm : m ≠ 0)
    (hf : HasNumerator param n x m f)
    (hc : (l : S) • f ≡ (m : S) • g [SMOD (Ih ^ n • ⊤ : Submodule S (A ⟶ B))]) :
    HasNumerator param n x l g := by
  have hg : HasNumerator param n ((l : S) • x) m ((m : S) • g) := by
    have he := SModEq.smul hf (l : S)
    rw [smul_comm (l : S) (m : S), ← Linear.smul_comp] at he
    apply he.trans
    rw [SModEq.sub_mem, mem_principal_pow] at hc ⊢
    obtain ⟨y,hy⟩ := hc
    rw [← Preadditive.sub_comp, hy, Linear.smul_comp]
    exact ⟨_,rfl⟩
  have hg' : HasNumerator param n (g ≫ (η).app B) m ((m : S) • g) := by
    rw [HasNumerator, Linear.smul_comp]
  exact num_unique hm hg hg'

variable (p : Pr)
local notation "Jp" => Ideal.span (Singleton.singleton (p.val : S))
local notation "Cp" => fun N : ModuleCat S ↦ ModuleCat.of S (AdicCompletion
  (Ideal.span (Singleton.singleton (p.val : S))) N)

private def onPrime {A B : ModuleCat.{u} S} (f : A ⟶ B) :
    (Cp) A ⟶ (Cp) B :=
  ModuleCat.ofHom ((AdicCompletion.map Jp f.hom).restrictScalars S)

private theorem prime_cross (H : ComparisonLattice param B)
    {x : A ⟶ (Q).obj B} {m l : ℕ} {f g : A ⟶ B}
    (hf : HasNumerator param n x m f) (hg : HasNumerator param n x l g) :
    (l : S) • onPrime p f ≡ (m : S) • onPrime p g
      [SMOD (Ih ^ n • ⊤ : Submodule S ((Cp) A ⟶ (Cp) B))] := by
  have he := num_cross H hf hg
  rw [SModEq.sub_mem, mem_principal_pow] at he ⊢
  obtain ⟨a,ha⟩ := he
  have hd := congrArg (fun z : A ⟶ B ↦ AdicCompletion.map Jp z.hom) ha
  simp only [ModuleCat.hom_sub, ModuleCat.hom_smul, map_sub, map_smul] at hd
  refine ⟨onPrime p a,ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  exact LinearMap.congr_fun hd x

private theorem extend_numerators (H : ComparisonLattice param B) (x : A ⟶ (Q).obj B)
    (hn : ∀ k : ℕ, ∃ (m : ℕ) (f : A ⟶ B), m ≠ 0 ∧ HasNumerator param k x m f) :
    ∃ y : (Cp) A ⟶ (Q).obj ((Cp) B), ∀ (k m : ℕ) (f : A ⟶ B),
      m ≠ 0 → HasNumerator param k x m f → HasNumerator param k y m (onPrime p f) := by
  choose m f hm hf using hn
  have H' := prime_lattice param B H p
  have := hom_complete ((Cp) A) (rational_complete param ((Cp) B))
    (rational_regular param _ H'.regular)
  choose u hu using fun k ↦ (nat_bijective param ((Cp) A) ((Cp) B) (hm k)).surjective
    (onPrime p (f k) ≫ (η).app ((Cp) B))
  have hu' (k : ℕ) : HasNumerator param k (u k) (m k) (onPrime p (f k)) := by
    rw [HasNumerator, show (m k : S) • u k = _ from hu k]
  have haux {k j l : ℕ} (hkj : k ≤ j) {g : A ⟶ B} (hg : HasNumerator param k x l g) :
      HasNumerator param k (u j) l (onPrime p g) :=
    num_transport (hm j) (num_lower (hu' j) hkj) (prime_cross p H (num_lower (hf j) hkj) hg)
  have hc {k j : ℕ} (hle : k ≤ j) : u k ≡ u j
      [SMOD (Ih ^ k • ⊤ : Submodule S ((Cp) A ⟶ (Q).obj ((Cp) B)))] :=
    num_unique (hm k) (hu' k) (haux hle (hf k))
  obtain ⟨y,hy⟩ := IsPrecomplete.prec this.toIsPrecomplete hc
  refine ⟨y, fun k l g _ hg ↦ ?_⟩
  exact (SModEq.smul (hy k).symm (l : S)).trans (haux le_rfl hg)

private theorem num_ext (hr : IsSMulRegular B param) {x y : A ⟶ (Q).obj B}
    (he : ∀ k, ∃ m : ℕ, m ≠ 0 ∧ ∃ f : A ⟶ B,
      HasNumerator param k x m f ∧ HasNumerator param k y m f) : x = y := by
  have := hom_complete A (rational_complete param B) (rational_regular param B hr)
  apply (IsHausdorff.eq_iff_smodEq (I := Ih)).mpr
  intro k
  obtain ⟨m, hm, f, hx, hy⟩ := he k
  exact num_unique hm hx hy

private theorem num_unit {x : A ⟶ (Q).obj B} {y : (Cp) A ⟶ (Q).obj ((Cp) B)}
    {m : ℕ} {f : A ⟶ B} (hx : HasNumerator param n x m f)
    (hy : HasNumerator param n y m (onPrime p f)) :
    ∃ g, HasNumerator param n (ModuleCat.ofHom (AdicCompletion.of Jp A) ≫ y) m g ∧
      HasNumerator param n (x ≫ (Q).map (ModuleCat.ofHom (AdicCompletion.of Jp B))) m g := by
  have he : ModuleCat.ofHom (AdicCompletion.of Jp A) ≫ onPrime p f =
      f ≫ ModuleCat.ofHom (AdicCompletion.of Jp B) := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x ↦ AdicCompletion.map_of _ f.hom x
  refine ⟨_,num_pre hy (ModuleCat.ofHom (AdicCompletion.of Jp A)),?_⟩
  rw [he]
  exact num_post hx _

private theorem onPrime_comp (f : A ⟶ B) (g : B ⟶ D) :
    onPrime p (f ≫ g) = onPrime p f ≫ onPrime p g := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x ↦ (AdicCompletion.map_comp_apply Jp f.hom g.hom x).symm

local notation "QZ" => Functor.mapHomologicalComplex (parameterRationalModules S param) (ComplexShape.up ℤ)

private theorem extend_map (H : ∀ i, ComparisonLattice param (L.X i))
    (x : K ⟶ (QZ).obj L)
    (hn : ∀ i k, ∃ (m : ℕ) (f : K.X i ⟶ L.X i), m ≠ 0 ∧ HasNumerator param k (x.f i) m f) :
    ∃ y : primeComplex p K ⟶ (QZ).obj (primeComplex p L),
      toPrime p K ≫ y = x ≫ (QZ).map (toPrime p L) ∧
      ∀ i k m (f : K.X i ⟶ L.X i),
        m ≠ 0 → HasNumerator param k (x.f i) m f → HasNumerator param k (y.f i) m (onPrime p f) := by
  choose y hy using fun i ↦ extend_numerators p (H i) (x.f i) (hn i)
  have hreg (j : ℤ) := (prime_lattice param _ (H j) p).regular
  have hc (i j : ℤ) : y i ≫ (Q).map (onPrime p (L.d i j)) = onPrime p (K.d i j) ≫ y j := by
    apply num_ext (hreg j)
    intro k
    obtain ⟨m, f, hm, hf⟩ := hn i k
    have hfj := num_post hf (L.d i j)
    rw [show x.f i ≫ (Q).map (L.d i j) = K.d i j ≫ x.f j from x.comm i j] at hfj
    obtain ⟨l,g,hl,hg⟩ := hn j k
    refine ⟨m,hm,onPrime p (f ≫ L.d i j),?_,?_⟩
    · rw [onPrime_comp]
      exact num_post (hy i k m f hm hf) _
    apply num_transport hl (num_pre (hy j k l g hl hg) (onPrime p (K.d i j)))
    rw [← onPrime_comp]
    exact prime_cross p (H j) (num_pre hg (K.d i j)) hfj
  refine ⟨⟨y,fun i j _ ↦ hc i j⟩, ?_, hy⟩
  ext i : 1
  apply num_ext (hreg i)
  intro k
  obtain ⟨m,f,hm,hf⟩ := hn i k
  exact ⟨m, hm, num_unit p hf (hy i k m f hm hf)⟩

private theorem num_cancel {x : A ⟶ (Q).obj B} {m : ℕ} {g : A ⟶ B} (hm : m ≠ 0)
    (hx : HasNumerator param n x m ((m : S) • g)) :
    ∃ v : A ⟶ (Q).obj B, x = g ≫ (η).app B + param ^ n • v := by
  have hg : HasNumerator param n (g ≫ (η).app B) m ((m : S) • g) := by
    rw [HasNumerator, Linear.smul_comp]
  have he := num_unique hm hx hg
  rw [SModEq.sub_mem, mem_principal_pow] at he
  obtain ⟨v,hv⟩ := he
  exact ⟨v,sub_eq_iff_eq_add'.mp hv⟩

private theorem approx_by_degree {s : ℕ → S} (P : WeightTower s K) (T : WeightTower s L)
    (x : K ⟶ (QZ).obj L) (a r : ℕ)
    (hf : ∀ i, ∃ (m : ℕ) (g : K.X i ⟶ L.X i), m ≠ 0 ∧
      HasNumerator param r (((P.proj a ≫ x ≫ (QZ).map (T.proj a))).f i) m ((m : S) • g)) :
    WeightApproximation P T (Q) (η) param a r x := by
  let y := P.proj a ≫ x ≫ (QZ).map (T.proj a)
  choose m g hm hg using hf
  choose z hz using fun i ↦ num_cancel (hm i) (hg i)
  let b (i : ℤ) := (P.proj a).f i ≫ g i ≫ (T.proj a).f i
  let c (i : ℤ) := (P.proj a).f i ≫ z i ≫ (Q).map ((T.proj a).f i)
  have hl (i : ℤ) : (P.proj a).f i ≫ (P.proj a).f i = (P.proj a).f i :=
    congrArg (fun u : K ⟶ K ↦ u.f i) (P.idem a)
  have hr (i : ℤ) : (T.proj a).f i ≫ (T.proj a).f i = (T.proj a).f i :=
    congrArg (fun u : L ⟶ L ↦ u.f i) (T.idem a)
  refine ⟨Cochain.ofHoms b,Cochain.ofHoms c,?_,?_,?_⟩
  · apply Cochain.ext₀
    intro i
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHoms_v]
    dsimp only [b]
    rw [← Category.assoc, hl]
  · apply Cochain.ext₀
    intro i
    rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHoms_v]
    dsimp only [b]
    rw [Category.assoc, Category.assoc, hr]
  apply Cochain.ext₀
  intro i
  rw [Cochain.ofHom_v, Cochain.add_v, Cochain.comp_zero_cochain_v, Cochain.ofHoms_v,
    Cochain.ofHom_v, Cochain.smul_v, Cochain.ofHoms_v]
  have hy : y.f i = (P.proj a).f i ≫ y.f i ≫ (Q).map ((T.proj a).f i) := by
    dsimp only [y, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hr,
      ← Category.assoc ((P.proj a).f i) ((P.proj a).f i), hl]
  change y.f i = b i ≫ (η).app _ + param ^ r • c i
  rw [hy]
  have hu : y.f i = _ := hz i
  rw [hu, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
  have hn : (η).app _ ≫ (Q).map ((T.proj a).f i) = (T.proj a).f i ≫ (η).app _ :=
    ((η).naturality ((T.proj a).f i)).symm
  simp only [b,c,Category.assoc,hn]

/-- Paper: Complete (III.4.1.2.2,6), pp. 305–306. An integral numerator at
each degree and precision suffices. All comparisons between precisions and
all chain identities after prime completion follow by clearing denominators
and using torsion-freeness of the parameter quotients. -/
public theorem primeEstimate_of_numerators {s : ℕ → S}
    (P : WeightTower s (primeComplex p K)) (T : WeightTower s (primeComplex p L))
    (x : K ⟶ (QZ).obj L) (H : ∀ i, ComparisonLattice param (L.X i))
    (hf : ∀ (i : ℤ) (a : ℕ), ∃ (m : ℕ) (f : K.X i ⟶ L.X i),
      m ≠ 0 ∧ HasNumerator param (max (a+1) (p.val-1)) (x.f i) m f ∧
      ∃ g : (primeComplex p K).X i ⟶ (primeComplex p L).X i,
        (P.proj a).f i ≫ ModuleCat.ofHom ((AdicCompletion.map (Ideal.span {(p.val : S)})
          f.hom).restrictScalars S) ≫ (T.proj a).f i = (m : S) • g) :
    PrimeEstimate param p P T x := by
  have hn (i : ℤ) (k : ℕ) : ∃ (m : ℕ) (f : K.X i ⟶ L.X i),
      m ≠ 0 ∧ HasNumerator param k (x.f i) m f := by
    obtain ⟨m,f,hm,he,_⟩ := hf i k
    exact ⟨m,f,hm,num_lower he ((Nat.le_succ k).trans (le_max_left _ _))⟩
  obtain ⟨y,hy,hy'⟩ := extend_map p H x hn
  refine ⟨y,hy,fun a ↦ approx_by_degree P T y a _ (fun i ↦ ?_)⟩
  obtain ⟨m,f,hm,he,g,hg⟩ := hf i a
  refine ⟨m,g,hm,?_⟩
  rw [← hg]
  exact num_pre (num_post (hy' i _ m f hm he) ((T.proj a).f i)) ((P.proj a).f i)

end Numerators

section PrimeFunctor

/-- Termwise prime completion used on the numerators. -/
@[expose] public def primeFunctor (S : Type u) [CommRing S] (p : Pr) : ModuleCat.{u} S ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (AdicCompletion (Ideal.span {(p.val : S)}) M)
  map f := ModuleCat.ofHom ((AdicCompletion.map (Ideal.span {(p.val : S)}) f.hom).restrictScalars S)
  map_id M := by
    apply ModuleCat.hom_ext
    let I := Ideal.span {(p.val : S)}
    exact congrArg (fun f : AdicCompletion I M →ₗ[AdicCompletion I S] AdicCompletion I M ↦
      f.restrictScalars S) (AdicCompletion.map_id I M)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicCompletion.map_comp_apply (I := (Ideal.span {(p.val : S)})) f.hom g.hom x).symm

public instance primeFunctor_additive (p : Pr) :
    (primeFunctor S p).Additive where
  map_add {M N f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (map_add (AdicCompletion.map (Ideal.span {(p.val : S)})) f.hom g.hom) x

public instance primeFunctor_linear (p : Pr) : (primeFunctor S p).Linear S where
  map_smul {M N} f r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (map_smul (AdicCompletion.map (Ideal.span {(p.val : S)}))
      r f.hom) x

/-- A denominator prime to `p` can be divided out after completing. -/
public theorem prime_coprime_div (p : Pr) {b : ℕ} (hb : b.Coprime p.val)
    {A B : ModuleCat.{u} S} (f : A ⟶ (primeFunctor S p).obj B) :
    ∃ g : A ⟶ (primeFunctor S p).obj B, f = (b : S) • g := by
  have hc : IsCoprime (b : S) (p.val : S) := hb.cast
  apply hom_div (AdicCompletion.isSMulRegular_of_isCoprime hc)
  intro x
  obtain ⟨y,hy⟩ := coprime_on_completion B _ _ hc (f x)
  exact ⟨y,hy.symm⟩

end PrimeFunctor

section JointCompletion
variable (param : S) (M : ModuleCat.{u} S) (p : Pr)
local notation "Ih" => Ideal.span (Singleton.singleton param)
local notation "J" => Ideal.span (Singleton.singleton (p.val : S))

private theorem joint_separated (H : ComparisonLattice param M) (hp : IsAdicComplete J M) :
    IsHausdorff (J ⊔ Ih) M := by
  constructor
  intro x hx
  apply IsHausdorff.haus hp.toIsHausdorff
  intro m
  rw [SModEq.zero, mem_principal_pow]
  have ex (n : ℕ) : ∃ z : M, x ≡ (p.val : S)^m • z [SMOD (Ih ^ n • ⊤ : Submodule S M)] := by
    have hu : ((J ⊔ Ih) ^ (m+n) • ⊤ : Submodule S M) ≤ J ^ m • ⊤ ⊔ Ih ^ n • ⊤ := by
      rw [← Submodule.sup_smul]
      exact Submodule.smul_mono_left Ideal.sup_pow_add_le_pow_sup_pow
    obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp (hu (SModEq.zero.mp (hx (m+n))))
    obtain ⟨z,rfl⟩ := (mem_principal_pow _ _ _).mp hy
    exact ⟨z,by rw [SModEq.sub_mem,add_sub_cancel_left]; exact hv⟩
  choose z hz using ex
  have hreg (n : ℕ) : IsSMulRegular (M ⧸ (Ih ^ n • ⊤ : Submodule S M)) ((p.val : S)^m) :=
    (H.torsion n p.val p.property.ne_zero).pow m
  have hz' {n k : ℕ} (hk : n ≤ k) : z n ≡ z k [SMOD (Ih ^ n • ⊤ : Submodule S M)] := by
    apply hreg n
    dsimp only
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    exact (hz n).symm.trans ((hz k).mono (Submodule.pow_smul_top_le _ _ hk))
  have := H.complete
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I := Ih) z hz'
  exact ⟨y,(IsHausdorff.eq_iff_smodEq (I := Ih)).mpr fun n ↦ (hz n).trans
    ((hy n).smul _)⟩

private theorem joint_end (H : ComparisonLattice param M) (hp : IsAdicComplete J M) :
    IsAdicComplete (J ⊔ Ih) (Module.End S M) := by
  have hr : IsSMulRegular M (p.val : S) := by
    intro x y hxy
    have := H.complete
    apply (IsHausdorff.eq_iff_smodEq (I := Ih)).mpr
    intro m
    apply H.torsion m p.val p.property.ne_zero
    dsimp only
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk hxy
  have hp₀ := hom_complete M hp hr
  have hh₀ := hom_complete M H.complete H.regular
  have hp' : IsAdicComplete J (Module.End S M) :=
    IsAdicComplete.of_linearEquiv ModuleCat.homLinearEquiv (M := M ⟶ M)
  have hh' : IsAdicComplete Ih (Module.End S M) :=
    IsAdicComplete.of_linearEquiv ModuleCat.homLinearEquiv (M := M ⟶ M)
  refine { toIsHausdorff := ⟨fun f hf ↦ ?_⟩, toIsPrecomplete := inferInstance }
  apply LinearMap.ext
  intro x
  apply IsHausdorff.haus (joint_separated param M p H hp)
  intro n
  let ev := LinearMap.applyₗ (R := S) (M₂ := M) x
  apply ((hf n).map ev).mono
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- Endomorphisms of a prime-completed comparison lattice are complete
for the sum of the prime and parameter ideals. -/
public theorem prime_end_complete (H : ComparisonLattice param M) :
    IsAdicComplete (J ⊔ Ih) (Module.End S ((primeFunctor S p).obj M)) :=
  joint_end param _ p (prime_lattice param M H p)
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p.val : S)))

/-- The prime completion remains torsion-free over the integers. -/
public theorem prime_end_regular (H : ComparisonLattice param M) (n : ℕ) (hn : n ≠ 0) :
    IsSMulRegular (Module.End S ((primeFunctor S p).obj M)) (n : S) := by
  have H' : ComparisonLattice param ((primeFunctor S p).obj M) := prime_lattice param M H p
  have := H'.complete
  intro f g he
  apply LinearMap.ext
  intro x
  apply (IsHausdorff.eq_iff_smodEq (I := Ih)).mpr
  intro k
  apply H'.torsion k n hn
  dsimp only
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun he x)

end JointCompletion

end Masullo.ADIII.FormalGroupDerivativeAux
