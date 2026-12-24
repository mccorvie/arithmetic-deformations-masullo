module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrincipalQuotient
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Masullo.PartIII.Chapter4.FormalGroupDerivative_Arithmetic_Imports

/-! Arithmetic descent of parameter-completed complexes, Complete, (III.4.1.2.9), p. 307. -/

public section

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped nonZeroDivisors TensorProduct Pointwise

section LocalizedSquare

variable {S M N M' N' : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
variable (T : Submonoid S)
variable (i : M →ₗ[S] M') (j : N →ₗ[S] N') [IsLocalizedModule T i] [IsLocalizedModule T j]
variable (f : M →ₗ[S] N) (g : M' →ₗ[S] N')

private theorem localizationSquare_exact (hcomm : g.comp i = j.comp f)
    (hrM : ∀ t : T, IsSMulRegular M (t : S))
    (hrN : ∀ t : T, IsSMulRegular N (t : S))
    (hsur : ∀ t : T, ∀ y : N, ∃ x : M, ∃ z : N, f x - y = (t : S) • z)
    (hinj : ∀ t : T, ∀ x : M, (∃ y : N, f x = (t : S) • y) → ∃ z : M, x = (t : S) • z) :
    Function.Injective (i.prod f) ∧ Function.Exact (i.prod f) (g.coprod (-j)) ∧
      Function.Surjective (g.coprod (-j)) := by
  have hi : Function.Injective i := (IsLocalizedModule.injective_iff_isRegular T i).mpr hrM
  have hj : Function.Injective j := (IsLocalizedModule.injective_iff_isRegular T j).mpr hrN
  have hu (t : T) : Function.Bijective (fun z : M' ↦ (t : S) • z) :=
    (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units i t)
  have hv (t : T) : Function.Bijective (fun z : N' ↦ (t : S) • z) :=
    (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units j t)
  have hc (x : M) : g (i x) = j (f x) := LinearMap.congr_fun hcomm x
  refine ⟨fun x y hxy ↦ hi (Prod.ext_iff.mp hxy).1, ?_, ?_⟩
  · rintro ⟨x,y⟩
    rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro hxy
      obtain ⟨⟨a,t⟩, ha⟩ := IsLocalizedModule.surj T i x
      have ha' : (t : S) • x = i a := ha
      have h : f a = (t : S) • y := hj (by
        rw [map_smul, ← hc, ← ha', map_smul, hxy])
      obtain ⟨b,hb⟩ := hinj t a ⟨y,h⟩
      have hb₁ : i b = x := (hu t).injective (by
        rw [← map_smul, ← hb, ha'])
      have hb₂ : f b = y := hrN t (by
        change (t : S) • f b = (t : S) • y
        rw [← map_smul, ← hb, h])
      exact ⟨b, Prod.ext hb₁ hb₂⟩
    · rintro ⟨a,h⟩
      obtain ⟨hx, hy⟩ := Prod.ext_iff.mp h
      rw [← hx, ← hy]
      exact hc a
  · intro z
    obtain ⟨⟨y,t⟩, hy⟩ := IsLocalizedModule.surj T j z
    have hy' : (t : S) • z = j y := hy
    obtain ⟨a,b,hab⟩ := hsur t y
    obtain ⟨x,hx⟩ := (hu t).surjective (i a)
    have hx' : (t : S) • x = i a := hx
    refine ⟨(x,b), (hv t).injective ?_⟩
    rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg]
    change (t : S) • (g x - j b) = (t : S) • z
    have hb' : f a - (t : S) • b = y := by
      rw [← hab]
      abel
    rw [smul_sub, ← map_smul g, hx', hc, ← map_smul j, ← map_sub, hb', hy']

end LocalizedSquare

section PrimeCompletions

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
local notation "Pr" => {n : ℕ // n.Prime}
private def primeCompletionLinear : M →ₗ[S] (∀ p : Pr, AdicCompletion (Ideal.span {(p.val : S)}) M) :=
  LinearMap.pi fun p ↦ AdicCompletion.of (Ideal.span {(p.val : S)}) M

private theorem coprime_natCast {a b : ℕ} (h : a.Coprime b) :
    IsCoprime (a : S) (b : S) := by
  have h' : IsCoprime (a : ℤ) (b : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using h)
  simpa only [map_natCast] using h'.map (Int.castRingHom S)

private theorem completion_coprime_surjective {p r : S} (hc : IsCoprime p r) :
    Function.Surjective (fun z : AdicCompletion (Ideal.span {r}) M ↦ p • z) := by
  let I := Ideal.span {r}
  let f : M →ₗ[S] M := p • LinearMap.id
  have hs : Function.Surjective ((I • ⊤ : Submodule S M).mkQ ∘ₗ f) := by
    intro x
    obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨u,v,huv⟩ := hc
    refine ⟨u • a, (Submodule.Quotient.eq _).mpr ?_⟩
    change p • (u • a) - a ∈ (I • ⊤ : Submodule S M)
    have hr : p • (u • a) + r • (v • a) = a := by
      rw [← mul_smul, ← mul_smul, mul_comm p u, mul_comm r v, ← add_smul, huv, one_smul]
    have he : p • (u • a) - a = -(r • (v • a)) := by
      calc p • (u • a) - a = p • (u • a) - (p • (u • a) + r • (v • a)) :=
          congrArg (fun z ↦ p • (u • a) - z) hr.symm
        _ = _ := by abel
    rw [he, neg_mem_iff]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) trivial
  have h := AdicCompletion.map_surjective_of_mkQ_comp_surjective hs
  rw [show f = p • LinearMap.id from rfl, map_smul, AdicCompletion.map_id] at h
  exact h

private theorem primeCompletion_regular (hM : ∀ n : ℕ, n ≠ 0 → IsSMulRegular M (n : S))
    (n : ℕ) (hn : n ≠ 0) : IsSMulRegular (∀ p : Pr, AdicCompletion (Ideal.span {(p.val : S)}) M) (n : S) := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => intro x y he; simpa only [Nat.cast_one, one_smul] using he
  | prime p hp =>
    apply IsSMulRegular.pi
    intro q
    by_cases he : p = q.val
    · rw [he]
      exact (hM q.val q.property.ne_zero).adicCompletion
    · exact AdicCompletion.isSMulRegular_of_isCoprime
        (coprime_natCast (S := S) ((Nat.coprime_primes hp q.property).mpr he))
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha (left_ne_zero_of_mul hn)).mul (hb (right_ne_zero_of_mul hn))

private theorem primeCompletion_surj_mod_prime (p : Pr) (x : (∀ p : Pr, AdicCompletion (Ideal.span {(p.val : S)}) M)) :
    ∃ a : M, ∃ y : (∀ p : Pr, AdicCompletion (Ideal.span {(p.val : S)}) M), primeCompletionLinear a - x = (p.val : S) • y := by
  let I : Ideal S := Ideal.span {(p.val : S)}
  obtain ⟨a,ha⟩ := Submodule.mkQ_surjective _
    (AdicCompletion.eval I M 1 (x p))
  have hpa : (AdicCompletion.of I M a - x p) ∈ (AdicCompletion.eval I M 1).ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.eval_of]
    exact ha
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton (p.val : S)),
    pow_one, Submodule.ideal_span_singleton_smul] at hpa
  obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hpa
  have h (q : Pr) : ∃ z, primeCompletionLinear a q - x q = (p.val : S) • z := by
    by_cases hqp : q = p
    · subst q
      exact ⟨b,hb.symm⟩
    · have hne : p.val ≠ q.val := fun he ↦ hqp (Subtype.ext he.symm)
      obtain ⟨z,hz⟩ := completion_coprime_surjective (M := M)
        (coprime_natCast (S := S) ((Nat.coprime_primes p.property q.property).mpr hne))
        (primeCompletionLinear a q - x q)
      exact ⟨z,hz.symm⟩
  choose y hy using h
  exact ⟨a,y,funext hy⟩

private theorem primeCompletion_inj_mod_prime (p : Pr) (x : M)
    (hx : ∃ y : (∀ p : Pr, AdicCompletion (Ideal.span {(p.val : S)}) M), primeCompletionLinear x = (p.val : S) • y) :
    ∃ z : M, x = (p.val : S) • z := by
  obtain ⟨y,hy⟩ := hx
  let I : Ideal S := Ideal.span {(p.val : S)}
  have h := congrArg (fun f : (∀ p : Pr, AdicCompletion (Ideal.span {(p.val : S)}) M) ↦ AdicCompletion.eval I M 1 (f p)) hy
  change AdicCompletion.eval I M 1 (AdicCompletion.of I M x) =
    AdicCompletion.eval I M 1 ((p.val : S) • y p) at h
  rw [AdicCompletion.eval_of, map_smul] at h
  obtain ⟨b,hb⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I M 1 (y p))
  rw [← hb, ← map_smul] at h
  have hz : (Submodule.Quotient.mk ((p.val : S) • b) :
      M ⧸ (I ^ 1 • ⊤ : Submodule S M)) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [pow_one, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  change (Submodule.Quotient.mk x : M ⧸ (I ^ 1 • ⊤ : Submodule S M)) =
    Submodule.Quotient.mk ((p.val : S) • b) at h
  rw [hz] at h
  have hx := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [pow_one, Submodule.ideal_span_singleton_smul] at hx
  obtain ⟨z, _, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ⟨z,hz.symm⟩

private theorem primeCompletion_mod_nat (hM : ∀ n : ℕ, n ≠ 0 → IsSMulRegular M (n : S))
    (n : ℕ) (hn : n ≠ 0) :
    let P := ∀ p : Pr, AdicCompletion (Ideal.span {(p.val : S)}) M
    let f : M →ₗ[S] P := primeCompletionLinear
    (∀ x : P, ∃ a : M, ∃ y : P, f a - x = (n : S) • y) ∧
      (∀ a : M, (∃ y : P, f a = (n : S) • y) → ∃ z : M, a = (n : S) • z) := by
  dsimp only
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one =>
    refine ⟨fun x ↦ ⟨0,-x,?_⟩, fun x _ ↦ ⟨x,?_⟩⟩
    · rw [Nat.cast_one, one_smul, map_zero, zero_sub]
    · rw [Nat.cast_one, one_smul]
  | prime p hp =>
    exact ⟨primeCompletion_surj_mod_prime ⟨p,hp⟩, primeCompletion_inj_mod_prime ⟨p,hp⟩⟩
  | mul a b ha hb =>
    obtain ⟨ha₁,ha₂⟩ := ha (left_ne_zero_of_mul hn)
    obtain ⟨hb₁,hb₂⟩ := hb (right_ne_zero_of_mul hn)
    constructor
    · intro x
      obtain ⟨u,y,hy⟩ := ha₁ x
      obtain ⟨v,z,hz⟩ := hb₁ y
      refine ⟨u - (a : S) • v, -z, ?_⟩
      rw [map_sub, map_smul, sub_right_comm, hy, ← smul_sub, ← neg_sub (primeCompletionLinear v) y,
        hz, smul_neg, smul_smul, Nat.cast_mul, smul_neg]
    · intro x hx
      obtain ⟨y,hy⟩ := hx
      have hy' : ∃ z, primeCompletionLinear x = (a : S) • z := ⟨(b : S) • y, by
        rw [← mul_smul, ← Nat.cast_mul, hy]⟩
      obtain ⟨u,hu⟩ := ha₂ x hy'
      have hfu : primeCompletionLinear u = (b : S) • y :=
        primeCompletion_regular hM a (left_ne_zero_of_mul hn) (by
          change (a : S) • primeCompletionLinear u = (a : S) • ((b : S) • y)
          rw [← map_smul, ← hu, hy, Nat.cast_mul, mul_smul])
      obtain ⟨v,hv⟩ := hb₂ u ⟨y,hfu⟩
      exact ⟨v, by rw [hu,hv,← mul_smul, ← Nat.cast_mul]⟩

end PrimeCompletions
section InfiniteProduct

variable {S : Type*} [CommRing S] {ι : Type*}
variable (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] (param : S)

private theorem principal_pi_smodEq (n : ℕ) (x y : ∀ i, M i) :
    x ≡ y [SMOD ((Ideal.span {param}) ^ n • ⊤ : Submodule S (∀ i, M i))] ↔
      ∀ i, x i ≡ y i [SMOD ((Ideal.span {param}) ^ n • ⊤ : Submodule S (M i))] := by
  rw [SModEq.sub_mem]
  constructor
  · intro hx i
    obtain ⟨z,hz⟩ := (mem_principal_pow param n (x-y)).mp hx
    rw [SModEq.sub_mem]
    exact (mem_principal_pow param n _).mpr ⟨z i, congrFun hz i⟩
  · intro hx
    have hl (i : ι) := (mem_principal_pow param n (x i - y i)).mp (SModEq.sub_mem.mp (hx i))
    choose z hz using hl
    exact (mem_principal_pow param n _).mpr ⟨z, funext hz⟩

private theorem principal_pi_complete (hc : ∀ i, IsAdicComplete (Ideal.span {param}) (M i)) :
    IsAdicComplete (Ideal.span {param}) (∀ i, M i) where
  toIsHausdorff := ⟨fun x hx ↦ funext fun i ↦ IsHausdorff.haus (hc i).toIsHausdorff (x i)
    fun n ↦ (principal_pi_smodEq M param n x 0).mp (hx n) i⟩
  toIsPrecomplete := ⟨fun f hf ↦ by
    have hpre (i : ι) := IsPrecomplete.prec (hc i).toIsPrecomplete
      (f := fun n ↦ f n i) fun {m n} hm ↦
        (principal_pi_smodEq M param m (f m) (f n)).mp (hf hm) i
    choose z hz using hpre
    exact ⟨z, fun n ↦ (principal_pi_smodEq M param n (f n) z).mpr fun i ↦ hz i n⟩⟩

end InfiniteProduct

section PrimeComplete

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (param : S)
private theorem prime_parameter_complete
    (hc : IsAdicComplete (Ideal.span {param}) M) (hr : IsSMulRegular M param)
(hp : ∀ n m : ℕ, m ≠ 0 →
  IsSMulRegular (M ⧸ ((Ideal.span {param}) ^ n • ⊤ : Submodule S M)) (m : S))
    (p : {n : ℕ // n.Prime}) :
    IsAdicComplete (Ideal.span {param}) (AdicCompletion (Ideal.span {(p.val : S)}) M) := by
  let I : Ideal S := Ideal.span {(p.val : S)}
  let J : Ideal S := Ideal.span {param}
  have hpair : RingTheory.Sequence.IsWeaklyRegular M [param, (p.val : S)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨hr, ?_⟩
    have hh := hp 1 p.val p.property.ne_zero
    rw [pow_one, Submodule.ideal_span_singleton_smul] at hh
    exact hh
  let : IsAdicComplete J M := hc
  let e₁ := (AdicCompletion.congr I (AdicCompletion.ofLinearEquiv J M)).restrictScalars S
  let e₂ := AdicCompletion.iteratedEquivSup (J := J) M (p := (p.val : S))
    (fun n ↦ hp n p.val p.property.ne_zero)
  let e₃ := AdicCompletion.iteratedEquivSup (J := I) M (p := param)
    hpair.isSMulRegular_quotient_pow_smul_top
  let e₂' : AdicCompletion I (AdicCompletion J M) ≃ₗ[S] AdicCompletion (J ⊔ I) M := by
    rw [sup_comm J I]
    exact e₂
  let e := e₁.trans (e₂'.trans e₃.symm)
  have : IsAdicComplete J (AdicCompletion J (AdicCompletion I M)) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton param)
  exact IsAdicComplete.of_linearEquiv e.symm

private theorem prime_product_parameter_complete
    (hc : IsAdicComplete (Ideal.span {param}) M) (hr : IsSMulRegular M param)
(hp : ∀ n m : ℕ, m ≠ 0 →
  IsSMulRegular (M ⧸ ((Ideal.span {param}) ^ n • ⊤ : Submodule S M)) (m : S)) :
    IsAdicComplete (Ideal.span {param})
      (∀ p : {n : ℕ // n.Prime}, AdicCompletion (Ideal.span {(p.val : S)}) M) :=
  principal_pi_complete _ param (prime_parameter_complete param hc hr hp)

private theorem integer_regular_of_hquotient
    (hc : IsAdicComplete (Ideal.span {param}) M)
    (hp : ∀ n m : ℕ, m ≠ 0 → IsSMulRegular (M ⧸ ((Ideal.span {param}) ^ n • ⊤ : Submodule S M)) (m : S))
    (m : ℕ) (hm : m ≠ 0) : IsSMulRegular M (m : S) := by
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro x hx
  apply IsHausdorff.haus hc.toIsHausdorff x
  intro n
  rw [SModEq.zero]
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (hp n m hm).right_eq_zero_of_smul
  rw [← Submodule.Quotient.mk_smul, hx]
  rfl

end PrimeComplete
section ArithmeticModules

universe u
variable (S : Type u) [CommRing S]

/-- The submonoid of positive rational integers mapped into the coefficient ring. -/
@[expose] def integerDenominators : Submonoid S :=
  (nonZeroDivisors ℕ).map ((Nat.castRingHom S).toMonoidHom)

private def rationalizeModules : ModuleCat.{u} S ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (Localization (integerDenominators S) ⊗[S] M)
  map f := ModuleCat.ofHom (f.hom.lTensor (Localization (integerDenominators S)))
  map_id M := by
    apply ModuleCat.hom_ext
    exact LinearMap.lTensor_id _ _
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.lTensor_comp _ _ _

private def rationalizeUnit : 𝟭 (ModuleCat.{u} S) ⟶ rationalizeModules S where
  app M := ModuleCat.ofHom (TensorProduct.mk S (Localization (integerDenominators S)) M 1)
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (LinearMap.lTensor_tmul _ _ _ _).symm

private instance rationalizeModules_additive : (rationalizeModules S).Additive where
  map_add {M N f g} := by
    apply ModuleCat.hom_ext
    exact LinearMap.lTensor_add _ _ _

private def adicModuleCompletion (I : Ideal S) : ModuleCat.{u} S ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (AdicCompletion I M)
  map f := ModuleCat.ofHom ((AdicCompletion.map I f.hom).restrictScalars S)
  map_id M := by
    apply ModuleCat.hom_ext
    exact congrArg (fun f : AdicCompletion I M →ₗ[AdicCompletion I S] AdicCompletion I M ↦
      f.restrictScalars S) (AdicCompletion.map_id I M)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicCompletion.map_comp_apply (I := I) f.hom g.hom x).symm

private instance adicModuleCompletion_additive (I : Ideal S) :
    (adicModuleCompletion S I).Additive where
  map_add {M N f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (map_add (AdicCompletion.map I) f.hom g.hom) x

private def adicModuleCompletionUnit (I : Ideal S) :
    𝟭 (ModuleCat.{u} S) ⟶ adicModuleCompletion S I where
  app M := ModuleCat.ofHom (AdicCompletion.of I M)
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicCompletion.map_of I f.hom x).symm

/-- Localization of modules at positive integers followed by completion in the parameter. -/
def parameterRationalModules (h : S) : ModuleCat.{u} S ⥤ ModuleCat.{u} S :=
  rationalizeModules S ⋙ adicModuleCompletion S (Ideal.span {h})

instance parameterRationalModules_additive (h : S) :
    (parameterRationalModules S h).Additive := by
  unfold parameterRationalModules
  infer_instance

/-- The canonical map into the parameter-completed rationalization. -/
def parameterRationalUnit (h : S) :
    𝟭 (ModuleCat.{u} S) ⟶ parameterRationalModules S h :=
  rationalizeUnit S ≫ Functor.whiskerLeft (rationalizeModules S)
    (adicModuleCompletionUnit S (Ideal.span {h}))

private def primeIdeal (p : {n : ℕ // n.Prime}) : Ideal S := Ideal.span {(p.val : S)}

private def primeCompletionModules : ModuleCat.{u} S ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (∀ p : {n : ℕ // n.Prime}, AdicCompletion (primeIdeal S p) M)
  map f := ModuleCat.ofHom (LinearMap.pi (fun p ↦
    ((AdicCompletion.map (primeIdeal S p) f.hom).restrictScalars S).comp (LinearMap.proj p)))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext p
    change AdicCompletion.map (primeIdeal S p) (LinearMap.id (M := M)) (x p) = x p
    rw [AdicCompletion.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext p
    change AdicCompletion.map (primeIdeal S p) (g.hom.comp f.hom) (x p) =
      AdicCompletion.map (primeIdeal S p) g.hom (AdicCompletion.map (primeIdeal S p) f.hom (x p))
    exact (AdicCompletion.map_comp_apply (I := primeIdeal S p) f.hom g.hom (x p)).symm

private instance primeCompletionModules_additive : (primeCompletionModules S).Additive where
  map_add {M N f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext p
    change AdicCompletion.map (primeIdeal S p) (f.hom + g.hom) (x p) =
      AdicCompletion.map (primeIdeal S p) f.hom (x p) + AdicCompletion.map (primeIdeal S p) g.hom (x p)
    rw [map_add, LinearMap.add_apply]

private def primeCompletionUnit : 𝟭 (ModuleCat.{u} S) ⟶ primeCompletionModules S where
  app M := ModuleCat.ofHom (LinearMap.pi fun p ↦ AdicCompletion.of (primeIdeal S p) M)
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext p
    exact (AdicCompletion.map_of (primeIdeal S p) f.hom x).symm

private theorem rationalizeModules_regular (M : ModuleCat.{u} S) (h : S)
    (hr : IsSMulRegular M h) : IsSMulRegular ((rationalizeModules S).obj M) h := by
  let L := Localization (integerDenominators S)
  have : Module.Flat S L := IsLocalization.flat L (integerDenominators S)
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := L)
    (h • (LinearMap.id : M →ₗ[S] M)) hr
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id] at hi
  exact hi

private theorem parameterRationalModules_regular (M : ModuleCat.{u} S) (h : S)
    (hr : IsSMulRegular M h) : IsSMulRegular ((parameterRationalModules S h).obj M) h :=
  (rationalizeModules_regular S M h hr).adicCompletion

private theorem primeCompletionModules_regular (M : ModuleCat.{u} S) (h : S)
    (hr : IsSMulRegular M h)
    (hp : ∀ p : {n : ℕ // n.Prime},
      IsSMulRegular (M ⧸ (Ideal.span {h} • ⊤ : Submodule S M)) (p.val : S)) :
    IsSMulRegular ((primeCompletionModules S).obj M) h := by
  change IsSMulRegular (∀ p : {n : ℕ // n.Prime}, AdicCompletion (primeIdeal S p) M) h
  apply IsSMulRegular.pi
  intro p
  have H : RingTheory.Sequence.IsWeaklyRegular M [h, (p.val : S)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨hr, ?_⟩
    have hh := hp p
    rw [Submodule.ideal_span_singleton_smul] at hh
    exact hh
  exact H.isSMulRegular_adicCompletion

private def arithmeticModuleSquare (h : S) (M : ModuleCat.{u} S) :
    ShortComplex (ModuleCat.{u} S) :=
  let R := parameterRationalModules S h
  let P := primeCompletionModules S
  let η := parameterRationalUnit S h
  let ε := primeCompletionUnit S
  ShortComplex.mk (biprod.lift (η.app M) (ε.app M))
    (biprod.desc (R.map (ε.app M)) (-η.app (P.obj M)))
    (by rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, ← η.naturality, Functor.id_map, sub_self])

private def rawArithmeticSquare (M : ModuleCat.{u} S) : ShortComplex (ModuleCat.{u} S) :=
  let R := rationalizeModules S
  let P := primeCompletionModules S
  let η := rationalizeUnit S
  let ε := primeCompletionUnit S
  ShortComplex.mk (biprod.lift (η.app M) (ε.app M))
    (biprod.desc (R.map (ε.app M)) (-η.app (P.obj M)))
    (by rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, ← η.naturality, Functor.id_map, sub_self])

private theorem rawArithmeticSquare_shortExact (M : ModuleCat.{u} S)
    (hM : ∀ n : ℕ, n ≠ 0 → IsSMulRegular M (n : S)) :
    (rawArithmeticSquare S M).ShortExact := by
  let R := rationalizeModules S
  let P := primeCompletionModules S
  let M' := R.obj M
  let P' := P.obj M
  let N' := R.obj P'
  let η := rationalizeUnit S
  let ε := primeCompletionUnit S
  let i := (η.app M).hom
  let j := (η.app P').hom
  let f := (ε.app M).hom
  let g := (R.map (ε.app M)).hom
  let T := integerDenominators S
  have : IsLocalizedModule T i := by
    change IsLocalizedModule (integerDenominators S)
      (TensorProduct.mk S (Localization (integerDenominators S)) M 1)
    infer_instance
  have : IsLocalizedModule T j := by
    change IsLocalizedModule (integerDenominators S)
      (TensorProduct.mk S (Localization (integerDenominators S)) P' 1)
    infer_instance
  have hcomm : g.comp i = j.comp f := by
    exact congrArg ModuleCat.Hom.hom (η.naturality (ε.app M)).symm
  have hnat (t : T) : ∃ n : ℕ, n ≠ 0 ∧ (t : S) = (n : S) := by
    have ht : (t : S) ∈ (nonZeroDivisors ℕ).map (Nat.castRingHom S).toMonoidHom := t.property
    obtain ⟨n, hn, he⟩ := Submonoid.mem_map.mp ht
    exact ⟨n, mem_nonZeroDivisors_iff_ne_zero.mp hn, he.symm⟩
  have htM (t : T) : IsSMulRegular M (t : S) := by
    obtain ⟨n, hn, he⟩ := hnat t
    rw [he]
    exact hM n hn
  have htP (t : T) : IsSMulRegular P' (t : S) := by
    obtain ⟨n, hn, he⟩ := hnat t
    rw [he]
    exact primeCompletion_regular hM n hn
  have hsur (t : T) (y : P') : ∃ x : M, ∃ z : P', f x - y = (t : S) • z := by
    obtain ⟨n,hn,he⟩ := hnat t
    rw [he]
    exact (primeCompletion_mod_nat hM n hn).1 y
  have hinj (t : T) (x : M) (hx : ∃ y : P', f x = (t : S) • y) :
      ∃ z : M, x = (t : S) • z := by
    obtain ⟨n, hn, he⟩ := hnat t
    rw [he] at hx ⊢
    exact (primeCompletion_mod_nat hM n hn).2 x hx
  obtain ⟨hi,he,hg⟩ := localizationSquare_exact T i j f g hcomm htM htP hsur hinj
  let r := rawArithmeticSquare S M
  let r' := ShortComplex.mk (ModuleCat.ofHom (i.prod f))
    (ModuleCat.ofHom (g.coprod (-j))) (by
      apply ModuleCat.hom_ext
      ext x
      change g (i x) - j (f x) = 0
      exact sub_eq_zero.mpr (LinearMap.congr_fun hcomm x))
  have hex : r'.ShortExact := {
    mono_f := (ModuleCat.mono_iff_injective _).mpr hi
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr he
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }
  let e := ModuleCat.biprodIsoProd M' P'
  let z : r' ≅ r := ShortComplex.isoMk (Iso.refl _) e.symm (Iso.refl _) (by
    change (𝟙 M) ≫ biprod.lift (η.app M) (ε.app M) =
      ModuleCat.ofHom (i.prod f) ≫ e.inv
    rw [Category.id_comp]
    apply biprod.hom_ext
    · rw [biprod.lift_fst, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst]
      rfl
    · rw [biprod.lift_snd, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd]
      rfl) (by
    change e.inv ≫ biprod.desc (R.map (ε.app M)) (-η.app P') =
      ModuleCat.ofHom (g.coprod (-j)) ≫ 𝟙 N'
    rw [Category.comp_id, biprod.desc_eq, Preadditive.comp_add, ← Category.assoc,
      ← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst, ModuleCat.biprodIsoProd_inv_comp_snd]
    rfl)
  exact (ShortComplex.shortExact_iff_of_iso z).mp hex

private theorem completion_shortExact (param : S) (r : ShortComplex (ModuleCat.{u} S))
    (hex : r.ShortExact) (hr : IsSMulRegular r.X₃ param) :
    (r.map (adicModuleCompletion S (Ideal.span {param}))).ShortExact := by
  have hf : Function.Injective r.f.hom := (ModuleCat.mono_iff_injective r.f).mp hex.mono_f
  have he : Function.Exact r.f.hom r.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact r).mp hex.exact
  have hg : Function.Surjective r.g.hom := (ModuleCat.epi_iff_surjective r.g).mp hex.epi_g
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    exact AdicCompletion.map_span_singleton_exact_of_isSMulRegular he hg hr
  · exact (ModuleCat.mono_iff_injective _).mpr
      (AdicCompletion.map_span_singleton_injective_of_isSMulRegular hf he hr)
  · exact (ModuleCat.epi_iff_surjective _).mpr (AdicCompletion.map_surjective _ hg)

/-- Paper: Complete (III.4.1.2.9), p. 307. The arithmetic sequence of a parameter-complete
module is short exact when the parameter is regular and its finite quotients have
no nonzero integer torsion. First use the prime-completion quotient comparison for the
uncompleted square, then preserve exactness by parameter-adic completion. -/
private theorem arithmeticModuleSquare_shortExact (param : S) (M : ModuleCat.{u} S)
    (hc : IsAdicComplete (Ideal.span {param}) M) (hr : IsSMulRegular M param)
    (hp : ∀ (n m : ℕ), m ≠ 0 →
      IsSMulRegular (M ⧸ ((Ideal.span {param}) ^ n • ⊤ : Submodule S M)) (m : S)) :
    (arithmeticModuleSquare S param M).ShortExact := by
  let R := rationalizeModules S
  let P := primeCompletionModules S
  let C := adicModuleCompletion S (Ideal.span {param})
  let M' := R.obj M
  let P' := P.obj M
  let N' := R.obj P'
  let η := rationalizeUnit S
  let ε := primeCompletionUnit S
  let ζ := adicModuleCompletionUnit S (Ideal.span {param})
  let r := rawArithmeticSquare S M
  have hM := integer_regular_of_hquotient param hc hp
  have hP : IsSMulRegular P' param := primeCompletionModules_regular S M param hr fun p ↦ by
    have h := hp 1 p.val p.property.ne_zero
    rw [pow_one] at h
    exact h
  have hN : IsSMulRegular N' param := rationalizeModules_regular S P' param hP
  have hex : (r.map C).ShortExact :=
    completion_shortExact S param r (rawArithmeticSquare_shortExact S M hM) hN
  let : IsAdicComplete (Ideal.span {param}) M := hc
  let : IsAdicComplete (Ideal.span {param}) P' := prime_product_parameter_complete param hc hr hp
  let : C.Additive := adicModuleCompletion_additive S _
  let : PreservesBinaryBiproducts C := preservesBinaryBiproducts_of_preservesBinaryProducts C
  let e₁ : M ≅ C.obj M := (AdicCompletion.ofLinearEquiv (Ideal.span {param}) M).toModuleIso
  let eP : P' ≅ C.obj P' := (AdicCompletion.ofLinearEquiv (Ideal.span {param}) P').toModuleIso
  let e₂ : C.obj M' ⊞ P' ≅ C.obj (M' ⊞ P') :=
    biprod.mapIso (Iso.refl _) eP ≪≫ (C.mapBiprod M' P').symm
  let z : arithmeticModuleSquare S param M ≅ r.map C :=
    ShortComplex.isoMk e₁ e₂ (Iso.refl _) (by
      change ζ.app M ≫ C.map (biprod.lift (η.app M) (ε.app M)) =
        biprod.lift (η.app M ≫ ζ.app M') (ε.app M) ≫
          biprod.map (𝟙 (C.obj M')) (ζ.app P') ≫ (C.mapBiprod M' P').inv
      apply (cancel_mono (C.mapBiprod M' P').hom).mp
      rw [Category.assoc, biprod.map_lift_mapBiprod, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
          Category.comp_id, biprod.lift_fst, ← ζ.naturality, Functor.id_map]
      · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
          ← Category.assoc, biprod.lift_snd, ← ζ.naturality, Functor.id_map]) (by
      change (biprod.map (𝟙 (C.obj M')) (ζ.app P') ≫ (C.mapBiprod M' P').inv) ≫
        C.map (biprod.desc (R.map (ε.app M)) (-η.app P')) =
        biprod.desc (C.map (R.map (ε.app M))) (-(η.app P' ≫ ζ.app N')) ≫
          𝟙 (C.obj N')
      rw [Category.assoc, biprod.mapBiprod_inv_map_desc, C.map_neg, Category.comp_id]
      apply biprod.hom_ext'
      · rw [← Category.assoc, biprod.inl_map, Category.id_comp, biprod.inl_desc, biprod.inl_desc]
      · rw [← Category.assoc, biprod.inr_map, Category.assoc, biprod.inr_desc, biprod.inr_desc,
          Preadditive.comp_neg, ← ζ.naturality, Functor.id_map])
  exact (ShortComplex.shortExact_iff_of_iso z).mpr hex

end ArithmeticModules

section RationalMapExt

universe u
variable {S : Type u} [CommRing S]
variable {M N : ModuleCat.{u} S} (param : S)

/-- Maps from a parameter-completed rationalization to a separated rational module
are determined by their values on the original module. -/
theorem rationalCompletion_ext [IsHausdorff (Ideal.span {param}) N]
    (hN : ∀ t : integerDenominators S, IsUnit (algebraMap S (Module.End S N) t))
    {f g : (parameterRationalModules S param).obj M ⟶ N}
    (hfg : (parameterRationalUnit S param).app M ≫ f =
      (parameterRationalUnit S param).app M ≫ g) : f = g := by
  let I := Ideal.span {param}
  let L := Localization (integerDenominators S) ⊗[S] M
  let u := TensorProduct.mk S (Localization (integerDenominators S)) M 1
  let a := AdicCompletion.of I L
  have he : f.hom.comp a = g.hom.comp a := by
    apply IsLocalizedModule.ext (integerDenominators S) u hN
    exact congrArg ModuleCat.Hom.hom hfg
  apply ModuleCat.hom_ext
  ext x
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.zero]
  let x' : AdicCompletion I L := x
  obtain ⟨y,hy⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I L n x')
  have hx : x' - a y ∈ (AdicCompletion.eval I L n).ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.eval_of]
    exact hy.symm
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton param)] at hx
  obtain ⟨z,hz⟩ := (mem_principal_pow param n _).mp hx
  let f' : AdicCompletion I L →ₗ[S] N := f.hom
  let g' : AdicCompletion I L →ₗ[S] N := g.hom
  have hdiff : f' (x' - a y) - g' (x' - a y) = f' (param ^ n • z) - g' (param ^ n • z) :=
    congrArg (fun w ↦ f' w - g' w) hz
  rw [map_sub, map_sub, map_smul, map_smul, ← smul_sub] at hdiff
  have h0 := LinearMap.congr_fun he y
  refine (mem_principal_pow param n _).mpr ⟨f.hom z - g.hom z, ?_⟩
  calc
    f.hom x - g.hom x = (f.hom x - f.hom (a y)) - (g.hom x - g.hom (a y)) := by
      change f.hom (a y) = g.hom (a y) at h0
      rw [h0]
      abel
    _ = _ := hdiff

end RationalMapExt

section RationalSeries

universe u
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra B R]
variable {ι : Type} [Fintype ι]
local notation "PS" => PowerSeries B
local notation "T" => Localization (integerDenominators R)
local notation "h" => PowerSeries.X (R := B)
local notation "I" => Ideal.span {h}
local notation "U" => (ι → PowerSeries R)
local notation "V" => (ι → PowerSeries T)

/-- Every element of the integer denominator submonoid is the image of a positive integer. -/
private theorem integerDenominators_nat {A : Type u} [CommRing A] (t : integerDenominators A) :
    ∃ n : ℕ, n ≠ 0 ∧ (t : A) = (n : A) := by
  obtain ⟨n, hn, he⟩ := Submonoid.mem_map.mp t.property
  exact ⟨n, mem_nonZeroDivisors_iff_ne_zero.mp hn, he.symm⟩

/-- A positive integer belongs to the denominator submonoid. -/
private theorem nat_mem_integerDenominators {A : Type u} [CommRing A] {n : ℕ} (hn : n ≠ 0) :
    (n : A) ∈ integerDenominators A :=
  Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn, rfl⟩

/-- A positive integer is a unit in the rationalization of a ring. -/
theorem rational_nat_isUnit {A : Type u} [CommRing A] {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : Localization (integerDenominators A)) := by
  rw [← map_natCast (algebraMap A (Localization (integerDenominators A)))]
  exact IsLocalization.map_units (Localization (integerDenominators A))
    ⟨(n : A), nat_mem_integerDenominators hn⟩

/-- Coefficientwise localization of a finite family of formal series. -/
def seriesToRational : U →ₗ[PS] V where
  toFun a i := (a i).map (algebraMap R T)
  map_add' a b := funext fun i ↦ map_add _ _ _
  map_smul' s a := by
    funext i
    change PowerSeries.map (algebraMap R T) (PowerSeries.map (algebraMap B R) s * a i) =
      PowerSeries.map (algebraMap B T) s * PowerSeries.map (algebraMap R T) (a i)
    rw [map_mul]
    congr 1

/-- The values of coefficientwise localization are given by the series map. -/
theorem seriesToRational_apply (x : U) (i : ι) :
    seriesToRational (B := B) x i = PowerSeries.map (algebraMap R T) (x i) := by rfl

/-- Integer denominators act invertibly on families of series over a rationalized coefficient ring. -/
theorem rationalSeries_units (t : integerDenominators PS) :
    IsUnit (algebraMap PS (Module.End PS V) t) := by
  obtain ⟨n, hn, he⟩ := integerDenominators_nat t
  rw [he]
  apply (Module.End.isUnit_iff _).mpr
  have hu : IsUnit (n : PowerSeries T) := by
    rw [← map_natCast (PowerSeries.C (R := T))]
    exact (rational_nat_isUnit (A := R) hn).map PowerSeries.C
  change Function.Bijective (fun x : V ↦ (n : PS) • x)
  have hh : ∀ x : V, (n : PS) • x = (n : PowerSeries T) • x := by
    intro x
    funext i
    change PowerSeries.map (algebraMap B T) (n : PS) * x i = (n : PowerSeries T) * x i
    rw [map_natCast]
  simp only [hh]
  exact hu.smul_bijective

private def localizedSeriesToRational :
    Localization (integerDenominators PS) ⊗[PS] U →ₗ[PS] V :=
  IsLocalizedModule.lift (integerDenominators PS)
    (TensorProduct.mk PS (Localization (integerDenominators PS)) U 1)
    (seriesToRational (B := B) (R := R) (ι := ι)) (rationalSeries_units (B := B) (R := R) (ι := ι))

private theorem localizedSeriesToRational_unit (x : U) :
    localizedSeriesToRational (B := B) (1 ⊗ₜ[PS] x) = seriesToRational (B := B) x :=
  LinearMap.congr_fun (IsLocalizedModule.lift_comp _ _ _ (rationalSeries_units (B := B) (R := R) (ι := ι))) x

private theorem series_mem_pow {A : Type u} [CommRing A] [Algebra B A] (n : ℕ)
    (x : ι → PowerSeries A) :
    x ∈ (I ^ n • ⊤ : Submodule PS (ι → PowerSeries A)) ↔
      ∀ i k, k < n → PowerSeries.coeff k (x i) = 0 := by
  rw [mem_principal_pow]
  constructor
  · rintro ⟨y,rfl⟩ i k hk
    change PowerSeries.coeff k (PowerSeries.map (algebraMap B A) (h ^ n) * y i) = 0
    rw [map_pow, PowerSeries.map_X]
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) k hk
  · intro hx
    choose y hy using fun i ↦ PowerSeries.X_pow_dvd_iff.mpr (hx i)
    refine ⟨y, funext fun i ↦ ?_⟩
    change x i = PowerSeries.map (algebraMap B A) (h ^ n) * y i
    rw [map_pow, PowerSeries.map_X]
    exact hy i

private theorem seriesToRational_saturated
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) (n : ℕ) (x : U)
    (hx : seriesToRational (B := B) x ∈ (I ^ n • ⊤ : Submodule PS V)) :
    x ∈ (I ^ n • ⊤ : Submodule PS U) := by
  have hi : Function.Injective (algebraMap R T) := by
    apply IsLocalization.injective (M := integerDenominators R) T
    intro t ht
    obtain ⟨m, hm, he⟩ := integerDenominators_nat (⟨t, ht⟩ : integerDenominators R)
    change t = (m : R) at he
    rw [he]
    exact isRegular_iff_mem_nonZeroDivisors.mp (⟨hR m hm, fun x y he ↦ hR m hm (by simpa only [smul_eq_mul, mul_comm (m : R)] using he)⟩ : IsRegular (m : R))
  rw [series_mem_pow] at hx ⊢
  intro i k hk
  apply hi
  rw [map_zero]
  have hh := hx i k hk
  change PowerSeries.coeff k (PowerSeries.map (algebraMap R T) (x i)) = 0 at hh
  rw [PowerSeries.coeff_map] at hh
  exact hh

private theorem localizedSeries_saturated
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) (n : ℕ)
    (x : Localization (integerDenominators PS) ⊗[PS] U)
    (hx : localizedSeriesToRational x ∈ (I ^ n • ⊤ : Submodule PS V)) :
    x ∈ (I ^ n • ⊤ : Submodule PS (Localization (integerDenominators PS) ⊗[PS] U)) := by
  let f := TensorProduct.mk PS (Localization (integerDenominators PS)) U 1
  obtain ⟨⟨a,t⟩, ha⟩ := IsLocalizedModule.surj (integerDenominators PS) f x
  have ha' : (t : PS) • x = (1 : Localization (integerDenominators PS)) ⊗ₜ[PS] a := ha
  have hz : seriesToRational (B := B) a ∈ (I ^ n • ⊤ : Submodule PS V) := by
    rw [← localizedSeriesToRational_unit, ← ha', map_smul]
    exact Submodule.smul_mem _ _ hx
  obtain ⟨y,hy⟩ := (mem_principal_pow h n a).mp (seriesToRational_saturated hR n a hz)
  obtain ⟨z,hz⟩ := ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f t)).surjective (f y)
  refine (mem_principal_pow h n x).mpr ⟨z, ?_⟩
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f t)).injective
  change (t : PS) • x = (t : PS) • (h ^ n • z)
  rw [ha', smul_comm (t : PS) (h ^ n), show (t : PS) • z = f y from hz, ← map_smul, ← hy]
  rfl

private theorem localizedSeries_dense :
    Function.Surjective ((I • ⊤ : Submodule PS V).mkQ ∘ₗ
      localizedSeriesToRational (B := B) (R := R) (ι := ι)) := by
  intro q
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (integerDenominators R)
    (fun i : ι ↦ PowerSeries.constantCoeff (y i))
  obtain ⟨n, hn, he⟩ := integerDenominators_nat b
  choose a ha using hb
  let t : integerDenominators PS := ⟨(n : PS), nat_mem_integerDenominators hn⟩
  let f := TensorProduct.mk PS (Localization (integerDenominators PS)) U 1
  let x : U := fun i ↦ PowerSeries.C (a i)
  let v := localizedSeriesToRational (B := B) (R := R) (ι := ι)
  obtain ⟨z,hz⟩ := ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f t)).surjective (f x)
  have hz' : (n : PS) • v z = seriesToRational (B := B) x := by
    rw [← map_smul]
    exact (congrArg v (show (n : PS) • z = f x from hz)).trans (localizedSeriesToRational_unit x)
  refine ⟨z, Submodule.Quotient.eq _ |>.mpr ?_⟩
  change v z - y ∈ (I • ⊤ : Submodule PS V)
  rw [← pow_one I, series_mem_pow]
  intro i k hk
  have hk' : k = 0 := by omega
  subst k
  rw [PowerSeries.coeff_zero_eq_constantCoeff, Pi.sub_apply, map_sub, sub_eq_zero]
  apply (rational_nat_isUnit (A := R) hn).mul_left_cancel
  have hh := congrArg (fun w : V ↦ PowerSeries.constantCoeff (w i)) hz'
  change PowerSeries.constantCoeff (PowerSeries.map (algebraMap B T) (n : PS) * (v z) i) =
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap R T) (PowerSeries.C (a i))) at hh
  rw [map_natCast, map_mul, map_natCast, PowerSeries.map_C, PowerSeries.constantCoeff_C] at hh
  have hh' := ha i
  change algebraMap R T (a i) = (b : R) • PowerSeries.constantCoeff (y i) at hh'
  rw [he, Algebra.smul_def, map_natCast] at hh'
  exact hh.trans hh'

/-- Families of series over a rationalized coefficient ring are complete in the series variable. -/
theorem rationalSeries_complete :
    IsAdicComplete I V := by
  have hc : IsAdicComplete I (PowerSeries T) := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := PowerSeries T), Ideal.map_span, Set.image_singleton]
    have hX : algebraMap PS (PowerSeries T) h = PowerSeries.X := PowerSeries.map_X _
    rw [hX]
    infer_instance
  exact @IsAdicComplete.pi PS _ I ι (fun _ ↦ PowerSeries T) _ _ (by infer_instance) (fun _ ↦ hc)

/-- Paper: Complete (III.4.1.2.2), p. 305. The parameter-completed rationalization
of a finite family of series over a ring with no nonzero integer torsion is the
family of formal series over its rationalization. -/
def rationalSeriesEquiv
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    (parameterRationalModules PS h).obj (ModuleCat.of PS U) ≃ₗ[PS] V := by
  let v := localizedSeriesToRational (B := B) (R := R) (ι := ι)
  have hb : Function.Bijective (AdicCompletion.map I v) :=
    ⟨AdicCompletion.map_injective_of_comap_pow_smul_top_le (k := 0)
      (fun n x hx ↦ localizedSeries_saturated hR n x hx),
      AdicCompletion.map_surjective_of_mkQ_comp_surjective localizedSeries_dense⟩
  let : IsAdicComplete I V := rationalSeries_complete
  exact ((LinearEquiv.ofBijective _ hb).restrictScalars PS).trans (AdicCompletion.ofLinearEquiv I V).symm

/-- The rational series equivalence takes the canonical map to coefficientwise localization. -/
theorem rationalSeriesEquiv_unit
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) (x : U) :
    rationalSeriesEquiv (B := B) hR ((parameterRationalUnit PS h).app (ModuleCat.of PS U) x) =
      seriesToRational (B := B) x := by
  let : IsAdicComplete I V := rationalSeries_complete
  change (AdicCompletion.ofLinearEquiv I V).symm
    (AdicCompletion.map I localizedSeriesToRational (AdicCompletion.of I _ (1 ⊗ₜ[PS] x))) = _
  rw [AdicCompletion.map_of, localizedSeriesToRational_unit]
  exact LinearEquiv.symm_apply_apply _ _

end RationalSeries

section ArithmeticCochains

universe u
variable {S : Type u} [CommRing S] (param : S)
variable (K : CochainComplex (ModuleCat.{u} S) ℤ)

/-- Paper: Complete (III.4.1.2.2), p. 305, and (III.4.1.2.9), p. 307.
Rationalization at all nonzero rational integers followed by completion in the parameter. -/
@[expose] def arithmeticRational :=
  ((parameterRationalModules S param).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- Paper: Complete (III.4.1.2.9), p. 307. The product over rational primes
of the termwise prime-adic completions. -/
def arithmeticIntegral :=
  ((primeCompletionModules S).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- Paper: Complete (III.4.1.2.9), p. 307. Parameter-completed
rationalization of the product of the prime-adic completions. -/
def arithmeticOverlap := arithmeticRational param (arithmeticIntegral K)

/-- The canonical map from a complex into its parameter-completed rationalization. -/
@[expose] def arithmeticToRational : K ⟶ arithmeticRational param K :=
  (Functor.mapHomologicalComplexIdIso _ _).inv.app K ≫
    ((parameterRationalUnit S param).mapHomologicalComplex (ComplexShape.up ℤ)).app K

/-- The canonical map from a complex into the product of its prime-adic completions. -/
def arithmeticToIntegral : K ⟶ arithmeticIntegral K :=
  (Functor.mapHomologicalComplexIdIso _ _).inv.app K ≫
    ((primeCompletionUnit S).mapHomologicalComplex (ComplexShape.up ℤ)).app K

/-- The map from the rationalized complex to its overlap with the completions. -/
def arithmeticRationalToOverlap : arithmeticRational param K ⟶ arithmeticOverlap param K :=
  ((parameterRationalModules S param).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (arithmeticToIntegral K)

/-- The map from the product of completions to its parameter-completed rationalization. -/
def arithmeticIntegralToOverlap : arithmeticIntegral K ⟶ arithmeticOverlap param K :=
  arithmeticToRational param (arithmeticIntegral K)

private theorem arithmetic_comm :
    arithmeticToRational param K ≫ arithmeticRationalToOverlap param K =
      arithmeticToIntegral K ≫ arithmeticIntegralToOverlap param K := by
  let U := (parameterRationalUnit S param).mapHomologicalComplex (ComplexShape.up ℤ)
  let I := Functor.mapHomologicalComplexIdIso (ModuleCat.{u} S) (ComplexShape.up ℤ)
  let a := arithmeticToIntegral K
  change (I.inv.app K ≫ U.app K) ≫
      ((parameterRationalModules S param).mapHomologicalComplex (ComplexShape.up ℤ)).map a =
      a ≫ I.inv.app (arithmeticIntegral K) ≫ U.app (arithmeticIntegral K)
  rw [Category.assoc, ← U.naturality a]
  exact (I.inv.naturality_assoc a (U.app (arithmeticIntegral K))).symm

/-- Paper: Complete (III.4.1.2.9), p. 307. The arithmetic square as a sequence of cochain
complexes, using the product of the rational-prime completions and completing rationalized
terms in the parameter. -/
private def arithmeticSquare : ShortComplex (CochainComplex (ModuleCat.{u} S) ℤ) :=
  ShortComplex.mk
    (biprod.lift (arithmeticToRational param K) (arithmeticToIntegral K))
    (biprod.desc (arithmeticRationalToOverlap param K) (-arithmeticIntegralToOverlap param K))
    (by rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, arithmetic_comm, sub_self])

/-- Termwise exactness of the arithmetic square gives a short exact sequence of complexes. -/
private theorem arithmeticSquare_shortExact
    (hc : ∀ i, IsAdicComplete (Ideal.span {param}) (K.X i))
    (hr : ∀ i, IsSMulRegular (K.X i) param)
    (hp : ∀ i (n m : ℕ), m ≠ 0 →
      IsSMulRegular (K.X i ⧸ ((Ideal.span {param}) ^ n • ⊤ : Submodule S (K.X i))) (m : S)) :
    (arithmeticSquare param K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  let Q := arithmeticRational param K
  let P := arithmeticIntegral K
  let e := biprodXIso Q P i
  let R := arithmeticSquare param K
  let R' := arithmeticModuleSquare S param (K.X i)
  let z : R.map (eval _ (ComplexShape.up ℤ) i) ≅ R' :=
    ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by
      change 𝟙 (K.X i) ≫ biprod.lift ((parameterRationalUnit S param).app (K.X i))
        ((primeCompletionUnit S).app (K.X i)) =
          (biprod.lift (arithmeticToRational param K) (arithmeticToIntegral K)).f i ≫ e.hom
      rw [Category.id_comp]
      apply biprod.hom_ext
      · change biprod.lift _ _ ≫ biprod.fst =
          (biprod.lift (arithmeticToRational param K) (arithmeticToIntegral K)).f i ≫ e.hom ≫ biprod.fst
        erw [biprod.lift_fst, biprodXIso_hom_fst, biprod_lift_fst_f]
        rfl
      · change biprod.lift _ _ ≫ biprod.snd =
          (biprod.lift (arithmeticToRational param K) (arithmeticToIntegral K)).f i ≫ e.hom ≫ biprod.snd
        erw [biprod.lift_snd, biprodXIso_hom_snd, biprod_lift_snd_f]
        rfl) (by
      change e.hom ≫ biprod.desc _ _ =
        (biprod.desc (arithmeticRationalToOverlap param K) (-arithmeticIntegralToOverlap param K)).f i ≫
          𝟙 ((arithmeticOverlap param K).X i)
      rw [Category.comp_id]
      apply biprodX_ext_from
      · erw [← inl_biprodXIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
          biprod.inl_desc, inl_biprodXIso_inv, biprod_inl_desc_f]
        rfl
      · erw [← inr_biprodXIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
          biprod.inr_desc, inr_biprodXIso_inv, biprod_inr_desc_f]
        rfl)
  exact (ShortComplex.shortExact_iff_of_iso z).mpr
    (arithmeticModuleSquare_shortExact S param (K.X i) (hc i) (hr i) (hp i))

/-- Multiplication by the parameter is regular on both middle and overlap terms of the
arithmetic sequence when it is regular on the original terms and every prime is regular
modulo the parameter. -/
private theorem arithmeticSquare_regular
    (hr : ∀ i, IsSMulRegular (K.X i) param)
    (hp : ∀ i (p : {n : ℕ // n.Prime}),
      IsSMulRegular (K.X i ⧸ (Ideal.span {param} • ⊤ : Submodule S (K.X i))) (p.val : S)) :
    (∀ i, IsSMulRegular ((arithmeticSquare param K).X₂.X i) param) ∧
      ∀ i, IsSMulRegular ((arithmeticSquare param K).X₃.X i) param := by
  have hQ (i : ℤ) : IsSMulRegular ((arithmeticRational param K).X i) param :=
    parameterRationalModules_regular S _ param (hr i)
  have hI (i : ℤ) : IsSMulRegular ((arithmeticIntegral K).X i) param :=
    primeCompletionModules_regular S _ param (hr i) (hp i)
  refine ⟨fun i ↦ ?_, fun i ↦ parameterRationalModules_regular S _ param (hI i)⟩
  let e := (biprodXIso (arithmeticRational param K) (arithmeticIntegral K) i) ≪≫
      ModuleCat.biprodIsoProd ((arithmeticRational param K).X i) ((arithmeticIntegral K).X i)
  apply (e.toLinearEquiv.isSMulRegular_congr _).mpr
  intro x y he
  exact Prod.ext (hQ i (congrArg Prod.fst he)) (hI i (congrArg Prod.snd he))

end ArithmeticCochains
open CochainComplex HomComplex
attribute [local instance] HasDerivedCategory.standard

section Cocone

universe u
variable {S : Type u} [CommRing S]
variable (r : ShortComplex (CochainComplex (ModuleCat.{u} S) ℤ))

private theorem cocone_regular (h : S) (hX : ∀ i, IsSMulRegular (r.X₂.X i) h)
    (hY : ∀ i, IsSMulRegular (r.X₃.X i) h) (i : ℤ) :
    IsSMulRegular ((mappingCocone r.g).X i) h := by
  intro x y he
  change h • x = h • y at he
  let j := i + (-1)
  let π₁ := (mappingCocone.fst r.g).f i
  let π₂ := (mappingCocone.snd r.g).v i j rfl
  have h₁ : π₁ x = π₁ y := hX i (by
    change h • π₁ x = h • π₁ y
    rw [← map_smul π₁.hom, ← map_smul π₁.hom, he])
  have h₂ : π₂ x = π₂ y := hY j (by
    change h • π₂ x = h • π₂ y
    rw [← map_smul π₂.hom, ← map_smul π₂.hom, he])
  have hid := mappingCocone.id_X r.g i j rfl
  have e (z : (mappingCocone r.g).X i) :
      (mappingCocone.inl r.g).v i i (add_zero i) (π₁ z) +
        (mappingCocone.inr r.g).val.v j i (by dsimp only [j]; omega) (π₂ z) = z :=
    congrArg (fun f : (mappingCocone r.g).X i ⟶ (mappingCocone r.g).X i ↦ f z) hid
  exact (e x).symm.trans (by rw [h₁, h₂, e])

end Cocone

section AdicQuotients
universe u
variable {S : Type u} [CommRing S] (I : Ideal S)

private def powQuotientModules (n : ℕ) : ModuleCat.{u} S ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (M ⧸ (I ^ n • ⊤ : Submodule S M))
  map f := ModuleCat.ofHom ((f.hom.reduceModIdeal (I ^ n)).restrictScalars S)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

private instance powQuotientModules_additive (n : ℕ) : (powQuotientModules I n).Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule S Y)) (f.hom y + g.hom y) =
      Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule S Y)) (f.hom y) +
        Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule S Y)) (g.hom y)
    exact map_add (Submodule.mkQ (I ^ n • ⊤ : Submodule S Y)) _ _

private def powQuotientUnit (n : ℕ) : 𝟭 (ModuleCat.{u} S) ⟶ powQuotientModules I n where
  app M := ModuleCat.ofHom (Submodule.mkQ (I ^ n • ⊤ : Submodule S M))
  naturality M N f := by
    apply ModuleCat.hom_ext
    rfl

private def powQuotientTransition {m n : ℕ} (hmn : m ≤ n) :
    powQuotientModules I n ⟶ powQuotientModules I m where
  app M := ModuleCat.ofHom (Submodule.factorPow I M hmn)
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- Termwise quotient of a complex by the specified power of an ideal. -/
def powQuotientComplex (n : ℕ) (W : CochainComplex (ModuleCat.{u} S) ℤ) :=
  ((powQuotientModules I n).mapHomologicalComplex (ComplexShape.up ℤ)).obj W

/-- The canonical map to the termwise quotient of a complex. -/
def powQuotientComplexUnit (n : ℕ) (W : CochainComplex (ModuleCat.{u} S) ℤ) :
    W ⟶ powQuotientComplex I n W :=
  (Functor.mapHomologicalComplexIdIso _ _).inv.app W ≫
    ((powQuotientUnit I n).mapHomologicalComplex (ComplexShape.up ℤ)).app W

/-- The transition map between termwise quotients at two precisions. -/
def powQuotientComplexTransition {m n : ℕ} (hmn : m ≤ n)
    (W : CochainComplex (ModuleCat.{u} S) ℤ) :
    powQuotientComplex I n W ⟶ powQuotientComplex I m W :=
  ((powQuotientTransition I hmn).mapHomologicalComplex (ComplexShape.up ℤ)).app W

private theorem powQuotientComplexUnit_f (n : ℕ) (W : CochainComplex (ModuleCat.{u} S) ℤ)
    (i : ℤ) : (powQuotientComplexUnit I n W).f i = (powQuotientUnit I n).app (W.X i) := rfl

private theorem compatibleCochainMaps_lift
    {K W : CochainComplex (ModuleCat.{u} S) ℤ}
    (hc : ∀ i, IsAdicComplete I (W.X i))
    (a : ∀ n : ℕ, K ⟶ powQuotientComplex I n W)
    (ha : ∀ m n (hmn : m ≤ n), a n ≫ powQuotientComplexTransition I hmn W = a m) :
    ∃ l : K ⟶ W, ∀ n, l ≫ powQuotientComplexUnit I n W = a n := by
  let a' (i : ℤ) (n : ℕ) : K.X i →ₗ[S] W.X i ⧸ (I ^ n • ⊤ : Submodule S (W.X i)) :=
    (a n).f i |>.hom
  have ha' (i : ℤ) {m n : ℕ} (hmn : m ≤ n) :
      Submodule.factorPow I (W.X i) hmn ∘ₗ a' i n = a' i m :=
    congrArg (fun f : K ⟶ powQuotientComplex I m W ↦ (f.f i).hom) (ha m n hmn)
  let f (i : ℤ) : K.X i ⟶ W.X i :=
    have := hc i
    ModuleCat.ofHom (IsAdicComplete.lift I (a' i) (ha' i))
  have hf (i : ℤ) (n : ℕ) : f i ≫ (powQuotientUnit I n).app (W.X i) = (a n).f i := by
    have := hc i
    exact congrArg ModuleCat.ofHom (IsAdicComplete.mkQ_comp_lift (I := I) (ha' i) n)
  let l : K ⟶ W :=
    { f := f
      comm' := fun i j hij ↦ by
        have := (hc j).toIsHausdorff
        apply ModuleCat.hom_ext
        apply DFunLike.coe_injective
        apply IsHausdorff.funext I
        intro n x
        have he :
            (f i ≫ W.d i j) ≫ (powQuotientUnit I n).app (W.X j) =
              (K.d i j ≫ f j) ≫ (powQuotientUnit I n).app (W.X j) := by
          have hn : W.d i j ≫ (powQuotientUnit I n).app (W.X j) =
              (powQuotientUnit I n).app (W.X i) ≫ (powQuotientModules I n).map (W.d i j) :=
            (powQuotientUnit I n).naturality (W.d i j)
          rw [Category.assoc, hn, ← Category.assoc, hf, Category.assoc, hf]
          exact (a n).comm i j
        exact congrArg (fun m : K.X i ⟶ (powQuotientModules I n).obj (W.X j) ↦ m x) he }
  refine ⟨l, fun n ↦ ?_⟩
  ext i : 1
  exact hf i n

end AdicQuotients

section FirstQuotient
universe u
variable {S B : Type u} [CommRing S] [CommRing B] (q : S →+* B) (param : S)
local notation "I" => Ideal.span (Singleton.singleton param)
local notation "E" => ModuleCat.extendScalars q

private theorem powQuotientUnit_map_isIso (surj : Function.Surjective q)
    (ker : RingHom.ker q = I) (M : ModuleCat.{u} S) :
    IsIso ((E).map ((powQuotientUnit I 1).app M)) := by
  let N := (powQuotientModules I 1).obj M
  let π := (powQuotientUnit I 1).app M
  let u := fibreAdjUnit q
  have hM := fibre_unit_exact q param surj ker M
  have hN := fibre_unit_exact q param surj ker N
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  have hzero (x : N) : param • x = 0 := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (I ^ 1 • ⊤ : Submodule S M) x
    change param • (Submodule.Quotient.mk y : M ⧸ (I ^ 1 • ⊤ : Submodule S M)) = 0
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [pow_one]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self param) trivial
  have hcomm (x : M) : ((E).map π) (u.app M x) = u.app N (π x) :=
    congrArg (fun f : M ⟶ (ModuleCat.restrictScalars q).obj ((E).obj N) ↦ f x) (u.naturality π)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero ((E).map π).hom).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := hM.2 x
    have hz : u.app N (π z) = 0 := (hcomm z).symm.trans hx
    obtain ⟨w,hw⟩ := (hN.1 (π z)).mp hz
    have hz' : π z = 0 := hw.symm.trans (hzero w)
    have hz'' : z ∈ (I ^ 1 • ⊤ : Submodule S M) := (Submodule.Quotient.mk_eq_zero _).mp hz'
    obtain ⟨v,hv⟩ := (mem_principal_pow param 1 z).mp hz''
    exact (hM.1 z).mpr ⟨v, by rw [pow_one] at hv; exact hv.symm⟩
  · intro x
    obtain ⟨z,rfl⟩ := hN.2 x
    obtain ⟨w,rfl⟩ := hπ z
    exact ⟨u.app M w, hcomm w⟩

private theorem powQuotientComplexUnit_map_isIso (surj : Function.Surjective q)
    (ker : RingHom.ker q = I) (W : CochainComplex (ModuleCat.{u} S) ℤ) :
    IsIso (((E).mapHomologicalComplex (ComplexShape.up ℤ)).map (powQuotientComplexUnit I 1 W)) := by
  let Eℤ := (E).mapHomologicalComplex (ComplexShape.up ℤ)
  have (i : ℤ) : IsIso ((Eℤ.map (powQuotientComplexUnit I 1 W)).f i) := by
    rw [Functor.mapHomologicalComplex_map_f, powQuotientComplexUnit_f]
    exact powQuotientUnit_map_isIso q param surj ker (W.X i)
  exact HomologicalComplex.Hom.isIso_of_components _

end FirstQuotient

section CoconeCompleteness

universe u
variable {S : Type u} [CommRing S] (param : S)
local notation "I" => Ideal.span (Singleton.singleton param)

private theorem principal_prod_smodEq {M N : Type u} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (n : ℕ) (x y : M × N) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule S (M × N))] ↔
      x.1 ≡ y.1 [SMOD (I ^ n • ⊤ : Submodule S M)] ∧
      x.2 ≡ y.2 [SMOD (I ^ n • ⊤ : Submodule S N)] := by
  rw [SModEq.sub_mem, SModEq.sub_mem, SModEq.sub_mem]
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (mem_principal_pow param n (x-y)).mp hx
    exact ⟨(mem_principal_pow param n _).mpr ⟨z.1,congrArg Prod.fst hz⟩,
      (mem_principal_pow param n _).mpr ⟨z.2,congrArg Prod.snd hz⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨z,hz⟩ := (mem_principal_pow param n _).mp hx
    obtain ⟨w,hw⟩ := (mem_principal_pow param n _).mp hy
    exact (mem_principal_pow param n _).mpr ⟨(z,w),Prod.ext hz hw⟩

private theorem principal_prod_complete {M N : Type u} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N]
    (hM : IsAdicComplete I M) (hN : IsAdicComplete I N) :
    IsAdicComplete I (M × N) where
  toIsHausdorff := ⟨fun x hx ↦ Prod.ext
    (IsHausdorff.haus hM.toIsHausdorff x.1 fun n ↦ (principal_prod_smodEq param n x 0).mp (hx n) |>.1)
    (IsHausdorff.haus hN.toIsHausdorff x.2 fun n ↦ (principal_prod_smodEq param n x 0).mp (hx n) |>.2)⟩
  toIsPrecomplete := ⟨fun f hf ↦ by
    obtain ⟨a,ha⟩ := IsPrecomplete.prec hM.toIsPrecomplete (f := fun n ↦ (f n).1)
      (fun {m n} hm ↦ (principal_prod_smodEq param m (f m) (f n)).mp (hf hm) |>.1)
    obtain ⟨b,hb⟩ := IsPrecomplete.prec hN.toIsPrecomplete (f := fun n ↦ (f n).2)
      (fun {m n} hm ↦ (principal_prod_smodEq param m (f m) (f n)).mp (hf hm) |>.2)
    exact ⟨(a,b), fun n ↦ (principal_prod_smodEq param n (f n) (a,b)).mpr ⟨ha n,hb n⟩⟩⟩

private theorem moduleBiprod_complete (M N : ModuleCat.{u} S)
    (hM : IsAdicComplete I M) (hN : IsAdicComplete I N) :
    IsAdicComplete I (M ⊞ N : ModuleCat.{u} S) := by
  have := principal_prod_complete param hM hN
  exact IsAdicComplete.of_linearEquiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm

private theorem cocone_complete {r : ShortComplex (CochainComplex (ModuleCat.{u} S) ℤ)}
    (hX : ∀ i, IsAdicComplete I (r.X₂.X i))
    (hY : ∀ i, IsAdicComplete I (r.X₃.X i)) (i : ℤ) :
    IsAdicComplete I ((mappingCocone r.g).X i) := by
  let j := i + (-1)
  let π₁ := (mappingCocone.fst r.g).f i
  let π₂ := (mappingCocone.snd r.g).v i j rfl
  let ι₁ := (mappingCocone.inl r.g).v i i (add_zero i)
  let ι₂ := (mappingCocone.inr r.g).val.v j i (by dsimp only [j]; omega)
  let e : (mappingCocone r.g).X i ≅ r.X₂.X i ⊞ r.X₃.X j :=
    { hom := biprod.lift π₁ π₂
      inv := biprod.desc ι₁ ι₂
      hom_inv_id := by
        rw [biprod.lift_desc]
        exact mappingCocone.id_X r.g i j rfl
      inv_hom_id := by
        apply biprod.hom_ext
        · apply biprod.hom_ext'
          · simp only [Category.assoc, biprod.lift_fst, biprod.inl_desc_assoc,
              Category.id_comp, biprod.inl_fst]
            exact mappingCocone.inl_v_fst_f r.g i
          · simp only [Category.assoc, biprod.lift_fst, biprod.inr_desc_assoc,
              Category.id_comp, biprod.inr_fst]
            exact mappingCocone.inr_v_fst_f r.g j i (by dsimp only [j]; omega)
        · apply biprod.hom_ext'
          · simp only [Category.assoc, biprod.lift_snd, biprod.inl_desc_assoc,
              Category.id_comp, biprod.inl_snd]
            exact mappingCocone.inl_v_snd_v r.g i j rfl
          · simp only [Category.assoc, biprod.lift_snd, biprod.inr_desc_assoc,
              Category.id_comp, biprod.inr_snd]
            exact mappingCocone.inr_v_snd_v r.g j i (by dsimp only [j]; omega) }
  have := moduleBiprod_complete param (r.X₂.X i) (r.X₃.X j) (hX i) (hY j)
  exact IsAdicComplete.of_linearEquiv e.toLinearEquiv.symm

private theorem arithmeticSquare_complete (L : CochainComplex (ModuleCat.{u} S) ℤ)
    (hc : ∀ i, IsAdicComplete I (L.X i))
    (hr : ∀ i, IsSMulRegular (L.X i) param)
    (hp : ∀ i (n m : ℕ), m ≠ 0 →
      IsSMulRegular (L.X i ⧸ (I ^ n • ⊤ : Submodule S (L.X i))) (m : S)) :
    (∀ i, IsAdicComplete I ((arithmeticSquare param L).X₂.X i)) ∧
      (∀ i, IsAdicComplete I ((arithmeticSquare param L).X₃.X i)) := by
  let Q := arithmeticRational param L
  let P := arithmeticIntegral L
  have hQ (i : ℤ) : IsAdicComplete I (Q.X i) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton param)
  have hP (i : ℤ) : IsAdicComplete I (P.X i) :=
    prime_product_parameter_complete param (hc i) (hr i) (hp i)
  refine ⟨fun i ↦ ?_, fun i ↦ AdicCompletion.isAdicComplete (Submodule.fg_span_singleton param)⟩
  have := moduleBiprod_complete param (Q.X i) (P.X i) (hQ i) (hP i)
  exact IsAdicComplete.of_linearEquiv (biprodXIso Q P i).toLinearEquiv.symm

end CoconeCompleteness

section FiniteCoconeDescent

open CochainComplex.DerivedExtensionScalars
universe u
variable {S B : Type u} [CommRing S] [CommRing B] (q : S →+* B) (param : S)
local notation "E" => ModuleCat.extendScalars q
local notation "Eℤ" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
variable {K : CochainComplex (ModuleCat.{u} S) ℤ}

private theorem derived_cocone_map_descent
    (r : ShortComplex (CochainComplex (ModuleCat.{u} S) ℤ))
    (l : K ⟶ mappingCocone r.g)
    (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {param})
    (hr : IsRegular param) (hex : r.ShortExact)
    (hL : ∀ i, IsSMulRegular (r.X₁.X i) param)
    (hW : ∀ i, IsSMulRegular ((mappingCocone r.g).X i) param)
    (α : (Eℤ).obj K ⟶ (Eℤ).obj r.X₁)
    (hlmap : (Eℤ).map l = α ≫ (Eℤ).map (mappingCocone.liftShortComplex r)) :
    let F := totalDerivedExtensionScalars.{u,u,0} q
    ∃ φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj r.X₁,
      F.functor.map φ ≫ F.comparison.app r.X₁ =
        F.comparison.app K ≫ DerivedCategory.Q.map α ∧
      φ ≫ DerivedCategory.Q.map (mappingCocone.liftShortComplex r) = DerivedCategory.Q.map l := by
  let F := totalDerivedExtensionScalars.{u,u,0} q
  let k := mappingCocone.liftShortComplex r
  let W := mappingCocone r.g
  have : QuasiIso k := mappingCocone.quasiIso_lift_of_shortExact hex
  have hcmpL : IsIso (F.comparison.app r.X₁) := fibre_quotient_comparison_isIso q param hs hk _ hL hr
  have hcmpW : IsIso (F.comparison.app W) :=
    fibre_quotient_comparison_isIso q param hs hk _ hW hr
  have hcomm : F.functor.map (DerivedCategory.Q.map k) ≫ F.comparison.app W =
      F.comparison.app r.X₁ ≫ DerivedCategory.Q.map ((Eℤ).map k) := F.comparison.naturality k
  have : IsIso (F.comparison.app r.X₁ ≫ DerivedCategory.Q.map ((Eℤ).map k)) := by
    rw [← hcomm]
    exact IsIso.comp_isIso' (F.functor.map_isIso (DerivedCategory.Q.map k)) hcmpW
  have : IsIso (DerivedCategory.Q.map ((Eℤ).map k)) :=
    IsIso.of_isIso_comp_left (F.comparison.app r.X₁) _
  let φ := DerivedCategory.Q.map l ≫ inv (DerivedCategory.Q.map k)
  have hφ : φ ≫ DerivedCategory.Q.map k = DerivedCategory.Q.map l := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨φ, (cancel_mono (DerivedCategory.Q.map ((Eℤ).map k))).mp ?_, hφ⟩
  change (F.functor.map φ ≫ F.comparison.app r.X₁) ≫ DerivedCategory.Q.map ((Eℤ).map k) =
    (F.comparison.app K ≫ DerivedCategory.Q.map α) ≫ DerivedCategory.Q.map ((Eℤ).map k)
  erw [Category.assoc, ← hcomm, ← Category.assoc, ← F.functor.map_comp, hφ]
  have hlcomm := F.comparison.naturality l
  change F.functor.map (DerivedCategory.Q.map l) ≫ F.comparison.app W =
      F.comparison.app K ≫ DerivedCategory.Q.map ((Eℤ).map l) at hlcomm
  erw [hlcomm, hlmap, DerivedCategory.Q.map_comp, Category.assoc]
  rfl

/-- Paper: Complete (III.4.1.2.9), p. 307. The shifted cone of the difference
map in the arithmetic sequence. -/
def arithmeticCocone (L : CochainComplex (ModuleCat.{u} S) ℤ) :=
  mappingCocone (arithmeticSquare param L).g

/-- The canonical map from the original complex to the arithmetic cocone. -/
def arithmeticCoconeUnit (L : CochainComplex (ModuleCat.{u} S) ℤ) :
    L ⟶ arithmeticCocone param L :=
  mappingCocone.liftShortComplex (arithmeticSquare param L)

/-- The rational component of the arithmetic cocone. -/
def arithmeticCoconeRationalProjection (L : CochainComplex (ModuleCat.{u} S) ℤ) :
    arithmeticCocone param L ⟶ arithmeticRational param L :=
  mappingCocone.fst (arithmeticSquare param L).g ≫ biprod.fst

/-- The induced map of termwise quotient complexes. -/
def powQuotientComplexMap (I : Ideal S) (n : ℕ)
    {K L : CochainComplex (ModuleCat.{u} S) ℤ} (f : K ⟶ L) :
    powQuotientComplex I n K ⟶ powQuotientComplex I n L :=
  ((powQuotientModules I n).mapHomologicalComplex (ComplexShape.up ℤ)).map f

private theorem powQuotientComplexUnit_naturality (I : Ideal S) (n : ℕ)
    {K L : CochainComplex (ModuleCat.{u} S) ℤ} (f : K ⟶ L) :
    f ≫ powQuotientComplexUnit I n L =
      powQuotientComplexUnit I n K ≫ powQuotientComplexMap I n f := by
  ext i : 1
  change f.f i ≫ (powQuotientUnit I n).app (L.X i) =
    (powQuotientUnit I n).app (K.X i) ≫ (powQuotientModules I n).map (f.f i)
  exact (powQuotientUnit I n).naturality (f.f i)

private theorem powQuotientComplex_hom_ext (I : Ideal S)
    {K L : CochainComplex (ModuleCat.{u} S) ℤ}
    (hc : ∀ i, IsHausdorff I (L.X i)) {f g : K ⟶ L}
    (hf : ∀ n, f ≫ powQuotientComplexUnit I n L = g ≫ powQuotientComplexUnit I n L) :
    f = g := by
  ext i : 1
  have := hc i
  apply ModuleCat.hom_ext
  apply DFunLike.coe_injective
  apply IsHausdorff.funext I
  intro n x
  exact congrArg (fun m : K ⟶ powQuotientComplex I n L ↦ m.f i x) (hf n)

private theorem arithmeticCoconeUnit_projection (L : CochainComplex (ModuleCat.{u} S) ℤ) :
    arithmeticCoconeUnit param L ≫ arithmeticCoconeRationalProjection param L =
      arithmeticToRational param L := by
  let r := arithmeticSquare param L
  let k := mappingCocone.liftShortComplex r
  have hk : k ≫ mappingCocone.fst r.g = r.f := by
    ext i : 1
    exact mappingCocone.lift_f_fst_f r.g r.f _ _ i
  change k ≫ mappingCocone.fst r.g ≫ biprod.fst = _
  erw [← Category.assoc, hk]
  exact biprod.lift_fst _ _

/-- Paper: Complete (III.4.1.2.9), p. 307. Compatible maps into the finite
quotients of the arithmetic cocone lift to a derived morphism with the prescribed
special fibre and the prescribed rational component. -/
theorem derived_arithmetic_glue_of_finite
    {L : CochainComplex (ModuleCat.{u} S) ℤ}
    (surj : Function.Surjective q) (ker : RingHom.ker q = Ideal.span {param})
    (hreg : IsRegular param)
    (hc : ∀ i, IsAdicComplete (Ideal.span {param}) (L.X i))
    (hr : ∀ i, IsSMulRegular (L.X i) param)
    (hp : ∀ i (n m : ℕ), m ≠ 0 →
      IsSMulRegular (L.X i ⧸ ((Ideal.span {param}) ^ n • ⊤ : Submodule S (L.X i))) (m : S))
    (α : (Eℤ).obj K ⟶ (Eℤ).obj L)
    (a : ∀ n : ℕ, K ⟶ powQuotientComplex (Ideal.span {param}) n (arithmeticCocone param L))
    (ha : ∀ m n (hmn : m ≤ n), a n ≫ powQuotientComplexTransition (Ideal.span {param}) hmn
      (arithmeticCocone param L) = a m)
    (aQ : K ⟶ arithmeticRational param L)
    (hQ : ∀ n, a n ≫ powQuotientComplexMap (Ideal.span {param}) n
      (arithmeticCoconeRationalProjection param L) =
        aQ ≫ powQuotientComplexUnit (Ideal.span {param}) n (arithmeticRational param L))
    (hred : (Eℤ).map (a 1) =
      α ≫ (Eℤ).map (arithmeticCoconeUnit param L ≫
        powQuotientComplexUnit (Ideal.span {param}) 1 (arithmeticCocone param L))) :
    let F := totalDerivedExtensionScalars.{u,u,0} q
    ∃ φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L,
      F.functor.map φ ≫ F.comparison.app L =
        F.comparison.app K ≫ DerivedCategory.Q.map α ∧
      φ ≫ DerivedCategory.Q.map (arithmeticToRational param L) = DerivedCategory.Q.map aQ := by
  let r := arithmeticSquare param L
  let W := arithmeticCocone param L
  let k := arithmeticCoconeUnit param L
  let U := powQuotientComplexUnit (Ideal.span {param}) 1 W
  obtain ⟨hX,hY⟩ := arithmeticSquare_complete param L hc hr hp
  obtain ⟨l,hl⟩ := compatibleCochainMaps_lift (Ideal.span {param}) (cocone_complete param hX hY) a ha
  let l' : K ⟶ W := l
  have hl' : l' ≫ U = a 1 := hl 1
  have hU : IsIso ((Eℤ).map U) := powQuotientComplexUnit_map_isIso q param surj ker W
  have hmap : (Eℤ).map l' = α ≫ (Eℤ).map k := by
    apply (cancel_mono ((Eℤ).map U)).mp
    change (Eℤ).map l' ≫ (Eℤ).map U = (α ≫ (Eℤ).map k) ≫ (Eℤ).map U
    rw [← Functor.map_comp, hl', Category.assoc, ← Functor.map_comp]
    exact hred
  have hp' (i : ℤ) (p : {n : ℕ // n.Prime}) :
      IsSMulRegular (L.X i ⧸ (Ideal.span {param} • ⊤ : Submodule S (L.X i))) (p.val : S) := by
    have he := hp i 1 p.val p.property.ne_zero
    erw [pow_one] at he
    exact he
  obtain ⟨hX',hY'⟩ := arithmeticSquare_regular param L hr hp'
  have hproj : l' ≫ arithmeticCoconeRationalProjection param L = aQ := by
    apply powQuotientComplex_hom_ext (Ideal.span {param})
      (fun i ↦ (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton param) :
        IsAdicComplete (Ideal.span {param}) ((arithmeticRational param L).X i)).toIsHausdorff)
    intro n
    have hn : l' ≫ powQuotientComplexUnit (Ideal.span {param}) n W = a n := hl n
    rw [Category.assoc, powQuotientComplexUnit_naturality, ← Category.assoc, hn, hQ]
  obtain ⟨φ,hφ,hk⟩ := derived_cocone_map_descent q param r l' surj ker hreg
    (arithmeticSquare_shortExact param L hc hr hp) hr (cocone_regular r param hX' hY') α hmap
  let φ' : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L := φ
  have hk' : φ' ≫ DerivedCategory.Q.map k = DerivedCategory.Q.map l' := hk
  refine ⟨φ',hφ,?_⟩
  rw [← arithmeticCoconeUnit_projection param L, DerivedCategory.Q.map_comp]
  change φ' ≫ DerivedCategory.Q.map k ≫ DerivedCategory.Q.map (arithmeticCoconeRationalProjection param L) = _
  rw [← Category.assoc, hk', ← DerivedCategory.Q.map_comp, hproj]

end FiniteCoconeDescent

section OverlapLift

universe u
variable {S B : Type u} [CommRing S] [CommRing B]
variable (E : ModuleCat.{u} S ⥤ ModuleCat.{u} B) [E.Additive]
local notation "Eℤ" => E.mapHomologicalComplex (ComplexShape.up ℤ)
variable {K : CochainComplex (ModuleCat.{u} S) ℤ}
variable (r : ShortComplex (CochainComplex (ModuleCat.{u} S) ℤ)) (a : K ⟶ r.X₂)
variable (β : Cochain K r.X₃ (-1))

private theorem cocone_map_lift (hβ : δ (-1) 0 β + Cochain.ofHom (a ≫ r.g) = 0)
    (α : (Eℤ).obj K ⟶ (Eℤ).obj r.X₁)
    (ha : (Eℤ).map a = α ≫ (Eℤ).map r.f)
    (hz : ∀ i j (hij : i + (-1 : ℤ) = j), E.map (β.v i j hij) = 0) :
    (Eℤ).map (mappingCocone.lift r.g a β hβ) =
      α ≫ (Eℤ).map (mappingCocone.liftShortComplex r) := by
  let l := mappingCocone.lift r.g a β hβ
  let k := mappingCocone.liftShortComplex r
  ext i : 1
  let j := i + (-1)
  let π₁ := (mappingCocone.fst r.g).f i
  let π₂ := (mappingCocone.snd r.g).v i j rfl
  let ι₁ := (mappingCocone.inl r.g).v i i (add_zero i)
  let ι₂ := (mappingCocone.inr r.g).val.v j i (by dsimp only [j]; omega)
  have hid : E.map π₁ ≫ E.map ι₁ + E.map π₂ ≫ E.map ι₂ =
      𝟙 (E.obj ((mappingCocone r.g).X i)) := by
    rw [← E.map_comp, ← E.map_comp, ← E.map_add, mappingCocone.id_X, E.map_id]
  have hf : E.map (l.f i) ≫ E.map π₁ = α.f i ≫ E.map (k.f i) ≫ E.map π₁ := by
    rw [← E.map_comp, ← E.map_comp, mappingCocone.lift_f_fst_f]
    have h : k.f i ≫ π₁ = r.f.f i := by
      exact mappingCocone.lift_f_fst_f r.g r.f _ _ i
    rw [h]
    exact congrArg (fun f : (Eℤ).obj K ⟶ (Eℤ).obj r.X₂ ↦ f.f i) ha
  have hs : E.map (l.f i) ≫ E.map π₂ = α.f i ≫ E.map (k.f i) ≫ E.map π₂ := by
    rw [← E.map_comp, ← E.map_comp, mappingCocone.lift_f_snd_v, hz]
    have h : k.f i ≫ π₂ = 0 := by
      exact mappingCocone.lift_f_snd_v r.g r.f 0 _ i j rfl
    rw [h, E.map_zero, comp_zero]
  have h : E.map (l.f i) ≫ 𝟙 (E.obj ((mappingCocone r.g).X i)) =
      (α.f i ≫ E.map (k.f i)) ≫ 𝟙 (E.obj ((mappingCocone r.g).X i)) := by
    rw [← hid, Preadditive.comp_add, Preadditive.comp_add]
    simp only [← Category.assoc, hf, hs]
  rw [Category.comp_id, Category.comp_id] at h
  exact h

private theorem mapped_lift {L U V : CochainComplex (ModuleCat.{u} S) ℤ}
    (x : K ⟶ U) (y : K ⟶ V) (g : L ⟶ U) (f : L ⟶ V) (α : (Eℤ).obj K ⟶ (Eℤ).obj L)
    (hx : (Eℤ).map x = α ≫ (Eℤ).map g) (hy : (Eℤ).map y = α ≫ (Eℤ).map f) :
    (Eℤ).map (biprod.lift x y) = α ≫ (Eℤ).map (biprod.lift g f) := by
  rw [biprod.lift_eq, biprod.lift_eq, Functor.map_add, Functor.map_add,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hx, hy,
    Preadditive.comp_add, Category.assoc, Category.assoc]

/-- Paper: Complete (III.4.1.2.9), p. 307. Insert the homotopy between the two
components in the shifted cone, then take all the finite parameter quotients. -/
theorem finite_of_overlap (h : S) (L : CochainComplex (ModuleCat.{u} S) ℤ)
    (α : (Eℤ).obj K ⟶ (Eℤ).obj L)
    (x : K ⟶ arithmeticRational h L) (y : K ⟶ arithmeticIntegral L)
    (w : Cochain K (arithmeticRational h (arithmeticIntegral L)) (-1))
    (hw : δ (-1) 0 w + (Cochain.ofHom (x ≫
        ((parameterRationalModules S h).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (arithmeticToIntegral L)) : Cochain K (arithmeticRational h (arithmeticIntegral L)) 0) =
      Cochain.ofHom (y ≫ arithmeticToRational h (arithmeticIntegral L)))
    (hx : (Eℤ).map x = α ≫ (Eℤ).map (arithmeticToRational h L))
    (hy : (Eℤ).map y = α ≫ (Eℤ).map (arithmeticToIntegral L))
    (hz : ∀ i j (e : i + (-1 : ℤ) = j), E.map (w.v i j e) = 0) :
    let I := Ideal.span {h}
    let W := arithmeticCocone h L
    ∃ a : ∀ n : ℕ, K ⟶ powQuotientComplex I n W,
      (∀ m n (hmn : m ≤ n), a n ≫ powQuotientComplexTransition I hmn W = a m) ∧
      (∀ n, a n ≫ powQuotientComplexMap I n (arithmeticCoconeRationalProjection h L) =
        x ≫ powQuotientComplexUnit I n (arithmeticRational h L)) ∧
      ((Eℤ).map (a 1) = α ≫ (Eℤ).map (arithmeticCoconeUnit h L ≫ powQuotientComplexUnit I 1 W)) := by
  intro I W
  let r := arithmeticSquare h L
  let u : K ⟶ r.X₂ := biprod.lift x y
  have hu : δ (-1) 0 (show Cochain K r.X₃ (-1) from w) + Cochain.ofHom (u ≫ r.g) = 0 := by
    change δ (-1) 0 (show Cochain K (arithmeticOverlap h L) (-1) from w) + Cochain.ofHom (biprod.lift x y ≫
      biprod.desc (arithmeticRationalToOverlap h L) (-arithmeticIntegralToOverlap h L)) = 0
    rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, Cochain.ofHom_sub,
      ← add_sub_assoc, sub_eq_zero]
    exact hw
  let l : K ⟶ W := mappingCocone.lift r.g u w hu
  have hl : (Eℤ).map l = α ≫ (Eℤ).map (arithmeticCoconeUnit h L) :=
    cocone_map_lift E r u w hu α (mapped_lift E x y _ _ α hx hy) hz
  have hp : l ≫ arithmeticCoconeRationalProjection h L = x := by
    have hk : l ≫ mappingCocone.fst r.g = u := mappingCocone.lift_fst r.g u w hu
    change l ≫ mappingCocone.fst r.g ≫ biprod.fst = x
    erw [← Category.assoc, hk]
    exact biprod.lift_fst x y
  refine ⟨fun n ↦ l ≫ powQuotientComplexUnit I n W, ?_, ?_, ?_⟩
  · intro m n hmn
    rw [Category.assoc]
    rfl
  · intro n
    rw [Category.assoc, ← powQuotientComplexUnit_naturality, ← Category.assoc, hp]
  · rw [Functor.map_comp, hl, Category.assoc, ← Functor.map_comp]

end OverlapLift

section ArithmeticCoordinates

universe u
variable {S : Type u} [CommRing S]

/-- The rational unit in the tensor-product model before and after parameter completion. -/
theorem parameterRationalCoordinates (h : S) (N : ModuleCat.{u} S) :
    ∃ e : (parameterRationalModules S h).obj N ≃ₗ[S] AdicCompletion (Ideal.span {h})
        (Localization (integerDenominators S) ⊗[S] N),
      ∀ x : N, e ((parameterRationalUnit S h).app N x) =
        AdicCompletion.of (Ideal.span {h}) _ ((1 : Localization (integerDenominators S)) ⊗ₜ[S] x) :=
  ⟨LinearEquiv.refl S _, fun _ ↦ by rfl⟩

/-- The integral unit and differentials in product coordinates. -/
theorem arithmeticIntegralCoordinates (L : CochainComplex (ModuleCat.{u} S) ℤ) :
    ∃ e : ∀ i, (arithmeticIntegral L).X i ≃ₗ[S]
        (∀ p : {n : ℕ // n.Prime}, AdicCompletion (Ideal.span {(p.val : S)}) (L.X i)),
      (∀ i (x : L.X i) p, e i ((arithmeticToIntegral L).f i x) p =
        AdicCompletion.of _ _ x) ∧
      ∀ i j (x : (arithmeticIntegral L).X i) p, e j ((arithmeticIntegral L).d i j x) p =
        AdicCompletion.map _ (L.d i j).hom (e i x p) :=
  ⟨fun _ ↦ LinearEquiv.refl S _, fun _ _ _ ↦ by rfl, fun _ _ _ _ ↦ by rfl⟩

/-- The integral component is complete in the parameter when the framed
terms are complete and all finite quotients are integer torsion-free. -/
theorem arithmeticPrime_complete (h : S) (M : ModuleCat.{u} S)
    (hc : IsAdicComplete (Ideal.span {h}) M) (hr : IsSMulRegular M h)
    (hp : ∀ n m : ℕ, m ≠ 0 →
      IsSMulRegular (M ⧸ ((Ideal.span {h}) ^ n • ⊤ : Submodule S M)) (m : S))
    (p : {n : ℕ // n.Prime}) :
    IsAdicComplete (Ideal.span {h}) (AdicCompletion (Ideal.span {(p.val : S)}) M) :=
  prime_parameter_complete h hc hr hp p

end ArithmeticCoordinates

end Masullo.ADIII.FormalGroupDerivativeAux
