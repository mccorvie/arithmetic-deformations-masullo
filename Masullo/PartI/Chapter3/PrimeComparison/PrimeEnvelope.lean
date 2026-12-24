module

public import Masullo.PartI.Chapter1.Completion.FactorialCompletion
public import Masullo.PartI.Chapter3.PrimeComparison.FactorialReduction
public import StacksFrontier.Homology.DerivedComplete
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.TermFunctorExactness
public import StacksFrontier.Homology.Tor.DerivedTensor
public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.DeltaRing.Completion
import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §4. Derived reduction, primewise completion, and the divided cube.
Sec4a supplies the ordinary comparisons and the maps on completed coefficients. -/

public section
noncomputable section
namespace Masullo.ADII

local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]

section AdicCompletionHelpers

private theorem completion_eval_ker {A : Type*} [CommRing A] (I : Ideal A)
    (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
  have hpow : (I ^ n • ⊤ : Ideal A) = I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  ext x
  rw [← Submodule.restrictScalars_mem A ((I ^ n).map _) x, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval hI]
  simp only [RingHom.mem_ker, LinearMap.mem_ker]
  change AdicCompletion.evalₐ I n x = 0 ↔ _
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x hpow.le]
  change Ideal.quotientEquivAlgOfEq A hpow (AdicCompletion.eval I A n x) = 0 ↔ _
  exact map_eq_zero_iff _ (AlgEquiv.injective _)

private theorem adicCompletion_separated {A : Type*} [CommRing A] (I : Ideal A) (hI : I.FG) :
    ∀ x : AdicCompletion I A,
      (∀ n : ℕ, x ∈ (I.map (algebraMap A (AdicCompletion I A))) ^ n) → x = 0 := by
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_zero]
  have hmem : x ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
    rw [Ideal.map_pow]
    exact hx n
  rw [← completion_eval_ker I hI n] at hmem
  exact hmem

private theorem adicCompletion_hom_ext {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (hI : I.FG) (J : Ideal B)
    (hsep : ∀ y : B, (∀ n : ℕ, y ∈ J ^ n) → y = 0)
    {f g : AdicCompletion I A →+* B}
    (hfg : f.comp (algebraMap A (AdicCompletion I A)) = g.comp (algebraMap A (AdicCompletion I A)))
    (hf : I.map (f.comp (algebraMap A (AdicCompletion I A))) ≤ J) :
    f = g := by
  ext x
  apply sub_eq_zero.mp
  apply hsep
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hker : x - algebraMap A (AdicCompletion I A) a ∈
      (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
    rw [← completion_eval_ker I hI n, RingHom.mem_ker]
    change AdicCompletion.evalₐ I n (x - algebraMap A (AdicCompletion I A) a) = 0
    rw [map_sub, (AdicCompletion.evalₐ I n).commutes, ← ha]
    exact sub_self _
  have hfa : f (algebraMap A (AdicCompletion I A) a) = g (algebraMap A (AdicCompletion I A) a) :=
    RingHom.congr_fun hfg a
  have hsub : f x - g x =
      f (x - algebraMap A (AdicCompletion I A) a) - g (x - algebraMap A (AdicCompletion I A) a) := by
    rw [map_sub, map_sub, hfa]
    ring
  rw [hsub]
  have hmapf : f (x - algebraMap A (AdicCompletion I A) a) ∈ J ^ n := by
    have h1 : f (x - algebraMap A (AdicCompletion I A) a) ∈
        ((I ^ n).map (algebraMap A (AdicCompletion I A))).map f :=
      Ideal.mem_map_of_mem f hker
    rw [Ideal.map_map, Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hf n h1
  have hmapg : g (x - algebraMap A (AdicCompletion I A) a) ∈ J ^ n := by
    have h1 : g (x - algebraMap A (AdicCompletion I A) a) ∈
        ((I ^ n).map (algebraMap A (AdicCompletion I A))).map g :=
      Ideal.mem_map_of_mem g hker
    rw [Ideal.map_map, ← hfg, Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hf n h1
  exact (J ^ n).sub_mem hmapf hmapg

private theorem isDeltaMap_adicCompletion_mapₐ {p : ℕ} {A B : Type*}
    [CommRing A] [CommRing B] [TauCeti.DeltaRing p A] [TauCeti.DeltaRing p B]
    {R₀ : Type*} [CommRing R₀] [Algebra R₀ A] [Algebra R₀ B]
    {I : Ideal A} {I' : Ideal B} (hpA : (p : A) ∈ I) (hpB : (p : B) ∈ I')
    (f : A →ₐ[R₀] B) (hf : I ≤ I'.comap f) (hδ : TauCeti.DeltaRing.IsDeltaMap p f.toRingHom) :
    letI := TauCeti.DeltaRing.adicCompletion hpA
    letI := TauCeti.DeltaRing.adicCompletion hpB
    TauCeti.DeltaRing.IsDeltaMap p (AdicCompletion.mapₐ f hf).toRingHom := by
  let _ := TauCeti.DeltaRing.adicCompletion hpA
  let _ := TauCeti.DeltaRing.adicCompletion hpB
  refine ⟨fun x => AdicCompletion.ext_evalₐ fun n => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) x)
  have h1 : AdicCompletion.evalₐ I n (TauCeti.DeltaRing.delta p x) =
      Ideal.Quotient.mk (I ^ n) (TauCeti.DeltaRing.delta p a) := by
    rw [TauCeti.DeltaRing.evalₐ_delta_adicCompletion hpA n x, ← ha,
      TauCeti.DeltaRing.quotientDelta_mk]
  have h2 : AdicCompletion.evalₐ I' (n + 1) (AdicCompletion.mapₐ f hf x) =
      Ideal.Quotient.mk (I' ^ (n + 1)) (f a) := by
    rw [AdicCompletion.evalₐ_mapₐ, ← ha, Ideal.quotientMap_mk]
    rfl
  change AdicCompletion.evalₐ I' n (AdicCompletion.mapₐ f hf (TauCeti.DeltaRing.delta p x)) =
    AdicCompletion.evalₐ I' n (TauCeti.DeltaRing.delta p (AdicCompletion.mapₐ f hf x))
  rw [AdicCompletion.evalₐ_mapₐ, h1, TauCeti.DeltaRing.evalₐ_delta_adicCompletion hpB n _, h2,
    TauCeti.DeltaRing.quotientDelta_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (I' ^ n)) (hδ.map_delta a)

private theorem regular_of_mod_regular {A Q : Type*} [CommRing A] [CommRing Q]
    (t a : A) (ht : Function.Injective (t * ·))
    (hsep : ∀ x : A, (∀ n : ℕ, t ^ n ∣ x) → x = 0)
    (π : A →+* Q) (hker : RingHom.ker π = Ideal.span {t})
    (hreg : Function.Injective (π a * ·)) :
    Function.Injective (a * ·) := by
  intro x y hxy
  have hzero : ∀ z : A, a * z = 0 → z = 0 := by
    intro z hz
    apply hsep
    intro n
    have hpow : ∃ w : A, z = t ^ n * w ∧ a * w = 0 := by
      induction n with
      | zero => exact ⟨z, by rw [pow_zero, one_mul], hz⟩
      | succ n ih =>
        obtain ⟨w, rfl, haw⟩ := ih
        have hπw : π w = 0 := by
          apply hreg
          change π a * π w = π a * 0
          rw [mul_zero, ← map_mul, haw, map_zero]
        have hmem : w ∈ Ideal.span {t} := hker ▸ hπw
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hmem
        have hau : a * u = 0 := by
          apply ht
          change t * (a * u) = t * 0
          rw [mul_zero]
          calc t * (a * u) = a * (t * u) := by ring
            _ = 0 := haw
        exact ⟨u, by rw [pow_succ, mul_assoc], hau⟩
    obtain ⟨w, hw, _⟩ := hpow
    exact ⟨w, hw⟩
  change a * x = a * y at hxy
  exact sub_eq_zero.mp (hzero (x - y) (by rw [mul_sub, hxy, sub_self]))

private theorem adicCompletion_principal_separated {A : Type*} [CommRing A] (t : A) :
    ∀ x : AdicCompletion (Ideal.span {t}) A,
      (∀ n : ℕ, (algebraMap A (AdicCompletion (Ideal.span {t}) A) t) ^ n ∣ x) → x = 0 := by
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨y, rfl⟩ := hx n
  rw [map_mul, map_pow, map_zero]
  have hz : AdicCompletion.evalₐ (Ideal.span {t}) n
      (algebraMap A (AdicCompletion (Ideal.span {t}) A) t) ^ n = 0 := by
    rw [← map_pow, ← map_pow, (AdicCompletion.evalₐ (Ideal.span {t}) n).commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _)
  rw [hz, zero_mul]

end AdicCompletionHelpers

section DerivedCompleteHelpers

open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard

private def seqDiff {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (f : A) : Module.End A (ℕ → M) :=
  LinearMap.pi fun n => LinearMap.proj n - f • LinearMap.proj (n + 1)

private theorem pow_smul_mem_pow_smul_top_dc {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (I : Ideal A) {f : A} (hf : f ∈ I) (n : ℕ) (x : M) :
    f ^ n • x ∈ I ^ n • (⊤ : Submodule A M) :=
  Submodule.smul_mem_smul (Ideal.pow_mem_pow hf n) Submodule.mem_top

private theorem sum_pow_smul_smodEq_dc {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (I : Ideal A) {f : A} (hf : f ∈ I) (a : ℕ → M)
    {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.range m, f ^ k • a k) ≡
      (∑ k ∈ Finset.range n, f ^ k • a k) [SMOD I ^ m • (⊤ : Submodule A M)] := by
  rw [SModEq.sub_mem, ← Finset.sum_range_add_sum_Ico _ hmn]
  simp only [sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mono_left
    (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1) (pow_smul_mem_pow_smul_top_dc I hf k _))

private theorem exists_sum_pow_smul_limit_dc {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (I : Ideal A) [IsPrecomplete I M] {f : A} (hf : f ∈ I) (a : ℕ → M) :
    ∃ L : M, ∀ n, (∑ k ∈ Finset.range n, f ^ k • a k) ≡ L
      [SMOD I ^ n • (⊤ : Submodule A M)] :=
  IsPrecomplete.prec inferInstance (fun hmn => sum_pow_smul_smodEq_dc I hf a hmn)

private theorem sum_pow_smul_shift_dc {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (f : A) (a : ℕ → M) (i n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f ^ k • a (i + k)) =
      a i + f • ∑ k ∈ Finset.range n, f ^ k • a (i + 1 + k) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_smul, Nat.add_zero, Finset.smul_sum, pow_succ', mul_smul]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp only [Nat.add_comm, Nat.add_left_comm]

private theorem recurrence_bijective_of_isAdicComplete_dc {A M : Type*}
    [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) [IsAdicComplete I M] {f : A} (hf : f ∈ I) :
    Function.Bijective (fun a : ℕ → M => fun n => a n - f • a (n + 1)) := by
  constructor
  · intro a b hab
    have hrec (n : ℕ) : a n - b n = f • (a (n + 1) - b (n + 1)) := by
      have := congr_fun hab n
      dsimp at this
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp this
    have hpow (n k : ℕ) : a n - b n = f ^ k • (a (n + k) - b (n + k)) := by
      induction k with
      | zero => simp only [pow_zero, one_smul, Nat.add_zero]
      | succ k ih =>
        rw [ih, hrec (n + k), ← mul_smul, ← pow_succ]
        congr 2
    funext n
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := I)
    intro k
    rw [SModEq.sub_mem, sub_zero, hpow n k]
    exact pow_smul_mem_pow_smul_top_dc I hf k _
  · intro a
    choose L hL using fun i => exists_sum_pow_smul_limit_dc I hf (fun k => a (i + k))
    refine ⟨L, funext fun i => ?_⟩
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    have h₁ := (hL i (n + 1)).mono
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n)))
    have h₂ := (hL (i + 1) n).smul f
    have h := h₁.symm.sub h₂.symm
    rw [sum_pow_smul_shift_dc] at h
    simpa only [add_sub_cancel_right] using h

private theorem homologicalHomologyFunctorLinear_dc
    {A : Type*} [CommRing A] (i : ℤ) :
    Functor.Linear A
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i) where
  map_smul f r := by
    change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i).map
        (r • f)) = _
    rw [show (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} A)
      (ComplexShape.up ℤ) i).map (r • f) = r •
        (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} A)
          (ComplexShape.up ℤ) i).map f by rfl]
    apply ShortComplex.homologyMap_smul

private theorem derivedHomologyFunctorLinear_dc
    {A : Type*} [CommRing A] (i : ℤ) :
    Functor.Linear A (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i) := by
  have _ := homologicalHomologyFunctorLinear_dc.{u} (A := A) i
  let : Localization.Lifting
      (DerivedCategory.Q (C := ModuleCat.{u} A))
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i) :=
    ⟨DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i⟩
  exact (Localization.functor_linear_iff
    (DerivedCategory.Q (C := ModuleCat.{u} A))
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) A
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i)
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)).mp inferInstance

private theorem isIso_homology_map_oneSubSmulShift_iff_dc
    (A : Type*) [CommRing A]
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))]
    (K : DerivedCategory (ModuleCat.{u} A)) (f : A) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
      (oneSubSmulShift K f)) ↔
      IsIso (oneSubSmulShift
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) f) := by
  have _ := derivedHomologyFunctorLinear_dc.{u} (A := A) i
  let c := piComparison (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i)
    (fun _ : ℕ => K)
  have _ : IsIso c := Stacks.DerivedProducts.isIso_piComparison_homologyFunctor _ _
  have hcomm : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map (oneSubSmulShift K f) ≫ c =
      c ≫ oneSubSmulShift ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) f := by
    apply Pi.hom_ext
    intro n
    simp only [c, oneSubSmulShift, milnorMap, Category.assoc, Pi.lift_comp_π,
      piComparison_comp_π, ← Functor.map_comp, Functor.map_sub, Functor.map_smul,
      Category.comp_id, Preadditive.comp_sub, Linear.comp_smul]
  rw [← isIso_comp_right_iff _ c, hcomm, isIso_comp_left_iff c]

private theorem isIso_oneSubSmulShift_module_iff_dc (A : Type*) [CommRing A]
    (M : ModuleCat.{u} A) (f : A) :
    IsIso (oneSubSmulShift M f) ↔
      Function.Bijective (fun a : ℕ → M => fun n => a n - f • a (n + 1)) := by
  let e := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d := ModuleCat.ofHom (seqDiff (M := M) f)
  have h : e.inv ≫ oneSubSmulShift M f = d ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    simp only [oneSubSmulShift, milnorMap, e, Category.assoc, Pi.lift_comp_π,
      Preadditive.comp_sub, Linear.comp_smul, Category.comp_id,
      ModuleCat.piIsoPi_inv_kernel_ι]
    ext a
    rfl
  rw [← isIso_comp_left_iff e.inv, h, isIso_comp_right_iff,
    ConcreteCategory.isIso_iff_bijective]
  rfl

private theorem isDerivedCompleteModule_of_isAdicComplete_dc
    (A : Type*) [CommRing A] (I : Ideal A)
    (M : Type u) [AddCommGroup M] [Module A M]
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))]
    (hc : IsAdicComplete I M) :
    IsDerivedCompleteModule I (ModuleCat.of A M) := by
  intro f hf
  have hbij := recurrence_bijective_of_isAdicComplete_dc (M := M) I hf
  let K := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app (ModuleCat.of A M)
  have hiso_eq : ∀ {X Y : ModuleCat.{u} A} (iso : X ≅ Y),
      IsIso (oneSubSmulShift X f) ↔ IsIso (oneSubSmulShift Y f) := fun iso => by
    have _ : IsIso (Limits.Pi.map (fun _ : ℕ => iso.hom)) := inferInstance
    rw [← isIso_comp_right_iff _ (Limits.Pi.map (fun _ : ℕ => iso.hom)),
      oneSubSmulShift_naturality, isIso_comp_left_iff]
  change IsIso (oneSubSmulShift K f)
  rw [DerivedCategory.isIso_iff]
  intro n
  apply (isIso_homology_map_oneSubSmulShift_iff_dc.{u} A K f n).mpr
  by_cases hn : n = 0
  · subst n
    exact (hiso_eq e).mpr ((isIso_oneSubSmulShift_module_iff_dc.{u} A (ModuleCat.of A M) f).mpr hbij)
  · have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K) := by
      rcases lt_or_gt_of_ne hn with hn | hn
      · exact DerivedCategory.isZero_of_isGE K 0 n hn
      · exact DerivedCategory.isZero_of_isLE K 0 n hn
    have _ := ModuleCat.isZero_iff_subsingleton.mp hz
    apply (isIso_oneSubSmulShift_module_iff_dc.{u} A _ f).mpr
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨a, Subsingleton.elim _ _⟩⟩

end DerivedCompleteHelpers

section DerivedFiberHelpers

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CochainComplex.DerivedTensor
attribute [local instance] HasDerivedCategory.standard

private theorem adicCompletion_principal_regular {A : Type*} [CommRing A] (t : A)
    (ht : Function.Injective (t * ·)) :
    Function.Injective (algebraMap A (AdicCompletion (Ideal.span {t}) A) t * ·) := by
  intro x y hxy
  change algebraMap A (AdicCompletion (Ideal.span {t}) A) t * x =
    algebraMap A (AdicCompletion (Ideal.span {t}) A) t * y at hxy
  apply sub_eq_zero.mp
  have hzero : algebraMap A (AdicCompletion (Ideal.span {t}) A) t * (x - y) = 0 := by
    rw [mul_sub, hxy, sub_self]
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_zero]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {t}) (n + 1) (x - y))
  have hta : t * a ∈ Ideal.span {t} ^ (n + 1) := by
    have he := congrArg (AdicCompletion.evalₐ (Ideal.span {t}) (n + 1)) hzero
    rw [map_mul, map_zero, (AdicCompletion.evalₐ (Ideal.span {t}) (n + 1)).commutes, ← ha] at he
    change Ideal.Quotient.mk (Ideal.span {t} ^ (n + 1)) t *
        Ideal.Quotient.mk (Ideal.span {t} ^ (n + 1)) a = 0 at he
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at he
    exact he
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hta
  obtain ⟨u, hu⟩ := hta
  have ha_mem : a ∈ Ideal.span {t} ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨u, ht ?_⟩
    change t * a = t * (t ^ n * u)
    rw [hu, pow_succ']
    ring
  have hfac := AdicCompletion.factor_evalₐTC (I := Ideal.span {t}) (m := n) (n := n + 1)
    (Nat.le_succ n) (x - y)
  rw [← hfac, ← ha]
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
      (Ideal.Quotient.mk _ a) = 0
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact ha_mem

private theorem h_isRegular_S : Function.Injective (h * ·) := by
  have hm : (h : S).Monic := Polynomial.monic_X_sub_C 1
  exact hm.isRegular.left

private def twoTermModComplex {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (r : R) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X
    | Int.negSucc 0 => M
    | Int.ofNat 0 => M
    | _ => ModuleCat.of R (Empty →₀ R)
  d
    | Int.negSucc 0, Int.ofNat 0 => ModuleCat.ofHom (r • LinearMap.id (R := R) (M := M))
    | _, _ => 0
  shape i j hij := by
    cases i with
    | ofNat n => cases n <;> cases j <;> rfl
    | negSucc n =>
      cases n with
      | zero =>
        cases j with
        | ofNat m =>
          cases m with
          | zero => exact (hij (by decide)).elim
          | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
  d_comp_d' i j k _ _ := by
    cases i with
    | ofNat n => cases n <;> simp only [zero_comp]
    | negSucc n =>
      cases n with
      | zero =>
        cases j with
        | ofNat m =>
          cases m with
          | zero => cases k <;> simp only [comp_zero]
          | succ _ => simp only [zero_comp]
        | negSucc _ => simp only [zero_comp]
      | succ _ => simp only [zero_comp]

private theorem twoTermModComplex_isZero_X {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (r : R)
    (i : ℤ) (hi0 : i ≠ 0) (hi1 : i ≠ -1) :
    IsZero ((twoTermModComplex M r).X i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact (hi0 rfl).elim
    | succ k =>
      change IsZero (ModuleCat.of R (Empty →₀ R))
      exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  | negSucc n =>
    cases n with
    | zero => exact (hi1 rfl).elim
    | succ k =>
      change IsZero (ModuleCat.of R (Empty →₀ R))
      exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance

private theorem twoTermRing_kFlat {R : Type u} [CommRing R] (r : R) :
    (twoTermModComplex (ModuleCat.of R R) r).KFlat := by
  have _ : (twoTermModComplex (ModuleCat.of R R) r).IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ 0).mpr fun i hi =>
      twoTermModComplex_isZero_X (ModuleCat.of R R) r i (by omega) (by omega)
  have _ : ∀ i : ℤ, Module.Flat R ((twoTermModComplex (ModuleCat.of R R) r).X i) := fun i => by
    cases i with
    | ofNat n =>
      cases n with
      | zero => change Module.Flat R R; infer_instance
      | succ _ => change Module.Flat R (Empty →₀ R); infer_instance
    | negSucc n =>
      cases n with
      | zero => change Module.Flat R R; infer_instance
      | succ _ => change Module.Flat R (Empty →₀ R); infer_instance
  exact CochainComplex.KFlat.kFlat_of_flat (twoTermModComplex (ModuleCat.of R R) r) 0

private def twoTermInc {R : Type u} [CommRing R] (r : R) :
    𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ twoTermModComplex (ModuleCat.of R R) r where
  f
    | Int.ofNat 0 => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).hom
    | _ => 0
  comm' i j hij := by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        have hj : j = 1 := (by simpa using hij : (1 : ℤ) = j).symm
        subst hj
        change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).hom ≫
            (twoTermModComplex (ModuleCat.of R R) r).d 0 1 =
          (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).d 0 1 ≫ 0
        rw [comp_zero]
        change _ ≫ (0 : ModuleCat.of R R ⟶ ModuleCat.of R (Empty →₀ R)) = 0
        rw [comp_zero]
      | succ k =>
        change (0 : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X (Int.ofNat (k + 1)) ⟶ _) ≫ _ =
          (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).d (Int.ofNat (k + 1)) j ≫ _
        rw [zero_comp]
        have h1 : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).d (Int.ofNat (k + 1)) j = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ 0 (𝟙_ (ModuleCat.{u} R)) _ (by rintro ⟨⟩)).eq_of_src _ _
        rw [h1, zero_comp]
    | negSucc n =>
      change (0 : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X (Int.negSucc n) ⟶ _) ≫ _ =
        (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).d (Int.negSucc n) j ≫ _
      rw [zero_comp]
      have h1 : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).d (Int.negSucc n) j = 0 :=
        (HomologicalComplex.isZero_single_obj_X _ 0 (𝟙_ (ModuleCat.{u} R)) _ (by rintro ⟨⟩)).eq_of_src _ _
      rw [h1, zero_comp]

private def twoTermModAug {R : Type u} [CommRing R] {M Q : ModuleCat.{u} R} (r : R)
    (π : M ⟶ Q) (hπr : ∀ m : M, π (r • m) = 0) :
    twoTermModComplex M r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Q where
  f
    | Int.ofNat 0 => π ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv
    | _ => 0
  comm' i j hij := by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        have hj : j = 1 := (by simpa using hij : (1 : ℤ) = j).symm
        subst hj
        change (π ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv) ≫
            ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Q).d 0 1 =
          (twoTermModComplex M r).d 0 1 ≫ 0
        rw [comp_zero]
        have h2 : ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Q).d 0 1 = 0 :=
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q 1 (by decide)).eq_of_tgt _ _
        rw [Category.assoc, h2, comp_zero, comp_zero]
        rfl
      | succ k =>
        change (0 : (twoTermModComplex M r).X (Int.ofNat (k + 1)) ⟶ _) ≫ _ =
          (twoTermModComplex M r).d (Int.ofNat (k + 1)) j ≫ _
        rw [zero_comp]
        have h1 : (twoTermModComplex M r).d (Int.ofNat (k + 1)) j = 0 := by cases j <;> rfl
        rw [h1, zero_comp]
    | negSucc n =>
      cases n with
      | zero =>
        have hj : j = 0 := by
          have : (-1 : ℤ) + 1 = j := hij
          omega
        subst hj
        change (0 : M ⟶ _) ≫ _ =
          ModuleCat.ofHom (r • LinearMap.id (R := R) (M := M)) ≫
            (π ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv)
        rw [zero_comp, ← Category.assoc]
        have hzero : ModuleCat.ofHom (r • LinearMap.id (R := R) (M := M)) ≫ π = 0 := by
          ext m
          exact hπr m
        rw [hzero, zero_comp]
      | succ k =>
        change (0 : (twoTermModComplex M r).X (Int.negSucc (k + 1)) ⟶ _) ≫ _ =
          (twoTermModComplex M r).d (Int.negSucc (k + 1)) j ≫ _
        rw [zero_comp]
        have h1 : (twoTermModComplex M r).d (Int.negSucc (k + 1)) j = 0 := by cases j <;> rfl
        rw [h1, zero_comp]

private theorem twoTermInc_comp_aug {R : Type u} [CommRing R] {Q : ModuleCat.{u} R} (r : R)
    (π : ModuleCat.of R R ⟶ Q) (hπr : ∀ x : R, π (r • x) = 0) :
    twoTermInc r ≫ twoTermModAug r π hπr =
      (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map π := by
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).hom ≫
          (π ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv) =
        ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map π).f 0
      simp only [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self]
      rfl
    | succ k =>
      exact (HomologicalComplex.isZero_single_obj_X _ 0 Q _ (by rintro ⟨⟩)).eq_of_tgt _ _
  | negSucc n =>
    exact (HomologicalComplex.isZero_single_obj_X _ 0 Q _ (by rintro ⟨⟩)).eq_of_tgt _ _

private theorem twoTermModAug_quasiIso {R : Type u} [CommRing R] {M Q : ModuleCat.{u} R} (r : R)
    (π : M ⟶ Q) (hπr : ∀ m : M, π (r • m) = 0)
    (hr : Function.Injective (fun m : M => r • m))
    (hsurj : Function.Surjective π)
    (hker : ∀ m : M, π m = 0 → ∃ m' : M, r • m' = m) :
    QuasiIso (twoTermModAug r π hπr) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let K := twoTermModComplex M r
  let L := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Q
  let f : K ⟶ L := twoTermModAug r π hπr
  change IsIso (HomologicalComplex.homologyMap f n)
  by_cases hn0 : n = 0
  · subst hn0
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro x₁ x₂ hx
      apply sub_eq_zero.mp
      have h0 : HomologicalComplex.homologyMap f 0 (x₁ - x₂) = 0 := by
        rw [map_sub, hx, sub_self]
      have hsurjπ : Function.Surjective (K.homologyπ 0) :=
        (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance
      obtain ⟨c, hc⟩ := hsurjπ (x₁ - x₂)
      have hzero := (CochainComplex.KFlat.homologyMap_eq_zero_iff f 0 (x₁ - x₂) c hc).mp h0
      obtain ⟨y, hy⟩ := hzero
      have hy0 : L.d (0 - 1) 0 y = 0 := by
        have hz : L.d (0 - 1) 0 = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ 0 Q (0 - 1) (by decide)).eq_of_src _ _
        rw [hz]
        rfl
      rw [hy0] at hy
      have hπc : π (K.iCycles 0 c) = 0 := by
        have h1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv (π (K.iCycles 0 c)) = 0 :=
          hy.symm
        have hinj : Function.Injective
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv :=
          (ModuleCat.mono_iff_injective _).mp inferInstance
        exact hinj (h1.trans (map_zero _).symm)
      obtain ⟨m', hm'⟩ := hker (K.iCycles 0 c) hπc
      rw [← hc]
      exact (CochainComplex.KFlat.homologyπ_eq_zero_iff K 0 c).mpr ⟨m', hm'⟩
    · intro y
      have hsurjL : Function.Surjective (L.homologyπ 0) :=
        (ModuleCat.epi_iff_surjective (L.homologyπ 0)).mp inferInstance
      obtain ⟨cL, rfl⟩ := hsurjL y
      let q : Q := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).hom (L.iCycles 0 cL)
      obtain ⟨m, hm⟩ := hsurj q
      have hKd : (K.sc 0).g = 0 := by
        change K.d 0 ((ComplexShape.up ℤ).next 0) = 0
        have hn : (ComplexShape.up ℤ).next 0 = 1 := by simp
        rw [hn]
        rfl
      have hm_ker : m ∈ LinearMap.ker (K.sc 0).g.hom := by
        change (K.sc 0).g m = 0
        rw [hKd]
        rfl
      let cK : K.cycles 0 := (K.sc 0).moduleCatCyclesIso.inv ⟨m, hm_ker⟩
      refine ⟨K.homologyπ 0 cK, ?_⟩
      change HomologicalComplex.homologyMap f 0 (K.homologyπ 0 cK) = L.homologyπ 0 cL
      have hcomm : HomologicalComplex.homologyMap f 0 (K.homologyπ 0 cK) =
          L.homologyπ 0 (HomologicalComplex.cyclesMap f 0 cK) := by
        have h := ShortComplex.homologyπ_naturality ((HomologicalComplex.shortComplexFunctor _ _ 0).map f)
        exact ConcreteCategory.congr_hom h cK
      rw [hcomm]
      congr 1
      have hinjL : Function.Injective (L.iCycles 0) :=
        (ModuleCat.mono_iff_injective (L.iCycles 0)).mp inferInstance
      apply hinjL
      have hcomm_i : L.iCycles 0 (HomologicalComplex.cyclesMap f 0 cK) =
          f.f 0 (K.iCycles 0 cK) := by
        have h := ShortComplex.cyclesMap_i ((HomologicalComplex.shortComplexFunctor _ _ 0).map f)
        exact ConcreteCategory.congr_hom h cK
      rw [hcomm_i]
      have hKic : K.iCycles 0 cK = m := by
        have h := ShortComplex.moduleCatCyclesIso_inv_iCycles (K.sc 0)
        exact ConcreteCategory.congr_hom h ⟨m, hm_ker⟩
      rw [hKic]
      change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv (π m) = L.iCycles 0 cL
      rw [hm]
      exact ConcreteCategory.congr_hom
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).hom_inv_id (L.iCycles 0 cL)
  · by_cases hn1 : n = -1
    · subst hn1
      have hL0 : IsZero (L.homology (-1)) :=
        ShortComplex.isZero_homology_of_isZero_X₂ (L.sc (-1))
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q (-1) (by decide : (-1 : ℤ) ≠ 0))
      have hK0 : IsZero (K.homology (-1)) := by
        rw [ModuleCat.isZero_iff_subsingleton]
        refine subsingleton_iff.mpr fun x₁ x₂ => sub_eq_zero.mp ?_
        have hsurjπ : Function.Surjective (K.homologyπ (-1)) :=
          (ModuleCat.epi_iff_surjective (K.homologyπ (-1))).mp inferInstance
        obtain ⟨c, hc⟩ := hsurjπ (x₁ - x₂)
        have hdc : K.d (-1) 0 (K.iCycles (-1) c) = 0 := by
          have h := HomologicalComplex.iCycles_d K (-1) 0
          exact ConcreteCategory.congr_hom h c
        have hic0 : K.iCycles (-1) c = 0 := hr (hdc.trans (smul_zero r).symm)
        rw [← hc]
        exact (CochainComplex.KFlat.homologyπ_eq_zero_iff K (-1) c).mpr ⟨0, by rw [map_zero, hic0]⟩
      have _ := ModuleCat.isZero_iff_subsingleton.mp hK0
      have _ := ModuleCat.isZero_iff_subsingleton.mp hL0
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hK0 : IsZero (K.homology n) :=
        ShortComplex.isZero_homology_of_isZero_X₂ (K.sc n)
          (show IsZero (K.sc n).X₂ from twoTermModComplex_isZero_X M r n hn0 hn1)
      have hL0 : IsZero (L.homology n) :=
        ShortComplex.isZero_homology_of_isZero_X₂ (L.sc n)
          (show IsZero (L.sc n).X₂ from
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q n hn0)
      have _ := ModuleCat.isZero_iff_subsingleton.mp hK0
      have _ := ModuleCat.isZero_iff_subsingleton.mp hL0
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

private def singleTensorTwoTermIso {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (r : R) :
    (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M ⊗
        twoTermModComplex (ModuleCat.of R R) r ≅
      twoTermModComplex M r := by
  let single₀ := CochainComplex.singleFunctor (ModuleCat.{u} R) 0
  let SM := single₀.obj M
  let P := twoTermModComplex (ModuleCat.of R R) r
  let T := twoTermModComplex M r
  let eP0 : 𝟙_ (ModuleCat.{u} R) ≅ P.X 0 := Iso.refl _
  let ePm1 : 𝟙_ (ModuleCat.{u} R) ≅ P.X (-1) := Iso.refl _
  let eT0 : M ≅ T.X 0 := Iso.refl _
  let eTm1 : M ≅ T.X (-1) := Iso.refl _
  let eM0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
  let invF : ∀ i : ℤ, T.X i ⟶ (SM ⊗ P).X i
    | Int.ofNat 0 =>
      eT0.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ eP0.hom) ≫
        HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0)
    | Int.negSucc 0 =>
      eTm1.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ ePm1.hom) ≫
        HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1))
    | _ => 0
  let homF : ∀ i : ℤ, (SM ⊗ P).X i ⟶ T.X i
    | Int.ofNat 0 =>
      HomologicalComplex.mapBifunctorDesc fun a b _ =>
        match a, b with
        | Int.ofNat 0, Int.ofNat 0 => (eM0.hom ⊗ₘ eP0.inv) ≫ (ρ_ M).hom ≫ eT0.hom
        | _, _ => 0
    | Int.negSucc 0 =>
      HomologicalComplex.mapBifunctorDesc fun a b _ =>
        match a, b with
        | Int.ofNat 0, Int.negSucc 0 => (eM0.hom ⊗ₘ ePm1.inv) ≫ (ρ_ M).hom ≫ eTm1.hom
        | _, _ => 0
    | _ => 0
  have hcomp_iso : ∀ i : ℤ, IsIso (invF i) := fun i => by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        refine ⟨⟨homF (Int.ofNat 0), ?_, ?_⟩⟩
        · have hι : HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) ≫ homF (Int.ofNat 0) =
              (eM0.hom ⊗ₘ eP0.inv) ≫ (ρ_ M).hom ≫ eT0.hom :=
            HomologicalComplex.ι_mapBifunctorDesc _ 0 0 (add_zero 0)
          change (eT0.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ eP0.hom) ≫
              HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0)) ≫ homF (Int.ofNat 0) =
            𝟙 (T.X 0)
          simp only [Category.assoc]
          rw [hι, ← Category.assoc (eM0.inv ⊗ₘ eP0.hom), tensorHom_comp_tensorHom,
            Iso.inv_hom_id, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp,
            Iso.inv_hom_id_assoc, Iso.inv_hom_id]
        · apply HomologicalComplex.mapBifunctor.hom_ext
          intro a b hab
          by_cases ha : a = 0
          · subst ha
            have hb : b = 0 := by simpa using hab
            subst hb
            have hι : HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) ≫ homF (Int.ofNat 0) =
                (eM0.hom ⊗ₘ eP0.inv) ≫ (ρ_ M).hom ≫ eT0.hom :=
              HomologicalComplex.ι_mapBifunctorDesc _ 0 0 (add_zero 0)
            change (HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) ≫ homF (Int.ofNat 0)) ≫
                (eT0.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ eP0.hom) ≫
                  HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0)) =
              HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) ≫ 𝟙 _
            rw [hι, Category.comp_id]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            rw [← Category.assoc (eM0.hom ⊗ₘ eP0.inv), tensorHom_comp_tensorHom,
              Iso.hom_inv_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
          · have hz : IsZero (SM.X a ⊗ P.X b) :=
              ((curriedTensor (ModuleCat.{u} R)).flip.obj (P.X b)).map_isZero
                (HomologicalComplex.isZero_single_obj_X _ 0 M a ha)
            exact hz.eq_of_src _ _
      | succ k =>
        have hT0 : IsZero (T.X (Int.ofNat (k + 1))) :=
          twoTermModComplex_isZero_X M r _ (by rintro ⟨⟩) (by rintro ⟨⟩)
        have hSP0 : IsZero ((SM ⊗ P).X (Int.ofNat (k + 1))) := by
          rw [IsZero.iff_id_eq_zero]
          apply HomologicalComplex.mapBifunctor.hom_ext
          intro a b hab
          by_cases ha : a = 0
          · subst ha
            have hb : b = Int.ofNat (k + 1) := by simpa using hab
            subst hb
            have hz : IsZero (SM.X 0 ⊗ P.X (Int.ofNat (k + 1))) :=
              ((curriedTensor (ModuleCat.{u} R)).obj (SM.X 0)).map_isZero
                (twoTermModComplex_isZero_X (ModuleCat.of R R) r _ (by rintro ⟨⟩) (by rintro ⟨⟩))
            exact hz.eq_of_src _ _
          · have hz : IsZero (SM.X a ⊗ P.X b) :=
              ((curriedTensor (ModuleCat.{u} R)).flip.obj (P.X b)).map_isZero
                (HomologicalComplex.isZero_single_obj_X _ 0 M a ha)
            exact hz.eq_of_src _ _
        refine ⟨⟨0, hT0.eq_of_src _ _, hSP0.eq_of_src _ _⟩⟩
    | negSucc n =>
      cases n with
      | zero =>
        refine ⟨⟨homF (Int.negSucc 0), ?_, ?_⟩⟩
        · have hι : HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1)) ≫
                homF (Int.negSucc 0) =
              (eM0.hom ⊗ₘ ePm1.inv) ≫ (ρ_ M).hom ≫ eTm1.hom :=
            HomologicalComplex.ι_mapBifunctorDesc _ 0 (-1) (zero_add (-1))
          change (eTm1.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ ePm1.hom) ≫
              HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1))) ≫
              homF (Int.negSucc 0) = 𝟙 (T.X (-1))
          simp only [Category.assoc]
          rw [hι, ← Category.assoc (eM0.inv ⊗ₘ ePm1.hom), tensorHom_comp_tensorHom,
            Iso.inv_hom_id, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp,
            Iso.inv_hom_id_assoc, Iso.inv_hom_id]
        · apply HomologicalComplex.mapBifunctor.hom_ext
          intro a b hab
          by_cases ha : a = 0
          · subst ha
            have hb : b = -1 := by simpa using hab
            subst hb
            have hι : HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1)) ≫
                  homF (Int.negSucc 0) =
                (eM0.hom ⊗ₘ ePm1.inv) ≫ (ρ_ M).hom ≫ eTm1.hom :=
              HomologicalComplex.ι_mapBifunctorDesc _ 0 (-1) (zero_add (-1))
            change (HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1)) ≫
                homF (Int.negSucc 0)) ≫
                (eTm1.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ ePm1.hom) ≫
                  HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1))) =
              HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1)) ≫ 𝟙 _
            rw [hι, Category.comp_id]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            rw [← Category.assoc (eM0.hom ⊗ₘ ePm1.inv), tensorHom_comp_tensorHom,
              Iso.hom_inv_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
          · have hz : IsZero (SM.X a ⊗ P.X b) :=
              ((curriedTensor (ModuleCat.{u} R)).flip.obj (P.X b)).map_isZero
                (HomologicalComplex.isZero_single_obj_X _ 0 M a ha)
            exact hz.eq_of_src _ _
      | succ k =>
        have hT0 : IsZero (T.X (Int.negSucc (k + 1))) :=
          twoTermModComplex_isZero_X M r _ (by rintro ⟨⟩) (by rintro ⟨⟩)
        have hSP0 : IsZero ((SM ⊗ P).X (Int.negSucc (k + 1))) := by
          rw [IsZero.iff_id_eq_zero]
          apply HomologicalComplex.mapBifunctor.hom_ext
          intro a b hab
          by_cases ha : a = 0
          · subst ha
            have hb : b = Int.negSucc (k + 1) := by simpa using hab
            subst hb
            have hz : IsZero (SM.X 0 ⊗ P.X (Int.negSucc (k + 1))) :=
              ((curriedTensor (ModuleCat.{u} R)).obj (SM.X 0)).map_isZero
                (twoTermModComplex_isZero_X (ModuleCat.of R R) r _ (by rintro ⟨⟩) (by rintro ⟨⟩))
            exact hz.eq_of_src _ _
          · have hz : IsZero (SM.X a ⊗ P.X b) :=
              ((curriedTensor (ModuleCat.{u} R)).flip.obj (P.X b)).map_isZero
                (HomologicalComplex.isZero_single_obj_X _ 0 M a ha)
            exact hz.eq_of_src _ _
        refine ⟨⟨0, hT0.eq_of_src _ _, hSP0.eq_of_src _ _⟩⟩
  have hcomm : ∀ (i j : ℤ), (ComplexShape.up ℤ).Rel i j →
      invF i ≫ (SM ⊗ P).d i j = T.d i j ≫ invF j := fun i j hij => by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        have hj : j = 1 := (by simpa using hij : (1 : ℤ) = j).symm
        subst hj
        change (eT0.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ eP0.hom) ≫
            HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0)) ≫
            (HomologicalComplex.mapBifunctor SM P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)).d 0 1 =
          T.d 0 1 ≫ invF 1
        have hTd : T.d 0 1 = 0 := rfl
        rw [hTd, zero_comp]
        simp only [Category.assoc]
        rw [HomologicalComplex.mapBifunctor.d_eq,
          Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
          HomologicalComplex.mapBifunctor.ι_D₂,
          HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel 0 1 by decide) _ _ (by simp),
          HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ 0 (show (ComplexShape.up ℤ).Rel 0 1 by decide) 1 (by simp)]
        have hSMd : SM.d 0 1 = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ 0 M 1 (by decide)).eq_of_tgt _ _
        have hPd : P.d 0 1 = 0 := rfl
        rw [hSMd, hPd]
        simp only [CategoryTheory.Functor.map_zero, Limits.zero_app, zero_comp, smul_zero,
          add_zero, comp_zero]
      | succ k =>
        have hT0 : IsZero (T.X (Int.ofNat (k + 1))) :=
          twoTermModComplex_isZero_X M r _ (by rintro ⟨⟩) (by rintro ⟨⟩)
        exact hT0.eq_of_src _ _
    | negSucc n =>
      cases n with
      | zero =>
        have hj : j = 0 := by
          have : (-1 : ℤ) + 1 = j := hij
          omega
        subst hj
        change (eTm1.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ ePm1.hom) ≫
            HomologicalComplex.ιTensorObj SM P 0 (-1) (-1) (zero_add (-1))) ≫
            (HomologicalComplex.mapBifunctor SM P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)).d (-1) 0 =
          T.d (-1) 0 ≫ (eT0.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ eP0.hom) ≫
            HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0))
        simp only [Category.assoc]
        rw [HomologicalComplex.mapBifunctor.d_eq,
          Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
          HomologicalComplex.mapBifunctor.ι_D₂,
          HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel 0 1 by decide) _ _ (by simp),
          HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ 0 (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) 0 (by simp)]
        have hSMd : SM.d 0 1 = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ 0 M 1 (by decide)).eq_of_tgt _ _
        rw [hSMd]
        simp only [CategoryTheory.Functor.map_zero, Limits.zero_app, zero_comp, smul_zero, zero_add]
        have hε : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (0, -1) = 1 := by
          change (0 : ℤ).negOnePow = 1
          decide
        rw [hε, one_smul]
        simp only [curriedTensor_obj_map]
        have hmul : (eM0.inv ⊗ₘ ePm1.hom) ≫ (SM.X 0 ◁ P.d (-1) 0) =
            (M ◁ (ePm1.hom ≫ P.d (-1) 0 ≫ eP0.inv)) ≫ (eM0.inv ⊗ₘ eP0.hom) := by
          rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            Category.comp_id, Category.id_comp, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
        have hcore : eTm1.inv ≫ (ρ_ M).inv ≫ (M ◁ (ePm1.hom ≫ P.d (-1) 0 ≫ eP0.inv)) =
            T.d (-1) 0 ≫ eT0.inv ≫ (ρ_ M).inv := by
          change (ρ_ M).inv ≫ (M ◁ ModuleCat.ofHom (r • LinearMap.id (R := R) (M := R))) =
            ModuleCat.ofHom (r • LinearMap.id (R := R) (M := M)) ≫ (ρ_ M).inv
          ext m
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            LinearMap.smul_apply, LinearMap.id_apply]
          change m ⊗ₜ[R] (r • (1 : R)) = (r • m) ⊗ₜ[R] (1 : R)
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        calc eTm1.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ ePm1.hom) ≫ (SM.X 0 ◁ P.d (-1) 0) ≫
                HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0)
            = eTm1.inv ≫ (ρ_ M).inv ≫ ((eM0.inv ⊗ₘ ePm1.hom) ≫ (SM.X 0 ◁ P.d (-1) 0)) ≫
                HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) := by
              simp only [Category.assoc]
          _ = (eTm1.inv ≫ (ρ_ M).inv ≫ (M ◁ (ePm1.hom ≫ P.d (-1) 0 ≫ eP0.inv))) ≫
                (eM0.inv ⊗ₘ eP0.hom) ≫ HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) := by
              rw [hmul]; simp only [Category.assoc]
          _ = T.d (-1) 0 ≫ eT0.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ eP0.hom) ≫
                HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) := by
              rw [hcore]; simp only [Category.assoc]
      | succ k =>
        have hT0 : IsZero (T.X (Int.negSucc (k + 1))) :=
          twoTermModComplex_isZero_X M r _ (by rintro ⟨⟩) (by rintro ⟨⟩)
        exact hT0.eq_of_src _ _
  exact (HomologicalComplex.Hom.isoOfComponents (fun i => @asIso _ _ _ _ (invF i) (hcomp_iso i))
    hcomm).symm

private theorem singleTensorTwoTermIso_comp {R : Type u} [CommRing R] {M Q : ModuleCat.{u} R}
    (r : R) (π : M ⟶ Q) (hπr : ∀ m : M, π (r • m) = 0) :
    (ρ_ ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)).inv ≫
        (𝟙 _ ⊗ₘ twoTermInc r) ≫ (singleTensorTwoTermIso M r).hom ≫ twoTermModAug r π hπr =
      (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map π := by
  let single₀ := CochainComplex.singleFunctor (ModuleCat.{u} R) 0
  let SM := single₀.obj M
  let P := twoTermModComplex (ModuleCat.of R R) r
  let T := twoTermModComplex M r
  let eP0 : 𝟙_ (ModuleCat.{u} R) ≅ P.X 0 := Iso.refl _
  let eT0 : M ≅ T.X 0 := Iso.refl _
  let eM0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
  let eU0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : (ρ_ SM).inv.f 0 ≫ (𝟙 SM ⊗ₘ twoTermInc r).f 0 =
          eM0.hom ≫ eT0.hom ≫ (singleTensorTwoTermIso M r).inv.f 0 := by
        have hρ : (ρ_ SM).inv.f 0 =
            (ρ_ (SM.X 0)).inv ≫ (SM.X 0 ◁ eU0.inv) ≫
              HomologicalComplex.ιTensorObj SM (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) 0 0 0 (add_zero 0) :=
          HomologicalComplex.rightUnitor'_inv SM 0
        have hinv : (singleTensorTwoTermIso M r).inv.f 0 =
            eT0.inv ≫ (ρ_ M).inv ≫ (eM0.inv ⊗ₘ eP0.hom) ≫
              HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) := rfl
        rw [hρ, hinv]
        have hι : HomologicalComplex.ιTensorObj SM (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) 0 0 0 (add_zero 0) ≫
            (𝟙 SM ⊗ₘ twoTermInc r).f 0 =
            (SM.X 0 ◁ (twoTermInc r).f 0) ≫ HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) := by
          have h := HomologicalComplex.ι_mapBifunctorMap (f₁ := 𝟙 SM) (f₂ := twoTermInc r)
            (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ) 0 0 0 (add_zero 0)
          change HomologicalComplex.ιTensorObj SM _ 0 0 0 (add_zero 0) ≫ (𝟙 SM ⊗ₘ twoTermInc r).f 0 =
            ((curriedTensor (ModuleCat.{u} R)).map (𝟙 (SM.X 0))).app _ ≫
              (SM.X 0 ◁ (twoTermInc r).f 0) ≫ HomologicalComplex.ιTensorObj SM P 0 0 0 (add_zero 0) at h
          rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
          exact h
        have hinc0 : (twoTermInc r).f 0 = eU0.hom ≫ eP0.hom := by
          change eU0.hom = eU0.hom ≫ 𝟙 _
          rw [Category.comp_id]
        simp only [Category.assoc]
        rw [hι, hinc0, ← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc,
          Iso.hom_inv_id_assoc, ← Category.assoc (eM0.hom),
          MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
        congr 1
        rw [← Category.assoc (eM0.hom ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
          Iso.hom_inv_id, Category.id_comp, id_tensorHom]
      change ((ρ_ SM).inv.f 0 ≫ (𝟙 SM ⊗ₘ twoTermInc r).f 0) ≫
          (singleTensorTwoTermIso M r).hom.f 0 ≫ (twoTermModAug r π hπr).f 0 =
        (single₀.map π).f 0
      rw [h0]
      have hc : (singleTensorTwoTermIso M r).inv.f 0 ≫ (singleTensorTwoTermIso M r).hom.f 0 = 𝟙 (T.X 0) :=
        congrArg (fun φ => φ.f 0) (singleTensorTwoTermIso M r).inv_hom_id
      simp only [Category.assoc]
      rw [← Category.assoc ((singleTensorTwoTermIso M r).inv.f 0), hc, Category.id_comp]
      change eM0.hom ≫ (π ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).inv) =
        (single₀.map π).f 0
      simp only [single₀, CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self, eM0]
    | succ k =>
      exact (HomologicalComplex.isZero_single_obj_X _ 0 Q _ (by rintro ⟨⟩)).eq_of_tgt _ _
  | negSucc n =>
    exact (HomologicalComplex.isZero_single_obj_X _ 0 Q _ (by rintro ⟨⟩)).eq_of_tgt _ _

private theorem single_epi_cancel {R : Type u} [CommRing R]
    {M Q N : ModuleCat.{u} R} {X : DerivedCategory (ModuleCat.{u} R)}
    (π : M ⟶ Q) [Epi π]
    (t : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M ⟶ X)
    (e : X ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj Q)
    (he : t ≫ e.hom = (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map π)
    {f₁ f₂ : X ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N}
    (h : t ≫ f₁ = t ≫ f₂) : f₁ = f₂ := by
  let single := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
  obtain ⟨ψ₁, hψ₁⟩ := single.map_surjective (e.inv ≫ f₁)
  obtain ⟨ψ₂, hψ₂⟩ := single.map_surjective (e.inv ≫ f₂)
  have hπψ : single.map (π ≫ ψ₁) = single.map (π ≫ ψ₂) := by
    rw [single.map_comp, single.map_comp, ← he, Category.assoc, Category.assoc,
      hψ₁, hψ₂, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, h]
  have hψ : ψ₁ = ψ₂ := cancel_epi π |>.mp (single.map_injective hπψ)
  have hinv : e.inv ≫ f₁ = e.inv ≫ f₂ := by rw [← hψ₁, ← hψ₂, hψ]
  exact (cancel_epi e.inv).mp hinv

private theorem derivedSpecialization_existsUnique_iso
    (K : Type u) [CommRing K]
    (Z : Type u) [AddCommGroup Z] [Module K Z]
    (hK : K) (hrK : Function.Injective (hK * ·))
    (augK : K →ₗ[K] Z) (haugK_h : ∀ x : K, augK (hK • x) = 0)
    (haugK_surj : Function.Surjective augK)
    (haugK_ker : ∀ x : K, augK x = 0 → ∃ y : K, hK * y = x)
    (M : Type u) [AddCommGroup M] [Module K M]
    (hrM : Function.Injective (fun m : M => hK • m))
    (Q : Type u) [AddCommGroup Q] [Module K Q]
    (π : M →ₗ[K] Q) (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ m : M, π m = 0 → ∃ m' : M, hK • m' = m)
    (hπ_h : ∀ m : M, π (hK • m) = 0) :
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
    let M' := ModuleCat.of K M
    let Z' := ModuleCat.of K Z
    let Q' := ModuleCat.of K Q
    let T := canonicalDerivedTensorProduct K
    ∃! e : ((T.tensor.obj (single.obj M')).obj (single.obj Z')) ≅ single.obj Q',
      ((derivedTensorProductRightUnitorIso (single.obj M')).inv ≫
          (T.tensor.obj (single.obj M')).map (single.map (ModuleCat.ofHom augK))) ≫ e.hom =
        single.map (ModuleCat.ofHom π) := by
  intro single M' Z' Q' T
  let single₀ := CochainComplex.singleFunctor (ModuleCat.{u} K) 0
  obtain ⟨L, g, hL, -, -, hg⟩ := CochainComplex.KFlat.exists_free_kFlat_resolution M'
  let P := twoTermModComplex (ModuleCat.of K K) hK
  have hP : P.KFlat := twoTermRing_kFlat hK
  let inc : 𝟙_ (CochainComplex (ModuleCat.{u} K) ℤ) ⟶ P := twoTermInc hK
  let aug : P ⟶ single₀.obj Z' := twoTermModAug hK (ModuleCat.ofHom augK) haugK_h
  have haug : QuasiIso aug := twoTermModAug_quasiIso hK (ModuleCat.ofHom augK) haugK_h hrK haugK_surj haugK_ker
  have hinc_aug : inc ≫ aug = single₀.map (ModuleCat.ofHom augK) :=
    twoTermInc_comp_aug hK (ModuleCat.ofHom augK) haugK_h
  have hgP : QuasiIso (g ⊗ₘ 𝟙 P) := by
    have h1 := CochainComplex.KFlat.kFlat_tright_preserves_quasiIso P hP
      ((HomotopyCategory.quotient _ _).map g)
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff g).mpr hg)
    rw [MorphismProperty.inverseImage_iff] at h1
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff (g ⊗ₘ 𝟙 P)).mp h1
  let eMP := singleTensorTwoTermIso M' hK
  let augM : twoTermModComplex M' hK ⟶ single₀.obj Q' := twoTermModAug hK (ModuleCat.ofHom π) hπ_h
  have haugM : QuasiIso augM :=
    twoTermModAug_quasiIso hK (ModuleCat.ofHom π) hπ_h hrM hπ_surj hπ_ker
  have _ : IsIso (DerivedCategory.Q.map g) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mpr hg
  have _ : IsIso (DerivedCategory.Q.map aug) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ aug).mpr haug
  have _ : IsIso (DerivedCategory.Q.map (g ⊗ₘ 𝟙 P)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (g ⊗ₘ 𝟙 P)).mpr hgP
  have _ : IsIso (DerivedCategory.Q.map augM) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ augM).mpr haugM
  let eg : DerivedCategory.Q.obj L ≅ single.obj M' := asIso (DerivedCategory.Q.map g)
  let eaug : DerivedCategory.Q.obj P ≅ single.obj Z' := asIso (DerivedCategory.Q.map aug)
  let egP : DerivedCategory.Q.obj (L ⊗ P) ≅ DerivedCategory.Q.obj (single₀.obj M' ⊗ P) :=
    asIso (DerivedCategory.Q.map (g ⊗ₘ 𝟙 P))
  let eaugM : DerivedCategory.Q.obj (twoTermModComplex M' hK) ≅ single.obj Q' :=
    asIso (DerivedCategory.Q.map augM)
  let e : ((T.tensor.obj (single.obj M')).obj (single.obj Z')) ≅ single.obj Q' :=
    ((T.tensor.mapIso eg.symm).app (single.obj Z')) ≪≫
      ((T.tensor.obj (DerivedCategory.Q.obj L)).mapIso eaug.symm) ≪≫
      T.comparison L P hL hP ≪≫ egP ≪≫ DerivedCategory.Q.mapIso eMP ≪≫ eaugM
  have he : ((derivedTensorProductRightUnitorIso (single.obj M')).inv ≫
      (T.tensor.obj (single.obj M')).map (single.map (ModuleCat.ofHom augK))) ≫ e.hom =
      single.map (ModuleCat.ofHom π) := by
    have hUnit : (𝟙_ (CochainComplex (ModuleCat.{u} K) ℤ)).KFlat :=
      CochainComplex.KFlatHomotopyTensor.kFlat_unit
    have hcomp_ru : (T.rightUnitor.inv.app (DerivedCategory.Q.obj L)) ≫
        (T.comparison L (𝟙_ _) hL hUnit).hom =
        DerivedCategory.Q.map (ρ_ L).inv := by
      have hru := T.rightUnitor_comparison L hL hUnit
      calc (T.rightUnitor.inv.app (DerivedCategory.Q.obj L)) ≫
            (T.comparison L (𝟙_ _) hL hUnit).hom
          = (T.rightUnitor.inv.app (DerivedCategory.Q.obj L)) ≫
              (T.comparison L (𝟙_ _) hL hUnit).hom ≫
                (DerivedCategory.Q.map (ρ_ L).hom ≫ DerivedCategory.Q.map (ρ_ L).inv) := by
            rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.comp_id]
        _ = (T.rightUnitor.inv.app (DerivedCategory.Q.obj L)) ≫
              ((T.comparison L (𝟙_ _) hL hUnit).hom ≫
                DerivedCategory.Q.map (ρ_ L).hom) ≫
              DerivedCategory.Q.map (ρ_ L).inv := by rw [Category.assoc]
        _ = (T.rightUnitor.inv.app (DerivedCategory.Q.obj L)) ≫
              T.rightUnitor.hom.app (DerivedCategory.Q.obj L) ≫
              DerivedCategory.Q.map (ρ_ L).inv := by rw [hru]
        _ = DerivedCategory.Q.map (ρ_ L).inv := by
            rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have hnat_ru : (T.rightUnitor.inv.app (single.obj M')) ≫
        ((T.tensor.map eg.inv).app (DerivedCategory.Q.obj (𝟙_ _))) =
        eg.inv ≫ T.rightUnitor.inv.app (DerivedCategory.Q.obj L) := by
      have h := T.rightUnitor.inv.naturality eg.inv
      exact h.symm
    have hnat_bi : (T.tensor.obj (single.obj M')).map (DerivedCategory.Q.map (inc ≫ aug)) ≫
        (T.tensor.map eg.inv).app (single.obj Z') =
        (T.tensor.map eg.inv).app (DerivedCategory.Q.obj (𝟙_ _)) ≫
          (T.tensor.obj (DerivedCategory.Q.obj L)).map (DerivedCategory.Q.map (inc ≫ aug)) :=
      (T.tensor.map eg.inv).naturality (DerivedCategory.Q.map (inc ≫ aug))
    have hnat_cmp : (T.tensor.obj (DerivedCategory.Q.obj L)).map (DerivedCategory.Q.map inc) ≫
        (T.comparison L P hL hP).hom =
        (T.comparison L (𝟙_ _) hL hUnit).hom ≫ DerivedCategory.Q.map (𝟙 L ⊗ₘ inc) := by
      have h := T.comparison_naturality (𝟙 L) inc hL hL hUnit hP
      rw [DerivedCategory.Q.map_id, T.tensor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h
    have hchain : (ρ_ L).inv ≫ (𝟙 L ⊗ₘ inc) ≫ (g ⊗ₘ 𝟙 P) ≫ eMP.hom ≫ augM =
        g ≫ single₀.map (ModuleCat.ofHom π) := by
      have hcomm_g : (𝟙 L ⊗ₘ inc) ≫ (g ⊗ₘ 𝟙 P) = (g ⊗ₘ 𝟙 _) ≫ (𝟙 (single₀.obj M') ⊗ₘ inc) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          Category.comp_id, Category.id_comp]
      have hru_nat : (ρ_ L).inv ≫ (g ⊗ₘ 𝟙 _) = g ≫ (ρ_ (single₀.obj M')).inv := by
        rw [MonoidalCategory.tensorHom_id]
        exact (MonoidalCategory.rightUnitor_inv_naturality g).symm
      rw [← Category.assoc (𝟙 L ⊗ₘ inc), hcomm_g, Category.assoc, ← Category.assoc (ρ_ L).inv,
        hru_nat, Category.assoc]
      congr 1
      exact singleTensorTwoTermIso_comp hK (ModuleCat.ofHom π) hπ_h
    have hsingle_aug : single.map (ModuleCat.ofHom augK) = DerivedCategory.Q.map (inc ≫ aug) := by
      change DerivedCategory.Q.map (single₀.map (ModuleCat.ofHom augK)) = _
      rw [← hinc_aug]
    change ((T.rightUnitor.inv.app (single.obj M')) ≫
        (T.tensor.obj (single.obj M')).map (single.map (ModuleCat.ofHom augK))) ≫
        ((T.tensor.map eg.inv).app (single.obj Z') ≫
          (T.tensor.obj (DerivedCategory.Q.obj L)).map eaug.inv ≫
          (T.comparison L P hL hP).hom ≫
          DerivedCategory.Q.map (g ⊗ₘ 𝟙 P) ≫
          DerivedCategory.Q.map eMP.hom ≫
          DerivedCategory.Q.map augM) =
      DerivedCategory.Q.map (single₀.map (ModuleCat.ofHom π))
    rw [hsingle_aug]
    calc ((T.rightUnitor.inv.app (single.obj M')) ≫
          (T.tensor.obj (single.obj M')).map (DerivedCategory.Q.map (inc ≫ aug))) ≫
          ((T.tensor.map eg.inv).app (single.obj Z') ≫
            (T.tensor.obj (DerivedCategory.Q.obj L)).map eaug.inv ≫
            (T.comparison L P hL hP).hom ≫
            DerivedCategory.Q.map (g ⊗ₘ 𝟙 P) ≫
            DerivedCategory.Q.map eMP.hom ≫
            DerivedCategory.Q.map augM)
        = (T.rightUnitor.inv.app (single.obj M')) ≫
            ((T.tensor.obj (single.obj M')).map (DerivedCategory.Q.map (inc ≫ aug)) ≫
              (T.tensor.map eg.inv).app (single.obj Z')) ≫
            (T.tensor.obj (DerivedCategory.Q.obj L)).map eaug.inv ≫
            (T.comparison L P hL hP).hom ≫
            DerivedCategory.Q.map (g ⊗ₘ 𝟙 P) ≫
            DerivedCategory.Q.map eMP.hom ≫
            DerivedCategory.Q.map augM := by simp only [Category.assoc]
      _ = ((T.rightUnitor.inv.app (single.obj M')) ≫
            (T.tensor.map eg.inv).app (DerivedCategory.Q.obj (𝟙_ _))) ≫
            ((T.tensor.obj (DerivedCategory.Q.obj L)).map (DerivedCategory.Q.map (inc ≫ aug)) ≫
              (T.tensor.obj (DerivedCategory.Q.obj L)).map eaug.inv) ≫
            (T.comparison L P hL hP).hom ≫
            DerivedCategory.Q.map (g ⊗ₘ 𝟙 P) ≫
            DerivedCategory.Q.map eMP.hom ≫
            DerivedCategory.Q.map augM := by rw [hnat_bi]; simp only [Category.assoc]
      _ = eg.inv ≫ (T.rightUnitor.inv.app (DerivedCategory.Q.obj L)) ≫
            ((T.tensor.obj (DerivedCategory.Q.obj L)).map (DerivedCategory.Q.map inc) ≫
              (T.comparison L P hL hP).hom) ≫
            DerivedCategory.Q.map (g ⊗ₘ 𝟙 P) ≫
            DerivedCategory.Q.map eMP.hom ≫
            DerivedCategory.Q.map augM := by
          rw [hnat_ru]
          have hcancel : (T.tensor.obj (DerivedCategory.Q.obj L)).map (DerivedCategory.Q.map (inc ≫ aug)) ≫
              (T.tensor.obj (DerivedCategory.Q.obj L)).map eaug.inv =
              (T.tensor.obj (DerivedCategory.Q.obj L)).map (DerivedCategory.Q.map inc) := by
            rw [DerivedCategory.Q.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
              ← CategoryTheory.Functor.map_comp]
            change _ ≫ (T.tensor.obj (DerivedCategory.Q.obj L)).map (eaug.hom ≫ eaug.inv) = _
            rw [Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
          rw [hcancel]
          simp only [Category.assoc]
      _ = eg.inv ≫ ((T.rightUnitor.inv.app (DerivedCategory.Q.obj L)) ≫
            (T.comparison L (𝟙_ _) hL hUnit).hom) ≫
            DerivedCategory.Q.map (𝟙 L ⊗ₘ inc) ≫
            DerivedCategory.Q.map (g ⊗ₘ 𝟙 P) ≫
            DerivedCategory.Q.map eMP.hom ≫
            DerivedCategory.Q.map augM := by rw [hnat_cmp]; simp only [Category.assoc]
      _ = eg.inv ≫ DerivedCategory.Q.map ((ρ_ L).inv ≫ (𝟙 L ⊗ₘ inc) ≫ (g ⊗ₘ 𝟙 P) ≫ eMP.hom ≫ augM) := by
          rw [hcomp_ru]
          simp only [CategoryTheory.Functor.map_comp]
      _ = eg.inv ≫ DerivedCategory.Q.map (g ≫ single₀.map (ModuleCat.ofHom π)) := by rw [hchain]
      _ = DerivedCategory.Q.map (single₀.map (ModuleCat.ofHom π)) := by
          rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
          change (eg.inv ≫ eg.hom) ≫ _ = _
          rw [Iso.inv_hom_id, Category.id_comp]
  refine ⟨e, he, fun e' he' => ?_⟩
  have _ : Epi (ModuleCat.ofHom π : M' ⟶ Q') :=
    (ModuleCat.epi_iff_surjective _).mpr hπ_surj
  apply Iso.ext
  exact single_epi_cancel (ModuleCat.ofHom π)
    ((derivedTensorProductRightUnitorIso (single.obj M')).inv ≫
      (T.tensor.obj (single.obj M')).map (single.map (ModuleCat.ofHom augK)))
    e he (he'.trans he.symm)

end DerivedFiberHelpers

section Derived

open CategoryTheory CochainComplex.DerivedTensor
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
variable {U : Presentation P R} {B : CommAlgCat.{u} P}

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The augmentation of the completed base to ℤ
is reduction modulo h followed by evaluation at q = 1. -/
@[expose] def completedBaseAug : Sh →+* ℤ :=
  let f := Polynomial.evalRingHom (1 : ℤ)
  have hf : Ideal.span {h} ≤ RingHom.ker f := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    simp only [SetLike.mem_coe, RingHom.mem_ker, f, h, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]))
  (Ideal.Quotient.lift _ f (fun a ha => hf ha)).comp (AdicCompletion.evalOneₐ _).toRingHom

section CompletedBaseAugHelpers

private theorem completedBaseAug_surjective :
    Function.Surjective completedBaseAug := fun z => by
  refine ⟨algebraMap S Sh (Polynomial.C z), ?_⟩
  dsimp only [completedBaseAug]
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (AdicCompletion.evalOneₐ (Ideal.span (Set.singleton h))).commutes (Polynomial.C z)]
  exact Polynomial.eval_C

private theorem completedBaseAug_ker :
    RingHom.ker completedBaseAug = Ideal.span {algebraMap S Sh h} := by
  let I : Ideal S := Ideal.span (Set.singleton h)
  ext x
  rw [RingHom.mem_ker]
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I x)
    have hp_eval : Polynomial.eval (1 : ℤ) p = 0 := by
      dsimp only [completedBaseAug] at hx
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hp] at hx
      exact hx
    have hp_mem : p ∈ I := Ideal.mem_span_singleton.mpr (Polynomial.dvd_iff_isRoot.mpr hp_eval)
    have h10 : AdicCompletion.evalOneₐ I x = 0 := by
      rw [← hp, Ideal.Quotient.eq_zero_iff_mem]
      exact hp_mem
    have hev0 : AdicCompletion.evalₐ I 1 x = 0 := by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 x)
      have hx' : x - algebraMap S Sh a ∈ (I ^ 1).map (algebraMap S Sh) := by
        rw [← completion_eval_ker I (Submodule.fg_span_singleton h) 1, RingHom.mem_ker]
        change AdicCompletion.evalₐ I 1 (x - algebraMap S Sh a) = 0
        rw [map_sub, (AdicCompletion.evalₐ I 1).commutes, ← ha]
        exact sub_self _
      rw [pow_one] at hx'
      have he1 : AdicCompletion.evalOneₐ I (x - algebraMap S Sh a) = 0 := by
        have : ∀ y ∈ I.map (algebraMap S Sh), AdicCompletion.evalOneₐ I y = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (map_zero _)
            (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
            (fun r _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hy
          rintro _ ⟨s, hs, rfl⟩
          rw [(AdicCompletion.evalOneₐ I).commutes]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
        exact this _ hx'
      have ha_zero : Ideal.Quotient.mk I a = 0 := by
        have hsub := sub_eq_zero.mp (by rwa [map_sub, h10] at he1)
        have hcomm : AdicCompletion.evalOneₐ I (algebraMap S Sh a) = Ideal.Quotient.mk I a :=
          (AdicCompletion.evalOneₐ I).commutes a
        rw [hcomm] at hsub
        exact hsub.symm
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ha_zero
    have hmem : x ∈ (I ^ 1).map (algebraMap S Sh) := by
      rw [← completion_eval_ker I (Submodule.fg_span_singleton h) 1]
      exact hev0
    rw [pow_one, Ideal.map_span] at hmem
    change x ∈ Ideal.span ((algebraMap S Sh) '' {h}) at hmem
    rwa [Set.image_singleton] at hmem
  · intro hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨u, rfl⟩ := hx
    rw [map_mul]
    have hh0 : completedBaseAug (algebraMap S Sh h) = 0 := by
      dsimp only [completedBaseAug]
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        (AdicCompletion.evalOneₐ I).commutes]
      change Polynomial.eval (1 : ℤ) h = 0
      simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
    rw [hh0, zero_mul]

end CompletedBaseAugHelpers

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The action of the completed base on the H-limit
comes from its action on the h-adic completion D of B. -/
@[expose] def OrderRing.completedBaseMap (Y : OrderRing U (completed B)) : Sh →+* Y.HLimit :=
  let f := ((algebraMap P B).comp (algebraMap S P)).toIntAlgHom
  let g := AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter B}) f
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
  Y.HSystem.of.comp g.toRingHom

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The module of completed coefficients is derived
complete for the principal ideal of the completed base generated by h. -/
theorem CompletionPair.derivedComplete {X : OrderRing U B} {Y : OrderRing U (completed B)}
    (c : CompletionPair X Y) :
    letI := Y.completedBaseMap.toAlgebra
    IsDerivedCompleteModule.{u,0} (Ideal.span {algebraMap S Sh h}) (ModuleCat.of Sh Y.HLimit) := by
  let _ : Algebra Sh Y.HLimit := Y.completedBaseMap.toAlgebra
  have hcomp : IsAdicComplete (Ideal.span {algebraMap S Sh h}) Y.HLimit := by
    let t₀ : X.HLimit := parameter X.HLimit
    let C := AdicCompletion (Ideal.span {t₀}) X.HLimit
    let eAlg : Y.HLimit ≃ₐ[P] completed X.HLimit := c.mixedEquiv.trans X.iteratedEquiv
    let e : Y.HLimit ≃+* C := eAlg.toRingEquiv
    have hbase_h : Y.completedBaseMap (algebraMap S Sh h) = parameter Y.HLimit := by
      have hmap : AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter B})
          ((algebraMap P B).comp (algebraMap S P)).toIntAlgHom
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
          (AdicCompletion.of (Ideal.span {h}) S h) =
          toCompletion B (parameter B) :=
        AdicCompletion.mapₐ_of _ _ h
      have hpar : toCompletion B (parameter B) = parameter (completed B) :=
        (toCompletion B).commutes (algebraMap S P h)
      exact congrArg Y.HSystem.of (hmap.trans hpar)
    have he_par : e (parameter Y.HLimit) = algebraMap X.HLimit C t₀ := by
      have h1 : eAlg (parameter Y.HLimit) = parameter (completed X.HLimit) :=
        eAlg.commutes (algebraMap S P h)
      have h2 : parameter (completed X.HLimit) =
          toCompletion X.HLimit (parameter X.HLimit) :=
        ((toCompletion X.HLimit).commutes (algebraMap S P h)).symm
      exact h1.trans h2
    have hmem_iff : ∀ (n : ℕ) (x : Y.HLimit),
        x ∈ (Ideal.span {algebraMap S Sh h}) ^ n • (⊤ : Submodule Sh Y.HLimit) ↔
          e x ∈ (Ideal.span {t₀}) ^ n • (⊤ : Submodule X.HLimit C) := by
      intro n x
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists,
        Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨y, -, hy⟩
        refine ⟨e y, Submodule.mem_top, ?_⟩
        have hhy : parameter Y.HLimit ^ n * y = x := by
          rw [Algebra.smul_def, map_pow] at hy
          change Y.completedBaseMap (algebraMap S Sh h) ^ n * y = x at hy
          rwa [hbase_h] at hy
        change algebraMap X.HLimit C (t₀ ^ n) * e y = e x
        rw [map_pow, ← he_par, ← map_pow, ← map_mul, hhy]
      · rintro ⟨z, -, hz⟩
        refine ⟨e.symm z, Submodule.mem_top, ?_⟩
        change Y.completedBaseMap (algebraMap S Sh h ^ n) * e.symm z = x
        rw [map_pow, hbase_h]
        apply e.injective
        rw [map_mul, map_pow, RingEquiv.apply_symm_apply, he_par, ← map_pow]
        exact hz
    have _ : IsAdicComplete (Ideal.span {t₀}) C :=
      AdicCompletion.isAdicComplete (Submodule.fg_span_singleton t₀)
    refine { haus' := ?_, prec' := ?_ }
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply IsHausdorff.haus' (I := Ideal.span {t₀}) (M := C)
      intro n
      rw [SModEq.sub_mem, sub_zero, ← hmem_iff n x]
      have hn := hx n
      rw [SModEq.sub_mem, sub_zero] at hn
      exact hn
    · intro f hf
      have hfC : ∀ {m n : ℕ}, m ≤ n →
          e (f m) ≡ e (f n) [SMOD (Ideal.span {t₀}) ^ m • (⊤ : Submodule X.HLimit C)] := by
        intro m n hmn
        rw [SModEq.sub_mem, ← map_sub, ← hmem_iff m (f m - f n)]
        exact SModEq.sub_mem.mp (hf hmn)
      obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {t₀}) (M := C) inferInstance hfC
      refine ⟨e.symm L, fun n => ?_⟩
      rw [SModEq.sub_mem, hmem_iff n (f n - e.symm L)]
      have hsub : e (f n - e.symm L) = e (f n) - L := by
        rw [map_sub, RingEquiv.apply_symm_apply]
      rw [hsub]
      exact SModEq.sub_mem.mp (hL n)
  exact isDerivedCompleteModule_of_isAdicComplete_dc.{u} Sh
    (Ideal.span {algebraMap S Sh h}) Y.HLimit hcomp

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. Derived reduction along q ↦ 1 on modules
over the completed base. Universe lifts put the base and ℤ in the same universe
as the coefficient algebra, as required by the derived tensor bifunctor. -/
@[expose] def derivedSpecialization :
    ModuleCat.{u} (ULift.{u} Sh) ⥤ DerivedCategory (ModuleCat.{u} (ULift.{u} Sh)) :=
  let K := ULift.{u} Sh
  letI := (completedBaseAug.ulift : K →+* ULift.{u} ℤ).toAlgebra
  let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
  single ⋙ (canonicalDerivedTensorProductFunctor K).flip.obj (single.obj (ModuleCat.of K (ULift.{u} ℤ)))

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The natural map from M in degree zero to
M ⊗ᴸ ℤ applies the completed-base augmentation in the second tensor factor. -/
@[expose] def toDerivedSpecialization (M : ModuleCat.{u} (ULift.{u} Sh)) :
    (DerivedCategory.singleFunctor _ 0).obj M ⟶ derivedSpecialization.obj M :=
  let K := ULift.{u} Sh
  let aug : K →+* ULift.{u} ℤ := completedBaseAug.ulift
  letI := aug.toAlgebra
  let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
  (derivedTensorProductRightUnitorIso (single.obj M)).inv ≫
    ((canonicalDerivedTensorProductFunctor K).obj (single.obj M)).map
      (single.map (ModuleCat.ofHom (Algebra.linearMap K (ULift.{u} ℤ))))

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The derived tensor is the ordinary quotient
in degree zero. The comparison carries the derived base-change arrow to the
quotient map, which specifies its normalization on all elements. -/
theorem CompletionPair.exists_derivedFiberIso {X : OrderRing U B} {Y : OrderRing U (completed B)}
    (c : CompletionPair X Y) :
    let K := ULift.{u} Sh
    letI := (Y.completedBaseMap.comp (ULift.ringEquiv : K ≃+* Sh).toRingHom).toAlgebra
    let M := ModuleCat.of K Y.HLimit
    let I := Ideal.span {parameter Y.HLimit}
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
    ∃! e : derivedSpecialization.obj M ≅ single.obj (ModuleCat.of K (Y.HLimit ⧸ I)),
      toDerivedSpecialization M ≫ e.hom = single.map (ModuleCat.ofHom (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  let K := ULift.{u} Sh
  let _ : Algebra K Y.HLimit := (Y.completedBaseMap.comp (ULift.ringEquiv : K ≃+* Sh).toRingHom).toAlgebra
  let _ : Algebra K (ULift.{u} ℤ) := (completedBaseAug.ulift : K →+* ULift.{u} ℤ).toAlgebra
  let hK : K := ULift.up (algebraMap S Sh h)
  have hrK : Function.Injective (hK * ·) := by
    intro x y hxy
    apply ULift.ringEquiv.injective
    have h1 := congrArg ULift.ringEquiv hxy
    rw [map_mul, map_mul] at h1
    exact adicCompletion_principal_regular h h_isRegular_S h1
  have haug_h : ∀ x : K, (Algebra.linearMap K (ULift.{u} ℤ)) (hK • x) = 0 := by
    intro x
    change completedBaseAug.ulift (hK * x) = 0
    rw [map_mul]
    have h0 : completedBaseAug.ulift hK = 0 := by
      apply ULift.ringEquiv.injective
      change completedBaseAug (algebraMap S Sh h) = 0
      rw [← RingHom.mem_ker, completedBaseAug_ker]
      exact Ideal.mem_span_singleton_self _
    rw [h0, zero_mul]
  have haug_surj : Function.Surjective (Algebra.linearMap K (ULift.{u} ℤ)) := by
    intro z
    obtain ⟨s, hs⟩ := completedBaseAug_surjective z.down
    refine ⟨ULift.up s, ?_⟩
    exact ULift.ext hs
  have haug_ker : ∀ x : K, (Algebra.linearMap K (ULift.{u} ℤ)) x = 0 → ∃ y : K, hK * y = x := by
    intro x hx
    have hx' : x.down ∈ RingHom.ker completedBaseAug := congrArg ULift.down hx
    rw [completedBaseAug_ker, Ideal.mem_span_singleton] at hx'
    obtain ⟨y, hy⟩ := hx'
    exact ⟨ULift.up y, ULift.ext hy.symm⟩
  have hbase_h : Y.completedBaseMap (algebraMap S Sh h) = parameter Y.HLimit := by
    have hmap : AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter B})
        ((algebraMap P B).comp (algebraMap S P)).toIntAlgHom
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
        (AdicCompletion.of (Ideal.span {h}) S h) =
        toCompletion B (parameter B) :=
      AdicCompletion.mapₐ_of _ _ h
    have hpar : toCompletion B (parameter B) = parameter (completed B) :=
      (toCompletion B).commutes (algebraMap S P h)
    exact congrArg Y.HSystem.of (hmap.trans hpar)
  have hsmul_h : ∀ m : Y.HLimit, hK • m = parameter Y.HLimit * m := fun m => by
    change Y.completedBaseMap (algebraMap S Sh h) * m = parameter Y.HLimit * m
    rw [hbase_h]
  have hrM : Function.Injective (fun m : Y.HLimit => hK • m) := by
    intro m₁ m₂ hm
    dsimp only at hm
    rw [hsmul_h, hsmul_h] at hm
    exact Y.H_limit_regular hm
  let I : Ideal Y.HLimit := Ideal.span {parameter Y.HLimit}
  have hπ_surj : Function.Surjective (Ideal.Quotient.mkₐ K I).toLinearMap :=
    Ideal.Quotient.mk_surjective
  have hπ_ker : ∀ m : Y.HLimit, (Ideal.Quotient.mkₐ K I).toLinearMap m = 0 →
      ∃ m' : Y.HLimit, hK • m' = m := by
    intro m hm
    have hmem : m ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hm
    obtain ⟨m', hm'⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨m', (hsmul_h m').trans hm'.symm⟩
  have hπ_h : ∀ m : Y.HLimit, (Ideal.Quotient.mkₐ K I).toLinearMap (hK • m) = 0 := by
    intro m
    rw [hsmul_h]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨m, rfl⟩)
  exact derivedSpecialization_existsUnique_iso K (ULift.{u} ℤ) hK hrK
    (Algebra.linearMap K (ULift.{u} ℤ)) haug_h haug_surj haug_ker
    Y.HLimit hrM (Y.HLimit ⧸ I) (Ideal.Quotient.mkₐ K I).toLinearMap hπ_surj hπ_ker hπ_h

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The comparison normalized by the quotient map. -/
@[expose] def CompletionPair.derivedFiberIso {X : OrderRing U B} {Y : OrderRing U (completed B)}
    (c : CompletionPair X Y) := c.exists_derivedFiberIso.exists.choose

section Naturality
variable {P' : Type u} [CommRing P'] [Algebra S P'] {R' : Type*} [CommRing R'] [Algebra S R']
variable {U' : Presentation P' R'} {B' : CommAlgCat.{u} P'}

section OverBaseHelpers

private theorem completedMap_over_sec4 {V : Presentation P R} {W : Presentation P' R'}
    (f : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : P) :
    f.completedMap (algebraMap P (completed (V.toAmbient.Bf V.J)) x) =
      algebraMap P' (completed (W.toAmbient.Bf W.J)) (f.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let z := algebraMap P (V.toAmbient.Ef V.J p) x
  have hz : (⟨f.localized p z, f.maps_fraction p z⟩ : W.toAmbient.Ef W.J p) =
      algebraMap P' (W.toAmbient.Ef W.J p) (f.toRingHom x) :=
    Subtype.ext (IsLocalization.map_eq _ _)
  have hl : toCompletion _ (V.toAmbient.includeFraction V.J p z) =
      algebraMap P (completed (V.toAmbient.Bf V.J)) x :=
    ((toCompletion _).comp (V.toAmbient.includeFraction V.J p)).commutes x
  rw [← hl, f.completedMap_apply, hz]
  exact ((toCompletion _).comp (W.toAmbient.includeFraction W.J p)).commutes _

private theorem setup_map_over_sec4 (V : Setup P R) (W : Setup P' R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) (x : P) :
    V.map W f (algebraMap P V.D x) = algebraMap P' W.D (f.toRingHom x) := by
  have hh := completedMap_over_sec4 f x
  exact (congrArg (W.fractionEquiv.symm ∘ f.completedMap) (V.fractionEquiv.commutes x)).trans
    ((congrArg W.fractionEquiv.symm hh).trans (W.fractionEquiv.symm.commutes _))

private theorem completedBase_map_comp_eq {A : CommAlgCat.{u} P} {A' : CommAlgCat.{u} P'}
    (φ : completed A →+* completed A')
    (hφ : ∀ s : S, φ (algebraMap P (completed A) (algebraMap S P s)) =
      algebraMap P' (completed A') (algebraMap S P' s)) :
    let g₁ := AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter A})
      ((algebraMap P A).comp (algebraMap S P)).toIntAlgHom
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
    let g₂ := AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter A'})
      ((algebraMap P' A').comp (algebraMap S P')).toIntAlgHom
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
    φ.comp g₁.toRingHom = g₂.toRingHom := by
  intro g₁ g₂
  have hcomp : (φ.comp g₁.toRingHom).comp (algebraMap S Sh) = g₂.toRingHom.comp (algebraMap S Sh) := by
    apply RingHom.ext
    intro s
    have h1 : g₁ (algebraMap S Sh s) = algebraMap P (completed A) (algebraMap S P s) := by
      change g₁ (AdicCompletion.of (Ideal.span {h}) S s) = _
      rw [AdicCompletion.mapₐ_of]
      exact (toCompletion A).commutes (algebraMap S P s)
    have h2 : g₂ (algebraMap S Sh s) = algebraMap P' (completed A') (algebraMap S P' s) := by
      change g₂ (AdicCompletion.of (Ideal.span {h}) S s) = _
      rw [AdicCompletion.mapₐ_of]
      exact (toCompletion A').commutes (algebraMap S P' s)
    change φ (g₁ (algebraMap S Sh s)) = g₂ (algebraMap S Sh s)
    rw [h1, h2, hφ s]
  let J : Ideal (AdicCompletion (Ideal.span {parameter A'}) A') :=
    (Ideal.span {parameter A'}).map (algebraMap A' (AdicCompletion (Ideal.span {parameter A'}) A'))
  refine adicCompletion_hom_ext (Ideal.span {h}) (Submodule.fg_span_singleton h) J
    (adicCompletion_separated (Ideal.span {parameter A'}) (Submodule.fg_span_singleton _))
    hcomp ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
  change (φ.comp g₁.toRingHom) (algebraMap S Sh h) ∈ J
  rw [show (φ.comp g₁.toRingHom) (algebraMap S Sh h) = g₂ (algebraMap S Sh h) from
    RingHom.congr_fun hcomp h]
  change g₂ (AdicCompletion.of (Ideal.span {h}) S h) ∈ J
  rw [AdicCompletion.mapₐ_of]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

end OverBaseHelpers

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Maps of presentations on the q-PD adic completions
commute with the action of the completed base. -/
theorem Setup.completedMap_overBase (V : Setup P R) (W : Setup P' R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) :
    (V.completedMap W f).comp (OrderRing.onD V).completedBaseMap = (OrderRing.onD W).completedBaseMap := by
  have hφ : ∀ s : S, V.map W f (algebraMap P V.D (algebraMap S P s)) =
      algebraMap P' W.D (algebraMap S P' s) := fun s => by
    rw [setup_map_over_sec4 V W f, f.over s]
  have hbase := completedBase_map_comp_eq (A := V.B) (A' := W.B) (V.map W f) hφ
  apply RingHom.ext
  intro z
  change (V.completedMap W f) ((OrderRing.onD V).HSystem.of _) = (OrderRing.onD W).HSystem.of _
  exact (System.map_of (OrderRing.onD V).HSystem (OrderRing.onD W).HSystem (V.map W f)
    id monotone_id (V.map_H W f) _).trans
    (congrArg (OrderRing.onD W).HSystem.of (RingHom.congr_fun hbase z))

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The local fractional construction is also over the completed base. -/
theorem Presentation.localCompletedMap_overBase (V : Presentation P R) (W : Presentation P' R')
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (poly' : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P'))
    (f : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    (V.localCompletedMap W poly poly' f).comp (OrderRing.localD V poly).completedBaseMap =
      (OrderRing.localD W poly').completedBaseMap := by
  have hφ : ∀ s : S, f.completedMap (algebraMap P (completed (V.toAmbient.Bf V.J)) (algebraMap S P s)) =
      algebraMap P' (completed (W.toAmbient.Bf W.J)) (algebraMap S P' s) := fun s => by
    rw [completedMap_over_sec4 f, f.over s]
  have hbase := completedBase_map_comp_eq (A := V.toAmbient.Bf V.J) (A' := W.toAmbient.Bf W.J)
    f.completedMap hφ
  apply RingHom.ext
  intro z
  change (V.localCompletedMap W poly poly' f) ((OrderRing.localD V poly).HSystem.of _) =
    (OrderRing.localD W poly').HSystem.of _
  exact (System.map_of (OrderRing.localD V poly).HSystem (OrderRing.localD W poly').HSystem
    f.completedMap id monotone_id (V.local_map_H W poly poly' f) _).trans
    (congrArg (OrderRing.localD W poly').HSystem.of (RingHom.congr_fun hbase z))

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. Applying derived base change to a coefficient
map and then the comparison agrees with first taking the comparison and then the
map of ordinary quotients in degree zero. -/
theorem CompletionPair.derivedFiberIso_natural {X : OrderRing U B} {Y : OrderRing U (completed B)}
    {X' : OrderRing U' B'} {Y' : OrderRing U' (completed B')}
    (c : CompletionPair X Y) (c' : CompletionPair X' Y') :
    let K := ULift.{u} Sh
    let down := (ULift.ringEquiv : K ≃+* Sh).toRingHom
    letI := (Y.completedBaseMap.comp down).toAlgebra
    letI := (Y'.completedBaseMap.comp down).toAlgebra
    let I := Ideal.span {parameter Y.HLimit}
    let I' := Ideal.span {parameter Y'.HLimit}
    ∀ (g : Y.HLimit →ₐ[K] Y'.HLimit) (hg : I ≤ I'.comap g),
      derivedSpecialization.map (ModuleCat.ofHom g.toLinearMap) ≫ c'.derivedFiberIso.hom =
        c.derivedFiberIso.hom ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).map
          (ModuleCat.ofHom (Ideal.quotientMapₐ I' g hg).toLinearMap) := by
  intro K down
  let _ : Algebra K Y.HLimit := (Y.completedBaseMap.comp down).toAlgebra
  let _ : Algebra K Y'.HLimit := (Y'.completedBaseMap.comp down).toAlgebra
  let _ : Algebra K (ULift.{u} ℤ) := (completedBaseAug.ulift : K →+* ULift.{u} ℤ).toAlgebra
  intro I I' g hg
  let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
  let M := ModuleCat.of K Y.HLimit
  let M' := ModuleCat.of K Y'.HLimit
  let π : M ⟶ ModuleCat.of K (Y.HLimit ⧸ I) :=
    ModuleCat.ofHom (Ideal.Quotient.mkₐ K I).toLinearMap
  let π' : M' ⟶ ModuleCat.of K (Y'.HLimit ⧸ I') :=
    ModuleCat.ofHom (Ideal.Quotient.mkₐ K I').toLinearMap
  have _ : Epi π := (ModuleCat.epi_iff_surjective π).mpr Ideal.Quotient.mk_surjective
  have hc : toDerivedSpecialization M ≫ c.derivedFiberIso.hom = single.map π :=
    c.exists_derivedFiberIso.exists.choose_spec
  have hc' : toDerivedSpecialization M' ≫ c'.derivedFiberIso.hom = single.map π' :=
    c'.exists_derivedFiberIso.exists.choose_spec
  refine single_epi_cancel π (toDerivedSpecialization M) c.derivedFiberIso hc ?_
  have hnat : toDerivedSpecialization M ≫ derivedSpecialization.map (ModuleCat.ofHom g.toLinearMap) =
      single.map (ModuleCat.ofHom g.toLinearMap) ≫ toDerivedSpecialization M' := by
    let T := canonicalDerivedTensorProduct K
    let fZ := single.map (ModuleCat.ofHom (Algebra.linearMap K (ULift.{u} ℤ)))
    have hru : single.map (ModuleCat.ofHom g.toLinearMap) ≫ T.rightUnitor.inv.app (single.obj M') =
        T.rightUnitor.inv.app (single.obj M) ≫
          (T.tensor.map (single.map (ModuleCat.ofHom g.toLinearMap))).app
            (single.obj (ModuleCat.of K K)) :=
      T.rightUnitor.inv.naturality (single.map (ModuleCat.ofHom g.toLinearMap))
    have hbi := (T.tensor.map (single.map (ModuleCat.ofHom g.toLinearMap))).naturality fZ
    change ((T.rightUnitor.inv.app (single.obj M)) ≫
        (T.tensor.obj (single.obj M)).map fZ) ≫
        (T.tensor.map (single.map (ModuleCat.ofHom g.toLinearMap))).app _ =
      single.map (ModuleCat.ofHom g.toLinearMap) ≫
        (T.rightUnitor.inv.app (single.obj M')) ≫ (T.tensor.obj (single.obj M')).map fZ
    rw [Category.assoc, hbi, ← Category.assoc, ← hru, Category.assoc]
  rw [← Category.assoc, hnat, Category.assoc, hc', ← Category.assoc, hc,
    ← single.map_comp, ← single.map_comp]
  congr 1

end Naturality

/-- Paper: ADII Example 4.1.1, p. 8. In the empty identity presentation h acts
nontrivially before base change and the derived reduction has nonzero unit class.
The base augmentation kills h and preserves one. -/
theorem empty_derivedFiber_witness :
    let V := empty_setup.choose
    parameter V.ccD ≠ 0 ∧ (Ideal.Quotient.mk (Ideal.span {parameter V.ccD}) 1) ≠ 0 ∧
      (CompletionPair.regular V).derivedFiberIso.hom ≠ 0 ∧
      completedBaseAug (algebraMap S Sh h) = 0 ∧ completedBaseAug 1 ≠ 0 := by
  let V := empty_setup.choose
  have hV : V.indices = ∅ ∧ V.ε = AlgHom.id S S := empty_setup.choose_spec
  let e : completed (CommAlgCat.of S S) ≃ₐ[S] V.ccD := (empty_ccD V hV.1).exists.choose
  have haug_h : completedBaseAug (algebraMap S Sh h) = 0 := by
    rw [← RingHom.mem_ker, completedBaseAug_ker]
    exact Ideal.mem_span_singleton_self _
  have haug_one : completedBaseAug 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hh_ne : algebraMap S Sh h ≠ 0 := by
    intro h0
    have hev := congrArg (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) 2) h0
    rw [map_zero, (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) 2).commutes] at hev
    have hmem : h ∈ Ideal.span {h} ^ 2 := Ideal.Quotient.eq_zero_iff_mem.mp hev
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hhu : h * u = 1 := h_isRegular_S (by
      change h * (h * u) = h * 1
      rw [← mul_assoc, ← sq, ← hu, mul_one])
    have hev1 := congrArg (Polynomial.eval (1 : ℤ)) hhu
    simp only [h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_self, zero_mul] at hev1
    exact zero_ne_one hev1
  have hpar_ne : parameter V.ccD ≠ 0 := by
    intro h0
    have hh_ne' : parameter (completed (CommAlgCat.of S S)) ≠ 0 := hh_ne
    apply hh_ne'
    apply e.injective
    rw [map_zero]
    exact (e.commutes h).trans h0
  have hmk_ne : (Ideal.Quotient.mk (Ideal.span {parameter V.ccD}) 1) ≠ 0 := by
    intro h0
    have hmem : (1 : V.ccD) ∈ Ideal.span {parameter V.ccD} := Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    let f : V.ccD →+* Sh := e.symm.toRingHom
    have hf_par : f (parameter V.ccD) = algebraMap S Sh h := e.symm.commutes h
    have h1 := congrArg (completedBaseAug.comp f) hu
    rw [map_one, map_mul, RingHom.comp_apply, hf_par, haug_h, zero_mul] at h1
    exact one_ne_zero h1
  have hiso_ne : (CompletionPair.regular V).derivedFiberIso.hom ≠ 0 := by
    intro h0
    let K := ULift.{0} Sh
    let _ : Algebra K V.ccD :=
      ((OrderRing.onD V).completedBaseMap.comp (ULift.ringEquiv : K ≃+* Sh).toRingHom).toAlgebra
    let I : Ideal V.ccD := Ideal.span {parameter V.ccD}
    let Q := ModuleCat.of K (V.ccD ⧸ I)
    let single := DerivedCategory.singleFunctor (ModuleCat.{0} K) 0
    have hid0 : single.map (𝟙 Q) = single.map (0 : Q ⟶ Q) := by
      rw [single.map_id, single.map_zero]
      have h1 := (CompletionPair.regular V).derivedFiberIso.inv_hom_id
      change (CompletionPair.regular V).derivedFiberIso.inv ≫
          (CompletionPair.regular V).derivedFiberIso.hom = 𝟙 (single.obj Q) at h1
      rw [h0, Limits.comp_zero] at h1
      exact h1.symm
    have hidQ : (𝟙 Q : Q ⟶ Q) = 0 := single.map_injective hid0
    have h1 : (𝟙 Q : Q ⟶ Q) (Ideal.Quotient.mk I 1) = (0 : Q ⟶ Q) (Ideal.Quotient.mk I 1) :=
      ConcreteCategory.congr_hom hidQ (Ideal.Quotient.mk I 1)
    exact hmk_ne h1
  exact ⟨hpar_ne, hmk_ne, hiso_ne, haug_h, haug_one⟩

end Derived

open TauCeti CategoryTheory.Limits

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. Both p and h generate the ideal of completion. -/
@[expose] def primeIdeal (p : Nat.Primes) (A : CommAlgCat.{u} P) : Ideal A :=
  Ideal.span {(p.val : A), parameter A}

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The ordinary completion for powers of (p,h). -/
@[expose] def primeCompletion (p : Nat.Primes) (A : CommAlgCat.{u} P) : CommAlgCat.{u} P :=
  CommAlgCat.of P (AdicCompletion (primeIdeal p A) A)

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. A coefficient map induces the levelwise map on (p,h)-adic completions. -/
@[expose] def primeCompletionMap (p : Nat.Primes) {A A' : CommAlgCat.{u} P} (f : A →ₐ[P] A') :
    primeCompletion p A →ₐ[P] primeCompletion p A' :=
  AdicCompletion.mapₐ f (Ideal.map_le_iff_le_comap.mp (by
    simp only [primeIdeal, parameter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_natCast, AlgHom.commutes, le_refl]))

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The integral inclusion of the p-th factor in the coproduct B. -/
@[expose] def Setup.factorToB (V : Setup P R) (p : Nat.Primes) : V.E p →ₐ[P] V.B :=
  (Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P (V.E l)) p).hom

section PrimeCompletionHelpers

private theorem ideal_sup_pow_le_iSup {A : Type*} [CommRing A] (I J : Ideal A) (k : ℕ) :
    (I ⊔ J) ^ k ≤ ⨆ i ∈ Finset.range (k + 1), I ^ i ⊓ J ^ (k - i) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine le_iSup₂_of_le 0 (Finset.mem_range.mpr (Nat.zero_lt_one)) ?_
    simp only [Nat.sub_zero, pow_zero]
    exact le_inf le_rfl le_rfl
  | succ k ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Ideal.mul_sup]
    refine sup_le ?_ ?_
    · refine le_iSup₂_of_le (i + 1) (Finset.mem_range.mpr (by omega)) ?_
      rw [Nat.succ_sub_succ]
      refine le_inf ?_ ?_
      · rw [pow_succ]
        exact Ideal.mul_mono_left inf_le_left
      · exact Ideal.mul_le_left.trans inf_le_right
    · refine le_iSup₂_of_le i (Finset.mem_range.mpr (by omega)) ?_
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub]
      refine le_inf ?_ ?_
      · exact Ideal.mul_le_left.trans inf_le_left
      · rw [pow_succ]
        exact Ideal.mul_mono_left inf_le_right

private theorem primeIdeal_pow_two_mul_le (p : Nat.Primes) (A : CommAlgCat.{u} P) (n : ℕ) :
    primeIdeal p A ^ (2 * n) ≤ level (parameter A) n ⊔ level (p.val : A) n := by
  have hpi : primeIdeal p A = Ideal.span {parameter A} ⊔ Ideal.span {(p.val : A)} := by
    rw [primeIdeal, Ideal.span_insert, sup_comm]
  rw [hpi]
  refine (ideal_sup_pow_le_iSup _ _ (2 * n)).trans (iSup₂_le fun i hi => ?_)
  have hik : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h : n ≤ i
  · exact (inf_le_left.trans (Ideal.pow_le_pow_right h)).trans le_sup_left
  · have h' : n ≤ 2 * n - i := by omega
    exact (inf_le_right.trans (Ideal.pow_le_pow_right h')).trans le_sup_right

private theorem prime_pow_sup_le_primeIdeal_pow (p : Nat.Primes) (A : CommAlgCat.{u} P) (n : ℕ) :
    level (parameter A) n ⊔ level (p.val : A) n ≤ primeIdeal p A ^ n := by
  refine sup_le ?_ ?_
  · exact Ideal.pow_right_mono
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))) n
  · exact Ideal.pow_right_mono
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))) n

private theorem prime_pow_comap_le (p : Nat.Primes) {A A' : CommAlgCat.{u} P} (f : A →ₐ[P] A')
    (a k : ℕ) :
    level (parameter A) a ⊔ level (p.val : A) k ≤
      (level (parameter A') a ⊔ level (p.val : A') k).comap f.toRingHom := by
  refine sup_le ?_ ?_
  · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
    have hpar : f (parameter A) = parameter A' := f.commutes (algebraMap S P h)
    rw [hpar]
    exact Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, map_natCast]
    exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)

private theorem adicCompletion_map_bijective_of_prime_pow (p : Nat.Primes)
    {A A' : CommAlgCat.{u} P} (f : A →ₐ[P] A')
    (hbij : ∀ n : ℕ+,
      Function.Bijective (Ideal.quotientMap
        (level (parameter A') n.val ⊔ level (p.val : A') n.val) f.toRingHom
        (prime_pow_comap_le p f n.val n.val))) :
    Function.Bijective (primeCompletionMap p f) := by
  let M := primeIdeal p A
  let M' := primeIdeal p A'
  have hmem_of_map : ∀ (n : ℕ+) (a : A),
      f a ∈ level (parameter A') n.val ⊔ level (p.val : A') n.val →
        a ∈ level (parameter A) n.val ⊔ level (p.val : A) n.val := by
    intro n a ha
    have hz : Ideal.quotientMap (level (parameter A') n.val ⊔ level (p.val : A') n.val)
        f.toRingHom (prime_pow_comap_le p f n.val n.val)
        (Ideal.Quotient.mk _ a) = 0 := by
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    have ha0 : Ideal.Quotient.mk (level (parameter A) n.val ⊔ level (p.val : A) n.val) a = 0 :=
      (hbij n).1 (hz.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha0
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    have hfM : M ≤ M'.comap f := by
      dsimp only [M, M', primeIdeal]
      rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · change f (p.val : A) ∈ primeIdeal p A'
        rw [map_natCast]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · change f (parameter A) ∈ primeIdeal p A'
        rw [show f (parameter A) = parameter A' from f.commutes (algebraMap S P h)]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    let z : AdicCompletion M A := x - y
    have hsub : AdicCompletion.mapₐ f hfM z = 0 := by
      change primeCompletionMap p f (x - y) = 0
      rw [map_sub, hxy, sub_self]
    change z = 0
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero]
    cases n with
    | zero =>
      have htop : M ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ M 0 z)
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, htop]
      exact Submodule.mem_top
    | succ m =>
      let n' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ M (2 * n'.val) z)
      have hfa : Ideal.Quotient.mk (M' ^ (2 * n'.val)) (f a) = 0 := by
        have he := congrArg (AdicCompletion.evalₐ M' (2 * n'.val)) hsub
        rw [map_zero, AdicCompletion.evalₐ_mapₐ, ← ha, Ideal.quotientMap_mk] at he
        exact he
      have hfa_mem : f a ∈ level (parameter A') n'.val ⊔ level (p.val : A') n'.val :=
        primeIdeal_pow_two_mul_le p A' n'.val (Ideal.Quotient.eq_zero_iff_mem.mp hfa)
      have ha_mem : a ∈ M ^ n'.val :=
        prime_pow_sup_le_primeIdeal_pow p A n'.val (hmem_of_map n' a hfa_mem)
      have hfac := AdicCompletion.factor_evalₐTC (I := M) (m := n'.val) (n := 2 * n'.val)
        (by omega) z
      change AdicCompletion.evalₐ M n'.val z = 0
      rw [← hfac, ← ha]
      change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ a) = 0
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha_mem
  · intro y
    have hlift : ∀ n : ℕ, ∃ a : A, ∃ b : A',
        AdicCompletion.evalₐ M' (2 * (n + 1)) y = Ideal.Quotient.mk (M' ^ (2 * (n + 1))) b ∧
        f a - b ∈ M' ^ (2 * (n + 1)) := by
      intro n
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ M' (2 * (n + 1)) y)
      let k : ℕ+ := ⟨2 * (n + 1), by omega⟩
      obtain ⟨z, hz⟩ := (hbij k).2 (Ideal.Quotient.mk _ b)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz
      exact ⟨a, b, hb.symm, prime_pow_sup_le_primeIdeal_pow p A' k.val hz⟩
    choose a b hb hab using hlift
    have hcauchy : ∀ n : ℕ, a n ≡ a (n + 1) [SMOD (M ^ n • ⊤ : Submodule A A)] := by
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      let k : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hbb : b n - b (n + 1) ∈ M' ^ (2 * (n + 1)) := by
        have hfac := AdicCompletion.factor_evalₐTC (I := M') (m := 2 * (n + 1))
          (n := 2 * (n + 2)) (by omega) y
        rw [hb n, hb (n + 1)] at hfac
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
          (Ideal.Quotient.mk _ (b (n + 1))) = Ideal.Quotient.mk _ (b n) at hfac
        rw [Ideal.Quotient.factor_mk] at hfac
        exact Ideal.Quotient.eq.mp hfac.symm
      have hab' : f (a (n + 1)) - b (n + 1) ∈ M' ^ (2 * (n + 1)) :=
        Ideal.pow_le_pow_right (by omega) (hab (n + 1))
      have hdiff : f (a n - a (n + 1)) ∈ M' ^ (2 * (n + 1)) := by
        have heq : f (a n - a (n + 1)) =
            (f (a n) - b n) + (b n - b (n + 1)) - (f (a (n + 1)) - b (n + 1)) := by
          rw [map_sub]; ring
        rw [heq]
        exact (M' ^ (2 * (n + 1))).sub_mem ((M' ^ (2 * (n + 1))).add_mem (hab n) hbb) hab'
      have ha_mem := hmem_of_map k (a n - a (n + 1)) (primeIdeal_pow_two_mul_le p A' k.val hdiff)
      exact Ideal.pow_le_pow_right (Nat.le_succ n)
        (prime_pow_sup_le_primeIdeal_pow p A k.val ha_mem)
    let cs : AdicCompletion.AdicCauchySequence M A :=
      AdicCompletion.AdicCauchySequence.mk M A a hcauchy
    refine ⟨AdicCompletion.mk M A cs, AdicCompletion.ext_evalₐ fun n => ?_⟩
    change AdicCompletion.evalₐ M' n (AdicCompletion.mapₐ f _ (AdicCompletion.mk M A cs)) =
      AdicCompletion.evalₐ M' n y
    rw [AdicCompletion.evalₐ_mapₐ, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    have hfac := AdicCompletion.factor_evalₐTC (I := M') (m := n) (n := 2 * (n + 1)) (by omega) y
    rw [← hfac, hb n]
    change Ideal.Quotient.mk (M' ^ n) (f (a n)) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ (b n))
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact Ideal.pow_le_pow_right (by omega) (hab n)

private theorem isUnit_of_mem_primeDenoms_mod_pow {A : Type*} [CommRing A]
    (p : Nat.Primes) (k : ℕ) {x : A} (hx : x ∈ primeDenoms p A) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(p.val : A) ^ k}) x) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hndvd : ¬ (p.val : ℤ) ∣ z := fun hd =>
    hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p.val).mpr hd)
  have hcop : IsCoprime ((p.val : ℤ) ^ k) z :=
    (((Nat.prime_iff_prime_int.mp p.property).coprime_iff_not_dvd).mpr hndvd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  refine isUnit_iff_exists_inv.mpr ⟨(v : A ⧸ Ideal.span {(p.val : A) ^ k}), ?_⟩
  have hmap := congrArg (Int.castRingHom (A ⧸ Ideal.span {(p.val : A) ^ k})) huv
  simp only [map_add, map_mul, map_pow, map_natCast, map_one] at hmap
  have hp0 : ((p.val : A ⧸ Ideal.span {(p.val : A) ^ k}) ^ k) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p.val : A) ^ k})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [hp0, mul_zero, zero_add, mul_comm] at hmap
  change Ideal.Quotient.mk (Ideal.span {(p.val : A) ^ k}) (z : A) *
      (v : A ⧸ Ideal.span {(p.val : A) ^ k}) = 1
  rw [map_intCast]
  exact hmap

private def quotientPowLocalizationEquiv {A : Type*} [CommRing A] (p : Nat.Primes) (k : ℕ) :
    (A ⧸ Ideal.span {(p.val : A) ^ k}) ≃+*
      (Localization (primeDenoms p A) ⧸ Ideal.span {(p.val : Localization (primeDenoms p A)) ^ k}) := by
  let I : Ideal A := Ideal.span {(p.val : A) ^ k}
  let J : Ideal (Localization (primeDenoms p A)) :=
    Ideal.span {(p.val : Localization (primeDenoms p A)) ^ k}
  let toL : A →+* Localization (primeDenoms p A) := algebraMap A (Localization (primeDenoms p A))
  let fwd : A ⧸ I →+* Localization (primeDenoms p A) ⧸ J :=
    Ideal.quotientMap J toL (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast]
      exact Ideal.mem_span_singleton_self _)
  have hu : ∀ y : primeDenoms p A, IsUnit (Ideal.Quotient.mk I y) :=
    fun y => isUnit_of_mem_primeDenoms_mod_pow p k y.property
  let liftL : Localization (primeDenoms p A) →+* A ⧸ I := IsLocalization.lift hu
  have hker : J ≤ RingHom.ker liftL := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
    have h1 : liftL (p.val : Localization (primeDenoms p A)) = Ideal.Quotient.mk I (p.val : A) := by
      rw [← map_natCast toL]
      exact IsLocalization.lift_eq hu (p.val : A)
    rw [h1, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let bwd : Localization (primeDenoms p A) ⧸ J →+* A ⧸ I := Ideal.Quotient.lift J liftL hker
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (primeDenoms p A)
    apply RingHom.ext
    intro a
    change fwd (bwd (Ideal.Quotient.mk J (toL a))) = Ideal.Quotient.mk J (toL a)
    change fwd (liftL (toL a)) = _
    rw [IsLocalization.lift_eq hu a]
    exact Ideal.quotientMap_mk
  · apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    change bwd (fwd (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk I a
    change bwd (Ideal.Quotient.mk J (toL a)) = _
    change liftL (toL a) = _
    exact IsLocalization.lift_eq hu a

private theorem other_prime_mod_pow_bijective (V : Setup P R) (p l : Nat.Primes)
    (hne : l ≠ p) (a k : ℕ+) :
    let I' := level (parameter (CommAlgCat.of P (V.E l))) a.val ⊔ level (p.val : V.E l) k.val
    Function.Bijective (Ideal.quotientMap I'
      (Algebra.ofId P (CommAlgCat.of P (V.E l))).toRingHom
      (prime_pow_comap_le (A := CommAlgCat.of P P) (A' := CommAlgCat.of P (V.E l))
        p (Algebra.ofId P (CommAlgCat.of P (V.E l))) a.val k.val)) := by
  intro I'
  let I := level (parameter (CommAlgCat.of P P)) a.val ⊔ level (p.val : P) k.val
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero a.ne_zero
  let P' := CommAlgCat.of P P
  let E' := CommAlgCat.of P (V.E l)
  let c : P' →ₐ[P] E' := Algebra.ofId P E'
  have hbij_loc : Function.Bijective (atPrimeMap p (truncMap c a.val).toRingHom) := by
    rw [hm]
    exact other_prime_trunc V p l hne m
  let e_loc : Localization (primeDenoms p (P ⧸ level (parameter P') a.val)) ≃+*
      Localization (primeDenoms p (V.E l ⧸ level (parameter E') a.val)) :=
    RingEquiv.ofBijective _ hbij_loc
  let JP : Ideal (P ⧸ level (parameter P') a.val) := Ideal.span {(p.val : P ⧸ level (parameter P') a.val) ^ k.val}
  let JE : Ideal (V.E l ⧸ level (parameter E') a.val) := Ideal.span {(p.val : V.E l ⧸ level (parameter E') a.val) ^ k.val}
  let JLP : Ideal (Localization (primeDenoms p (P ⧸ level (parameter P') a.val))) :=
    Ideal.span {(p.val : Localization (primeDenoms p (P ⧸ level (parameter P') a.val))) ^ k.val}
  let JLE : Ideal (Localization (primeDenoms p (V.E l ⧸ level (parameter E') a.val))) :=
    Ideal.span {(p.val : Localization (primeDenoms p (V.E l ⧸ level (parameter E') a.val))) ^ k.val}
  let e_qloc : (Localization (primeDenoms p (P ⧸ level (parameter P') a.val)) ⧸ JLP) ≃+*
      (Localization (primeDenoms p (V.E l ⧸ level (parameter E') a.val)) ⧸ JLE) :=
    Ideal.quotientEquiv JLP JLE e_loc (by
      rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast])
  let e_trunc : ((P ⧸ level (parameter P') a.val) ⧸ JP) ≃+*
      ((V.E l ⧸ level (parameter E') a.val) ⧸ JE) :=
    (quotientPowLocalizationEquiv p k.val).trans
      (e_qloc.trans (quotientPowLocalizationEquiv p k.val).symm)
  have hmapP : (level (p.val : P) k.val).map (Ideal.Quotient.mk (level (parameter P') a.val)) = JP := by
    have hlv : level (p.val : P) k.val = Ideal.span {(p.val : P) ^ k.val} := Ideal.span_singleton_pow _ _
    rw [hlv, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hmapE : (level (p.val : V.E l) k.val).map (Ideal.Quotient.mk (level (parameter E') a.val)) = JE := by
    have hlv : level (p.val : V.E l) k.val = Ideal.span {(p.val : V.E l) ^ k.val} := Ideal.span_singleton_pow _ _
    rw [hlv, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  let qP : P ⧸ I ≃+* (P ⧸ level (parameter P') a.val) ⧸ JP :=
    (DoubleQuot.quotQuotEquivQuotSup (level (parameter P') a.val) (level (p.val : P) k.val)).symm.trans
      (Ideal.quotEquivOfEq hmapP)
  let qE : V.E l ⧸ I' ≃+* (V.E l ⧸ level (parameter E') a.val) ⧸ JE :=
    (DoubleQuot.quotQuotEquivQuotSup (level (parameter E') a.val) (level (p.val : V.E l) k.val)).symm.trans
      (Ideal.quotEquivOfEq hmapE)
  let e_full : (P ⧸ I) ≃+* (V.E l ⧸ I') := qP.trans (e_trunc.trans qE.symm)
  suffices h : (Ideal.quotientMap I' c.toRingHom
      (prime_pow_comap_le (A := P') (A' := E') p c a.val k.val)) = e_full.toRingHom by
    rw [h]
    exact e_full.bijective
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  apply qE.injective
  apply (quotientPowLocalizationEquiv p k.val).injective
  have h1 : (quotientPowLocalizationEquiv p k.val) (qE (Ideal.Quotient.mk I' (c x))) =
      Ideal.Quotient.mk JLE (algebraMap (V.E l ⧸ level (parameter E') a.val) _
        (Ideal.Quotient.mk (level (parameter E') a.val) (c x))) := rfl
  have h2 : (quotientPowLocalizationEquiv p k.val) (qE (e_full (Ideal.Quotient.mk I x))) =
      e_qloc (Ideal.Quotient.mk JLP (algebraMap (P ⧸ level (parameter P') a.val) _
        (Ideal.Quotient.mk (level (parameter P') a.val) x))) := by
    change (quotientPowLocalizationEquiv p k.val) (qE (qE.symm (e_trunc (qP (Ideal.Quotient.mk I x))))) = _
    rw [RingEquiv.apply_symm_apply]
    change (quotientPowLocalizationEquiv p k.val) ((quotientPowLocalizationEquiv p k.val).symm
      (e_qloc ((quotientPowLocalizationEquiv p k.val) (qP (Ideal.Quotient.mk I x))))) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  change (quotientPowLocalizationEquiv p k.val) (qE (Ideal.Quotient.mk I' (c x))) =
    (quotientPowLocalizationEquiv p k.val) (qE (e_full (Ideal.Quotient.mk I x)))
  rw [h1, h2, Ideal.quotientEquiv_mk]
  congr 1
  have hcomp_loc : (atPrimeMap p (truncMap c a.val).toRingHom).comp
      (algebraMap (trunc P' a.val) (Localization (primeDenoms p (trunc P' a.val)))) =
      (algebraMap (trunc E' a.val) (Localization (primeDenoms p (trunc E' a.val)))).comp
        (truncMap c a.val).toRingHom :=
    IsLocalization.map_comp _
  exact (RingHom.congr_fun hcomp_loc (reduction P' a.val x)).symm

end PrimeCompletionHelpers

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. Completing the inclusion Eₚ → B gives an isomorphism,
including for a countably infinite list. -/
theorem Setup.primeFactor_bijective (V : Setup P R) (p : Nat.Primes) :
    Function.Bijective (primeCompletionMap p (A := CommAlgCat.of P (V.E p)) (A' := V.B)
      (V.factorToB p)) := by
  classical
  refine adicCompletion_map_bijective_of_prime_pow
    (A := CommAlgCat.of P (V.E p)) (A' := V.B) p (V.factorToB p) fun n => ?_
  let IE (l : Nat.Primes) : Ideal (V.E l) :=
    level (parameter (CommAlgCat.of P (V.E l))) n.val ⊔ level (p.val : V.E l) n.val
  let IB : Ideal V.B := level (parameter V.B) n.val ⊔ level (p.val : V.B) n.val
  let IP : Ideal P := level (parameter (CommAlgCat.of P P)) n.val ⊔ level (p.val : P) n.val
  let Q : CommAlgCat.{u} P := CommAlgCat.of P (V.E p ⧸ IE p)
  let c (l : Nat.Primes) : CommAlgCat.of P P →ₐ[P] CommAlgCat.of P (V.E l) :=
    Algebra.ofId P (CommAlgCat.of P (V.E l))
  let fbar : (V.E p ⧸ IE p) →ₐ[P] (V.B ⧸ IB) :=
    Ideal.quotientMapₐ IB (V.factorToB p)
      (prime_pow_comap_le (A := CommAlgCat.of P (V.E p)) (A' := V.B) p (V.factorToB p) n.val n.val)
  have hcomp : ∀ l : Nat.Primes, l ≠ p →
      ∃ r : (V.E l) →ₐ[P] Q, (∀ z ∈ IE l, r z = 0) ∧
        ∀ y : V.E l, ∃ x : P, y - algebraMap P (V.E l) x ∈ IE l := by
    intro l hne
    have hbij := other_prime_mod_pow_bijective V p l hne n n
    let e := RingEquiv.ofBijective _ hbij
    let q_p : P ⧸ IP →+* Q :=
      Ideal.quotientMap (IE p) (c p).toRingHom
        (prime_pow_comap_le (A := CommAlgCat.of P P) (A' := CommAlgCat.of P (V.E p)) p (c p) n.val n.val)
    let r_hom : V.E l →+* Q := (q_p.comp e.symm.toRingHom).comp (Ideal.Quotient.mk (IE l))
    have hcomm : ∀ x : P, r_hom (algebraMap P (V.E l) x) = algebraMap P Q x := by
      intro x
      change q_p (e.symm (Ideal.Quotient.mk (IE l) (c l x))) = Ideal.Quotient.mk (IE p) (c p x)
      have he : e (Ideal.Quotient.mk IP x) = Ideal.Quotient.mk (IE l) (c l x) := rfl
      rw [← he, RingEquiv.symm_apply_apply]
      exact Ideal.quotientMap_mk
    let r : V.E l →ₐ[P] Q := { r_hom with commutes' := hcomm }
    refine ⟨r, fun z hz => ?_, fun y => ?_⟩
    · change q_p (e.symm (Ideal.Quotient.mk (IE l) z)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, map_zero]
    · obtain ⟨z, hz⟩ := hbij.2 (Ideal.Quotient.mk (IE l) y)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.quotientMap_mk] at hz
      exact ⟨x, Ideal.Quotient.eq.mp hz.symm⟩
  let gl (l : Nat.Primes) : CommAlgCat.of P (V.E l) ⟶ Q :=
    if h : l = p then
      CommAlgCat.ofHom (h ▸ Ideal.Quotient.mkₐ P (IE p))
    else
      CommAlgCat.ofHom (hcomp l h).choose
  let g : V.B →ₐ[P] Q := (Sigma.desc (f := fun l : Nat.Primes => CommAlgCat.of P (V.E l)) gl).hom
  have hg_fac (l : Nat.Primes) (y : V.E l) : g (V.factorToB l y) = (gl l).hom y := by
    have h := Sigma.ι_comp_desc (f := fun l : Nat.Primes => CommAlgCat.of P (V.E l)) gl l
    exact congrArg (fun k : CommAlgCat.of P (V.E l) ⟶ Q => k.hom y) h
  have hg_ker : IB ≤ RingHom.ker g.toRingHom := by
    refine sup_le ?_ ?_
    · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, parameter, g.commutes]
      change Ideal.Quotient.mk (IE p) (parameter (CommAlgCat.of P (V.E p)) ^ n.val) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
    · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, map_natCast]
      change Ideal.Quotient.mk (IE p) ((p.val : V.E p) ^ n.val) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  let gbar : (V.B ⧸ IB) →ₐ[P] Q := Ideal.Quotient.liftₐ IB g (fun a ha => hg_ker ha)
  have hleft : Function.LeftInverse gbar fbar := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g (V.factorToB p x) = Ideal.Quotient.mk (IE p) x
    rw [hg_fac p x]
    simp only [gl, dite_eq_left]
    rfl
  have hright : Function.RightInverse gbar fbar := by
    have hhom : fbar.comp gbar = AlgHom.id P (V.B ⧸ IB) := by
      have hring : (fbar.comp gbar).toRingHom = (AlgHom.id P (V.B ⧸ IB)).toRingHom := by
        apply Ideal.Quotient.ringHom_ext
        have hcat : (CommAlgCat.ofHom ((fbar.comp gbar).comp (Ideal.Quotient.mkₐ P IB)) :
            V.B ⟶ CommAlgCat.of P (V.B ⧸ IB)) =
            CommAlgCat.ofHom (Ideal.Quotient.mkₐ P IB) := by
          apply Sigma.hom_ext
          intro l
          apply CommAlgCat.hom_ext
          apply AlgHom.ext
          intro y
          change fbar (g (V.factorToB l y)) = Ideal.Quotient.mk IB (V.factorToB l y)
          by_cases hl : l = p
          · subst hl
            rw [hg_fac l y]
            simp only [gl, dite_eq_left]
            rfl
          · obtain ⟨x, hx⟩ := (hcomp l hl).choose_spec.2 y
            have hr0 : (hcomp l hl).choose (y - algebraMap P (V.E l) x) = 0 :=
              (hcomp l hl).choose_spec.1 _ hx
            have hry : (hcomp l hl).choose y = algebraMap P Q x := by
              rw [map_sub, (hcomp l hl).choose.commutes] at hr0
              exact sub_eq_zero.mp hr0
            have h1 : fbar (g (V.factorToB l y)) = algebraMap P (V.B ⧸ IB) x := by
              rw [hg_fac l y]
              simp only [gl, dite_eq_right hl]
              change fbar ((hcomp l hl).choose y) = _
              rw [hry, fbar.commutes]
            have h2 : Ideal.Quotient.mk IB (V.factorToB l y) = algebraMap P (V.B ⧸ IB) x := by
              have hmem : V.factorToB l (y - algebraMap P (V.E l) x) ∈ IB :=
                prime_pow_comap_le (A := CommAlgCat.of P (V.E l)) (A' := V.B) p
                  (V.factorToB l) n.val n.val hx
              rw [map_sub, (V.factorToB l).commutes] at hmem
              exact Ideal.Quotient.eq.mpr hmem
            exact h1.trans h2.symm
        exact congrArg (fun k : V.B ⟶ CommAlgCat.of P (V.B ⧸ IB) => k.hom.toRingHom) hcat
      exact AlgHom.toRingHom_injective hring
    intro z
    exact AlgHom.congr_fun hhom z
  exact ⟨hleft.injective, hright.surjective⟩

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The canonical algebra equivalence from
the completed p-factor to the completed ordinary tensor product. -/
@[expose] def Setup.primeFactorEquiv (V : Setup P R) (p : Nat.Primes) :=
  AlgEquiv.ofBijective _ (V.primeFactor_bijective p)

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The integral augmentation extends uniquely
from B to its (p,h)-adic completion, with target the p-adic completion of R₀. -/
theorem Setup.exists_primeAugmentation (V : Setup P R) (p : Nat.Primes) :
    let R₀ := R ⧸ level (algebraMap S R h) 1
    let T := AdicCompletion (Ideal.span {(p.val : R₀)}) R₀
    ∃! a : primeCompletion p V.B →+* T,
      ∀ b : V.B, a (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) b) =
        algebraMap R₀ T (V.augmentation (toCompletion V.B b)) := by
  intro R₀ T
  let φ : V.B →+* R₀ := V.augmentation.comp (toCompletion V.B).toRingHom
  have hφ_h : φ (parameter V.B) = 0 := by
    have hpar : toCompletion V.B (parameter V.B) = parameter V.D :=
      (toCompletion V.B).commutes (algebraMap S P h)
    have hrho : V.rho (parameter V.D) = 0 := by
      obtain ⟨e, he⟩ := V.rho_factors
      rw [he, RingHom.comp_apply]
      have hz : reduction V.D 1 (parameter V.D) = 0 := by
        change Ideal.Quotient.mk (level (parameter V.D) 1) (parameter V.D) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
        exact Ideal.mem_span_singleton_self _
      rw [hz, map_zero]
    change V.toPresentation.specialAug (V.rho (toCompletion V.B (parameter V.B))) = 0
    rw [hpar, hrho, map_zero]
  have hφ : primeIdeal p V.B ≤ (Ideal.span {(p.val : R₀)}).comap φ.toIntAlgHom := by
    rw [primeIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · change φ (p.val : V.B) ∈ Ideal.span {(p.val : R₀)}
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _
    · change φ (parameter V.B) ∈ Ideal.span {(p.val : R₀)}
      rw [hφ_h]
      exact Ideal.zero_mem _
  let a : primeCompletion p V.B →+* T := (AdicCompletion.mapₐ φ.toIntAlgHom hφ).toRingHom
  have ha : ∀ b : V.B, a (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) b) =
      algebraMap R₀ T (V.augmentation (toCompletion V.B b)) := fun b =>
    AdicCompletion.mapₐ_of φ.toIntAlgHom hφ b
  refine ⟨a, ha, fun a' ha' => ?_⟩
  have hcomp : a'.comp (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B)) =
      a.comp (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B)) := by
    apply RingHom.ext
    intro b
    exact (ha' b).trans (ha b).symm
  have hfg : (primeIdeal p V.B).FG := Submodule.fg_span (Set.toFinite _)
  let J : Ideal T := (Ideal.span {(p.val : R₀)}).map (algebraMap R₀ T)
  refine adicCompletion_hom_ext (primeIdeal p V.B) hfg J
    (adicCompletion_separated (Ideal.span {(p.val : R₀)}) (Submodule.fg_span_singleton _))
    hcomp ?_
  refine Ideal.map_le_iff_le_comap.mpr ?_
  dsimp only [primeIdeal]
  rw [Ideal.span_le]
  rintro x (rfl | rfl)
  · change a' (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (p.val : V.B)) ∈ J
    rw [ha']
    change algebraMap R₀ T (φ (p.val : V.B)) ∈ J
    rw [map_natCast]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  · change a' (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (parameter V.B)) ∈ J
    rw [ha']
    change algebraMap R₀ T (φ (parameter V.B)) ∈ J
    rw [hφ_h, map_zero]
    exact Ideal.zero_mem _

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The completed integral augmentation. -/
@[expose] def Setup.primeAugmentation (V : Setup P R) (p : Nat.Primes) :=
  (V.exists_primeAugmentation p).exists.choose

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The augmentation on the single-prime
envelope is induced by the same map B → R₀ for every prime. -/
@[expose] def Setup.primeFactorAug (V : Setup P R) (p : Nat.Primes) :=
  (V.primeAugmentation p).comp (primeCompletionMap p (A := CommAlgCat.of P (V.E p)) (A' := V.B)
    (V.factorToB p)).toRingHom

section SetupRhoKerHelper

private theorem setup_rho_ker (V : Setup P R) :
    RingHom.ker V.rho = Ideal.span {parameter V.D} := by
  obtain ⟨e, he⟩ := V.rho_factors
  ext x
  rw [RingHom.mem_ker, he, RingHom.comp_apply,
    map_eq_zero_iff e.toRingHom e.injective]
  change Ideal.Quotient.mk (level (parameter V.D) 1) x = 0 ↔ x ∈ Ideal.span {parameter V.D}
  rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]

private theorem setup_prime_regular_C (V : Setup P R) (p : Nat.Primes) :
    Function.Injective ((p.val : V.toPresentation.C) * ·) := by
  obtain ⟨f, hf, _⟩ := integral_fiber_embedding V
  have hu : IsUnit (p.val : TensorProduct ℤ ℚ (trunc (CommAlgCat.of P P) 1)) := by
    rw [← map_natCast (algebraMap ℚ (TensorProduct ℤ ℚ (trunc (CommAlgCat.of P P) 1)))]
    exact (Ne.isUnit (Nat.cast_ne_zero.mpr p.property.ne_zero)).map _
  intro x y hxy
  apply hf
  exact hu.mul_left_cancel (by simpa only [map_mul, map_natCast] using congrArg f hxy)

end SetupRhoKerHelper

section ToricZeroWitness

private theorem toric_zero_setup :
    ∃ (V : Setup (Polynomial S) S) (s : V.indices),
      V.indices = {0} ∧ V.x s = Polynomial.X ∧
      V.toPresentation.J = Ideal.span {Polynomial.X} ∧
      (∀ n : ℕ, n ≠ 0 → V.lambda.adams n Polynomial.X = Polynomial.X ^ n) := by
  obtain ⟨U, hU_idx, _, hU_x, hU_adams⟩ := toric_minus_setup
  let σ₁ : Polynomial S →ₐ[S] Polynomial S := Polynomial.aeval (Polynomial.X + 1 : Polynomial S)
  let σ₂ : Polynomial S →ₐ[S] Polynomial S := Polynomial.aeval (Polynomial.X - 1 : Polynomial S)
  let eσ : Polynomial S ≃ₐ[S] Polynomial S :=
    AlgEquiv.ofAlgHom σ₁ σ₂
      (Polynomial.algHom_ext (by simp [σ₁, σ₂]))
      (Polynomial.algHom_ext (by simp [σ₁, σ₂]))
  have heσX : eσ Polynomial.X = Polynomial.X + 1 := Polynomial.aeval_X _
  have hUreg : RelativelyRegular (Polynomial S) [Polynomial.X + 1] := by
    have hr := U.regular 1 (fun i => by rw [hU_idx]; exact i.isLt)
    have hlist : List.ofFn (fun i : Fin 1 => U.x ⟨i.val, by rw [hU_idx]; exact i.isLt⟩) =
        [Polynomial.X + 1] := by
      simp only [List.ofFn_succ, List.ofFn_zero, hU_x]
    rwa [hlist] at hr
  have hXreg : RelativelyRegular (Polynomial S) [Polynomial.X] := by
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr ?_, fun t => ?_⟩
    · intro x y hxy
      apply eσ.injective
      have hreg := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mp hUreg.1
      apply hreg
      have h1 : eσ (Polynomial.X * x) = eσ (Polynomial.X * y) := congrArg eσ hxy
      simpa only [smul_eq_mul, map_mul, heσX] using h1
    · rw [List.map_cons, List.map_nil, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      let A := t.asIdeal.ResidueField
      let eF : t.asIdeal.Fiber (Polynomial S) ≃ₐ[S] t.asIdeal.Fiber (Polynomial S) :=
        Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[S] A) eσ
      have heFX : eF (Algebra.TensorProduct.includeRight Polynomial.X) =
          Algebra.TensorProduct.includeRight (Polynomial.X + 1) := by
        change (1 : A) ⊗ₜ[S] eσ Polynomial.X = (1 : A) ⊗ₜ[S] (Polynomial.X + 1)
        rw [heσX]
      intro x y hxy
      apply eF.injective
      have hreg := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mp
        (by simpa only [List.map_cons, List.map_nil] using hUreg.2 t)
      apply hreg
      have h1 : eF (Algebra.TensorProduct.includeRight Polynomial.X * x) =
          eF (Algebra.TensorProduct.includeRight Polynomial.X * y) := congrArg eF hxy
      simpa only [smul_eq_mul, map_mul, heFX] using h1
  let ε : Polynomial S →ₐ[S] S := Polynomial.aeval (0 : S)
  have hker : RingHom.ker ε.toRingHom = Ideal.span {(Polynomial.X : Polynomial S)} := by
    rw [show ε.toRingHom = Polynomial.evalRingHom (0 : S) from
      Polynomial.coe_aeval_eq_evalRingHom _, Polynomial.ker_evalRingHom, map_zero, sub_zero]
  let V : Setup (Polynomial S) S :=
    { lambda := U.lambda
      special := U.special
      adams_q := U.adams_q
      flat := U.flat
      indSmooth := U.indSmooth
      smooth := U.smooth
      ε := ε
      onto := fun a => ⟨Polynomial.C a, Polynomial.aeval_C _ _⟩
      indices := {0}
      lower := by
        intro a b hab ha
        have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
        subst ha0
        exact Set.mem_singleton_iff.mpr (Nat.le_zero.mp hab)
      x := fun _ => Polynomial.X
      generates := by
        have hspan : Set.range (fun _ : ({0} : Set ℕ) => (Polynomial.X : Polynomial S)) =
            {Polynomial.X} := by
          ext f
          exact ⟨fun ⟨_, hf⟩ => hf.symm, fun hf => ⟨⟨0, rfl⟩, hf.symm⟩⟩
        exact (congrArg Ideal.span hspan).trans hker.symm
      regular := fun n hn => by
        cases n with
        | zero =>
          refine ⟨by rw [List.ofFn_zero]; exact RingTheory.Sequence.IsWeaklyRegular.nil _ _,
            fun t => by rw [List.ofFn_zero, List.map_nil]; exact RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
        | succ n =>
          cases n with
          | zero => simpa only [List.ofFn_succ, List.ofFn_zero] using hXreg
          | succ n =>
            have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := hn ⟨1, by omega⟩
            exact absurd (Set.mem_singleton_iff.mp h1) (by omega) }
  exact ⟨V, ⟨0, rfl⟩, rfl, rfl, hker, hU_adams⟩

private theorem toric_zero_pdPoly_hom (V : Setup (Polynomial S) S)
    (hJ : V.toPresentation.J = Ideal.span {Polynomial.X}) :
    ∃ ψ : V.toPresentation.C →+* PDPoly ℤ 1,
      ψ (algebraMap (Polynomial S) V.toPresentation.C Polynomial.X) = PDPoly.X ℤ 1 0 := by
  let P₀ := trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1
  let ev₀ : Polynomial S →+* PDPoly ℤ 1 :=
    Polynomial.eval₂RingHom ((Int.castRingHom (PDPoly ℤ 1)).comp (Polynomial.evalRingHom 1))
      (PDPoly.X ℤ 1 0)
  have hev₀_h : ev₀ (Polynomial.C h) = 0 := by
    change Polynomial.eval₂ _ _ (Polynomial.C h) = 0
    rw [Polynomial.eval₂_C]
    simp only [RingHom.comp_apply, h, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_one, sub_self]
  have hker : level (algebraMap (Polynomial S) (CommAlgCat.of (Polynomial S) (Polynomial S))
      (algebraMap S (Polynomial S) h)) 1 ≤ RingHom.ker ev₀ := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hev₀_h
  let evP₀ : P₀ →+* PDPoly ℤ 1 := Ideal.Quotient.lift _ ev₀ hker
  have hevP₀_comp : evP₀.comp (algebraMap (Polynomial S) P₀) = ev₀ :=
    Ideal.Quotient.lift_comp_mk _ ev₀ hker
  have hcarries : (V.toPresentation.J.map (algebraMap (Polynomial S) P₀)).map evP₀ ≤
      PDPoly.augIdeal ℤ 1 := by
    rw [Ideal.map_map, hevP₀_comp, hJ, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    change Polynomial.eval₂ _ _ Polynomial.X ∈ PDPoly.augIdeal ℤ 1
    rw [Polynomial.eval₂_X]
    exact PDPoly.X_mem_augIdeal ℤ 1 0
  let C_target : DividedPowerRing.{0} :=
    DividedPowerRing.of (PDPoly ℤ 1) (PDPoly.augIdeal ℤ 1) (PDPoly.gamma ℤ 1)
  have hbase : (Crystalline.botDPRing P₀).dividedPowers.IsDPMorphism C_target.dividedPowers
      (evP₀.comp (RingHom.id P₀)) := by
    refine DividedPowers.IsDPMorphism.on_span _ _ (Ideal.span_empty.symm) ?_ ?_
    · intro x hx; exact (Set.notMem_empty x hx).elim
    · intro n x hx; exact (Set.notMem_empty x hx).elim
  let a := DividedPowers.DPMorphism.mk' hbase
  let t : Crystalline.IdealPair.HomOver
      (Crystalline.IdealPair.Hom.ofRingHom (RingHom.id P₀)
        ((Ideal.map_bot (f := RingHom.id P₀)).le.trans bot_le))
      (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom evP₀ hcarries,
      Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (V.toPresentation.specialEnvelope.homEquiv C_target a).symm t
  refine ⟨q.val.toRingHom, ?_⟩
  have hq : q.val.toRingHom.comp V.toPresentation.specialEnvelope.algebraMap.toRingHom = evP₀ := by
    have h := congrArg Subtype.val
      ((V.toPresentation.specialEnvelope.homEquiv C_target a).apply_symm_apply t)
    rw [V.toPresentation.specialEnvelope.homEquiv_apply] at h
    exact congrArg Crystalline.IdealPair.Hom.toRingHom h
  change (q.val.toRingHom.comp V.toPresentation.specialEnvelope.algebraMap.toRingHom)
    (algebraMap (Polynomial S) P₀ Polynomial.X) = PDPoly.X ℤ 1 0
  rw [hq]
  change (evP₀.comp (algebraMap (Polynomial S) P₀)) Polynomial.X = PDPoly.X ℤ 1 0
  rw [hevP₀_comp]
  exact Polynomial.eval₂_X _ _

private theorem pdPoly_X_cube_repr :
    (PDPoly.lineBasis ℤ).repr ((PDPoly.X ℤ 1 0) ^ 3) 3 = 6 := by
  have hpow : (PDPoly.X ℤ 1 0) ^ 3 = (6 : ℤ) • PDPoly.lineBasis ℤ 3 := by
    have h1 := (PDPoly.gamma ℤ 1).factorial_mul_dpow_eq_pow (n := 3) (PDPoly.X_mem_augIdeal ℤ 1 0)
    rw [← PDPoly.lineBasis_apply ℤ 3] at h1
    rw [← h1]
    change ((Nat.factorial 3 : ℕ) : PDPoly ℤ 1) * PDPoly.lineBasis ℤ 3 = (6 : ℤ) • PDPoly.lineBasis ℤ 3
    rw [show Nat.factorial 3 = 6 by decide, zsmul_eq_mul, Int.cast_ofNat, Nat.cast_ofNat]
  rw [hpow, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

private theorem toric_zero_X_cube_ne_zero_primeCompletion (V : Setup (Polynomial S) S)
    (hJ : V.toPresentation.J = Ideal.span {Polynomial.X}) :
    (algebraMap (Polynomial S) (primeCompletion ⟨2, Nat.prime_two⟩ V.B) Polynomial.X) ^ 3 ≠ 0 := by
  obtain ⟨ψ, hψX⟩ := toric_zero_pdPoly_hom V hJ
  have hrhoX : V.rho (algebraMap (Polynomial S) V.D Polynomial.X) =
      algebraMap (Polynomial S) V.toPresentation.C Polynomial.X := by
    obtain ⟨e, he⟩ := V.rho_factors
    rw [he, RingHom.comp_apply]
    exact e.commutes Polynomial.X
  intro h0
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hmem : (algebraMap (Polynomial S) V.B Polynomial.X) ^ 3 ∈ primeIdeal p2 V.B ^ 4 := by
    let xC : AdicCompletion (primeIdeal p2 V.B) V.B :=
      algebraMap V.B (AdicCompletion (primeIdeal p2 V.B) V.B)
        (algebraMap (Polynomial S) V.B Polynomial.X)
    have hx0 : xC ^ 3 = 0 := h0
    have he := congrArg (AdicCompletion.evalₐ (primeIdeal p2 V.B) 4) hx0
    rw [map_pow, map_zero, (AdicCompletion.evalₐ (primeIdeal p2 V.B) 4).commutes] at he
    change Ideal.Quotient.mk (primeIdeal p2 V.B ^ 4)
        (algebraMap (Polynomial S) V.B Polynomial.X) ^ 3 = 0 at he
    rw [← map_pow] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  have hsup : (algebraMap (Polynomial S) V.B Polynomial.X) ^ 3 ∈
      level (parameter V.B) 2 ⊔ level (2 : V.B) 2 :=
    primeIdeal_pow_two_mul_le p2 V.B 2 hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsup
  rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  let f : V.B →+* PDPoly ℤ 1 := ψ.comp (V.rho.comp (toCompletion V.B).toRingHom)
  have hmap := congrArg f hab
  have hf_par : f (parameter V.B) = 0 := by
    change ψ (V.rho (toCompletion V.B (parameter V.B))) = 0
    have hpar : toCompletion V.B (parameter V.B) = parameter V.D :=
      (toCompletion V.B).commutes (algebraMap S (Polynomial S) h)
    have hrho0 : V.rho (parameter V.D) = 0 := by
      rw [← RingHom.mem_ker, setup_rho_ker]
      exact Ideal.mem_span_singleton_self _
    rw [hpar, hrho0, map_zero]
  have hf_X : f (algebraMap (Polynomial S) V.B Polynomial.X) = PDPoly.X ℤ 1 0 := by
    change ψ (V.rho (toCompletion V.B (algebraMap (Polynomial S) V.B Polynomial.X))) = _
    have hBX : toCompletion V.B (algebraMap (Polynomial S) V.B Polynomial.X) =
        algebraMap (Polynomial S) V.D Polynomial.X := (toCompletion V.B).commutes Polynomial.X
    rw [hBX, hrhoX, hψX]
  simp only [map_add, map_mul, map_pow, hf_par, zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_add, map_ofNat, hf_X] at hmap
  have h4 : ((2 : PDPoly ℤ 1) ^ 2) * f v = (4 : ℤ) • f v := by
    rw [zsmul_eq_mul, Int.cast_ofNat]; norm_num
  rw [h4] at hmap
  have hrep := congrArg (fun g : PDPoly ℤ 1 => (PDPoly.lineBasis ℤ).repr g 3) hmap
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, pdPoly_X_cube_repr] at hrep
  omega

end ToricZeroWitness

section Envelope
local instance instFactPrimeSec4 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section PrimeBaseHelpers

private theorem mem_powerSeries_pow_sup_iff (p : Nat.Primes) [Fact p.val.Prime] (n : ℕ)
    (f : PowerSeries ℤ_[p.val]) :
    f ∈ Ideal.span {(p.val : PowerSeries ℤ_[p.val]) ^ n} ⊔
        Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p.val]) ^ n} ↔
      ∀ k < n, (p.val : ℤ_[p.val]) ^ n ∣ PowerSeries.coeff k f := by
  constructor
  · intro hf k hk
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [map_add]
    have h1 : PowerSeries.coeff k ((p.val : PowerSeries ℤ_[p.val]) ^ n * g) =
        (p.val : ℤ_[p.val]) ^ n * PowerSeries.coeff k g := by
      rw [show (p.val : PowerSeries ℤ_[p.val]) ^ n = PowerSeries.C ((p.val : ℤ_[p.val]) ^ n) by
        rw [map_pow, map_natCast], PowerSeries.coeff_C_mul]
    have h2 : PowerSeries.coeff k (PowerSeries.X ^ n * q) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) k hk
    rw [h1, h2, add_zero]
    exact dvd_mul_right _ _
  · intro hf
    choose c hc using fun k : Fin n => hf k.val k.isLt
    let g : PowerSeries ℤ_[p.val] :=
      ∑ k : Fin n, PowerSeries.C (c k) * PowerSeries.X ^ k.val
    have hdiv : (PowerSeries.X : PowerSeries ℤ_[p.val]) ^ n ∣
        (f - (p.val : PowerSeries ℤ_[p.val]) ^ n * g) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro k hk
      rw [map_sub]
      have hmul : PowerSeries.coeff k ((p.val : PowerSeries ℤ_[p.val]) ^ n * g) =
          (p.val : ℤ_[p.val]) ^ n * PowerSeries.coeff k g := by
        rw [show (p.val : PowerSeries ℤ_[p.val]) ^ n = PowerSeries.C ((p.val : ℤ_[p.val]) ^ n) by
          rw [map_pow, map_natCast], PowerSeries.coeff_C_mul]
      have hcg : PowerSeries.coeff k g = c ⟨k, hk⟩ := by
        dsimp only [g]
        rw [map_sum]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro j _ hne
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul, hcg, ← hc ⟨k, hk⟩, sub_self]
    obtain ⟨q, hq⟩ := hdiv
    have hfeq : f = (p.val : PowerSeries ℤ_[p.val]) ^ n * g + PowerSeries.X ^ n * q := by
      rw [← hq]; ring
    rw [hfeq]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩))

private theorem mem_poly_pow_sup_iff (p : Nat.Primes) (n : ℕ) (f : S) :
    f ∈ Ideal.span {(p.val : S) ^ n} ⊔ Ideal.span {(Polynomial.X : S) ^ n} ↔
      ∀ k < n, (p.val : ℤ) ^ n ∣ f.coeff k := by
  constructor
  · intro hf k hk
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [Polynomial.coeff_add]
    have h1 : ((p.val : S) ^ n * g).coeff k = (p.val : ℤ) ^ n * g.coeff k := by
      rw [show (p.val : S) ^ n = Polynomial.C ((p.val : ℤ) ^ n) by rw [map_pow, map_natCast],
        Polynomial.coeff_C_mul]
    have h2 : (Polynomial.X ^ n * q).coeff k = 0 := by
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr hk)]
    rw [h1, h2, add_zero]
    exact dvd_mul_right _ _
  · intro hf
    choose c hc using fun k : Fin n => hf k.val k.isLt
    let g : S := ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ k.val
    have hdiv : (Polynomial.X : S) ^ n ∣ (f - (p.val : S) ^ n * g) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [Polynomial.coeff_sub]
      have hmul : ((p.val : S) ^ n * g).coeff k = (p.val : ℤ) ^ n * g.coeff k := by
        rw [show (p.val : S) ^ n = Polynomial.C ((p.val : ℤ) ^ n) by rw [map_pow, map_natCast],
          Polynomial.coeff_C_mul]
      have hcg : g.coeff k = c ⟨k, hk⟩ := by
        have hsum : g.coeff k = ∑ j : Fin n, (Polynomial.C (c j) * Polynomial.X ^ j.val).coeff k :=
          map_sum (Polynomial.lcoeff ℤ k) _ _
        rw [hsum, Finset.sum_eq_single ⟨k, hk⟩]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right (fun h => hne (Fin.ext h.symm)), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul, hcg, ← hc ⟨k, hk⟩, sub_self]
    obtain ⟨q, hq⟩ := hdiv
    have hfeq : f = (p.val : S) ^ n * g + Polynomial.X ^ n * q := by
      rw [← hq]; ring
    rw [hfeq]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩))

private theorem adicCompletion_map_bijective_two_gen {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B]
    (a₁ a₂ : A) (f : A →ₐ[ℤ] B)
    (hbij : ∀ n : ℕ+,
      Function.Bijective (Ideal.quotientMap
        (I := Ideal.span {a₁ ^ n.val} ⊔ Ideal.span {a₂ ^ n.val})
        (Ideal.span {f a₁ ^ n.val} ⊔ Ideal.span {f a₂ ^ n.val}) f.toRingHom (by
          refine sup_le ?_ ?_
          · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
          · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))) :
    let I : Ideal A := Ideal.span {a₁, a₂}
    let J : Ideal B := Ideal.span {f a₁, f a₂}
    have hf : I ≤ J.comap f := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    Function.Bijective (AdicCompletion.mapₐ f hf) := by
  intro I J hf
  have hI_pow : ∀ n : ℕ, I ^ (2 * n) ≤ Ideal.span {a₁ ^ n} ⊔ Ideal.span {a₂ ^ n} := fun n => by
    have hsp : I = Ideal.span {a₁} ⊔ Ideal.span {a₂} := Ideal.span_insert _ _
    rw [hsp]
    refine (ideal_sup_pow_le_iSup _ _ (2 * n)).trans (iSup₂_le fun i hi => ?_)
    have hik : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : n ≤ i
    · rw [← Ideal.span_singleton_pow a₁ n]
      exact (inf_le_left.trans (Ideal.pow_le_pow_right h)).trans le_sup_left
    · have h' : n ≤ 2 * n - i := by omega
      rw [← Ideal.span_singleton_pow a₂ n]
      exact (inf_le_right.trans (Ideal.pow_le_pow_right h')).trans le_sup_right
  have hJ_pow : ∀ n : ℕ, J ^ (2 * n) ≤ Ideal.span {f a₁ ^ n} ⊔ Ideal.span {f a₂ ^ n} := fun n => by
    have hsp : J = Ideal.span {f a₁} ⊔ Ideal.span {f a₂} := Ideal.span_insert _ _
    rw [hsp]
    refine (ideal_sup_pow_le_iSup _ _ (2 * n)).trans (iSup₂_le fun i hi => ?_)
    have hik : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : n ≤ i
    · rw [← Ideal.span_singleton_pow (f a₁) n]
      exact (inf_le_left.trans (Ideal.pow_le_pow_right h)).trans le_sup_left
    · have h' : n ≤ 2 * n - i := by omega
      rw [← Ideal.span_singleton_pow (f a₂) n]
      exact (inf_le_right.trans (Ideal.pow_le_pow_right h')).trans le_sup_right
  have hI_le : ∀ n : ℕ, Ideal.span {a₁ ^ n} ⊔ Ideal.span {a₂ ^ n} ≤ I ^ n := fun n => by
    refine sup_le ?_ ?_
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))) n
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))) n
  have hJ_le : ∀ n : ℕ, Ideal.span {f a₁ ^ n} ⊔ Ideal.span {f a₂ ^ n} ≤ J ^ n := fun n => by
    refine sup_le ?_ ?_
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))) n
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))) n
  have hmem_of_map : ∀ (n : ℕ+) (a : A),
      f a ∈ Ideal.span {f a₁ ^ n.val} ⊔ Ideal.span {f a₂ ^ n.val} →
        a ∈ Ideal.span {a₁ ^ n.val} ⊔ Ideal.span {a₂ ^ n.val} := by
    intro n a ha
    have hle : Ideal.span {a₁ ^ n.val} ⊔ Ideal.span {a₂ ^ n.val} ≤
        (Ideal.span {f a₁ ^ n.val} ⊔ Ideal.span {f a₂ ^ n.val}).comap f.toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
        exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hz : Ideal.quotientMap (I := Ideal.span {a₁ ^ n.val} ⊔ Ideal.span {a₂ ^ n.val})
        (Ideal.span {f a₁ ^ n.val} ⊔ Ideal.span {f a₂ ^ n.val}) f.toRingHom hle
        (Ideal.Quotient.mk _ a) = 0 := by
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((hbij n).1 (hz.trans (map_zero _).symm))
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    have hsub : AdicCompletion.mapₐ f hf (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero]
    cases n with
    | zero =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 0 (x - y))
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ m =>
      let n' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (2 * n'.val) (x - y))
      have hfa : Ideal.Quotient.mk (J ^ (2 * n'.val)) (f a) = 0 := by
        have he := congrArg (AdicCompletion.evalₐ J (2 * n'.val)) hsub
        rw [map_zero, AdicCompletion.evalₐ_mapₐ, ← ha, Ideal.quotientMap_mk] at he
        exact he
      have ha_mem : a ∈ I ^ n'.val :=
        hI_le n'.val (hmem_of_map n' a (hJ_pow n'.val (Ideal.Quotient.eq_zero_iff_mem.mp hfa)))
      have hfac := AdicCompletion.factor_evalₐTC (I := I) (m := n'.val) (n := 2 * n'.val)
        (by omega) (x - y)
      change AdicCompletion.evalₐ I n'.val (x - y) = 0
      rw [← hfac, ← ha]
      change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ a) = 0
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha_mem
  · intro y
    have hlift : ∀ n : ℕ, ∃ a : A, ∃ b : B,
        AdicCompletion.evalₐ J (2 * (n + 1)) y = Ideal.Quotient.mk (J ^ (2 * (n + 1))) b ∧
        f a - b ∈ J ^ (2 * (n + 1)) := by
      intro n
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J (2 * (n + 1)) y)
      let k : ℕ+ := ⟨2 * (n + 1), by omega⟩
      obtain ⟨z, hz⟩ := (hbij k).2 (Ideal.Quotient.mk _ b)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz
      exact ⟨a, b, hb.symm, hJ_le k.val hz⟩
    choose a b hb hab using hlift
    have hcauchy : ∀ n : ℕ, a n ≡ a (n + 1) [SMOD (I ^ n • ⊤ : Submodule A A)] := by
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      let k : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hbb : b n - b (n + 1) ∈ J ^ (2 * (n + 1)) := by
        have hfac := AdicCompletion.factor_evalₐTC (I := J) (m := 2 * (n + 1))
          (n := 2 * (n + 2)) (by omega) y
        rw [hb n, hb (n + 1)] at hfac
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
          (Ideal.Quotient.mk _ (b (n + 1))) = Ideal.Quotient.mk _ (b n) at hfac
        rw [Ideal.Quotient.factor_mk] at hfac
        exact Ideal.Quotient.eq.mp hfac.symm
      have hab' : f (a (n + 1)) - b (n + 1) ∈ J ^ (2 * (n + 1)) :=
        Ideal.pow_le_pow_right (by omega) (hab (n + 1))
      have hdiff : f (a n - a (n + 1)) ∈ J ^ (2 * (n + 1)) := by
        have heq : f (a n - a (n + 1)) =
            (f (a n) - b n) + (b n - b (n + 1)) - (f (a (n + 1)) - b (n + 1)) := by
          rw [map_sub]; ring
        rw [heq]
        exact (J ^ (2 * (n + 1))).sub_mem ((J ^ (2 * (n + 1))).add_mem (hab n) hbb) hab'
      exact Ideal.pow_le_pow_right (Nat.le_succ n)
        (hI_le k.val (hmem_of_map k (a n - a (n + 1)) (hJ_pow k.val hdiff)))
    let cs : AdicCompletion.AdicCauchySequence I A :=
      AdicCompletion.AdicCauchySequence.mk I A a hcauchy
    refine ⟨AdicCompletion.mk I A cs, AdicCompletion.ext_evalₐ fun n => ?_⟩
    rw [AdicCompletion.evalₐ_mapₐ, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    have hfac := AdicCompletion.factor_evalₐTC (I := J) (m := n) (n := 2 * (n + 1)) (by omega) y
    rw [← hfac, hb n]
    change Ideal.Quotient.mk (J ^ n) (f (a n)) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ (b n))
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact Ideal.pow_le_pow_right (by omega) (hab n)

private theorem powerSeries_padicInt_of_bijective (p : Nat.Primes) [Fact p.val.Prime] :
    let R := PowerSeries ℤ_[p.val]
    let J : Ideal R := Ideal.span {(p.val : R), PowerSeries.X}
    Function.Bijective (AdicCompletion.of J R) := by
  intro R J
  have hJ_pow : ∀ n : ℕ, J ^ (2 * n) ≤
      Ideal.span {(p.val : R) ^ n} ⊔ Ideal.span {(PowerSeries.X : R) ^ n} := fun n => by
    have hsp : J = Ideal.span {(p.val : R)} ⊔ Ideal.span {PowerSeries.X} := Ideal.span_insert _ _
    rw [hsp]
    refine (ideal_sup_pow_le_iSup _ _ (2 * n)).trans (iSup₂_le fun i hi => ?_)
    have hik : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : n ≤ i
    · rw [← Ideal.span_singleton_pow (p.val : R) n]
      exact (inf_le_left.trans (Ideal.pow_le_pow_right h)).trans le_sup_left
    · have h' : n ≤ 2 * n - i := by omega
      rw [← Ideal.span_singleton_pow (PowerSeries.X : R) n]
      exact (inf_le_right.trans (Ideal.pow_le_pow_right h')).trans le_sup_right
  have hJ_le : ∀ n : ℕ,
      Ideal.span {(p.val : R) ^ n} ⊔ Ideal.span {(PowerSeries.X : R) ^ n} ≤ J ^ n := fun n => by
    refine sup_le ?_ ?_
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))) n
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))) n
  constructor
  · intro f g hfg
    apply sub_eq_zero.mp
    apply PowerSeries.ext
    intro k
    rw [map_zero]
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_zero]
    let m := max n (k + 1)
    have hmem : f - g ∈ J ^ (2 * m) := by
      have he := congrArg (AdicCompletion.evalₐ J (2 * m)) (show AdicCompletion.of J R (f - g) = 0 by
        rw [map_sub, hfg, sub_self])
      rw [map_zero, AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem] at he
      exact he
    have hdvd : (p.val : ℤ_[p.val]) ^ m ∣ PowerSeries.coeff k (f - g) :=
      (mem_powerSeries_pow_sup_iff p m (f - g)).mp (hJ_pow m hmem) k (by omega)
    have hdvdn : (p.val : ℤ_[p.val]) ^ n ∣ PowerSeries.coeff k (f - g) :=
      (pow_dvd_pow (p.val : ℤ_[p.val]) (le_max_left n (k + 1))).trans hdvd
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact hdvdn
  · intro z
    choose f hf using fun n : ℕ => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J (2 * n) z)
    have hcompat : ∀ (k m n : ℕ), m ≤ n →
        PowerSeries.coeff k (f (max m (k + 1))) ≡ PowerSeries.coeff k (f (max n (k + 1)))
          [SMOD (IsLocalRing.maximalIdeal ℤ_[p.val]) ^ m • (⊤ : Submodule ℤ_[p.val] ℤ_[p.val])] := by
      intro k m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have hle : max m (k + 1) ≤ max n (k + 1) := max_le_max_right (k + 1) hmn
      have hfac := AdicCompletion.factor_evalₐTC (I := J) (m := 2 * max m (k + 1))
        (n := 2 * max n (k + 1)) (by omega) z
      rw [← hf (max m (k + 1)), ← hf (max n (k + 1))] at hfac
      change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
        (Ideal.Quotient.mk _ (f (max n (k + 1)))) =
        Ideal.Quotient.mk _ (f (max m (k + 1))) at hfac
      rw [Ideal.Quotient.factor_mk] at hfac
      have hdiff : f (max m (k + 1)) - f (max n (k + 1)) ∈ J ^ (2 * max m (k + 1)) :=
        Ideal.Quotient.eq.mp hfac.symm
      have hdvd := (mem_powerSeries_pow_sup_iff p (max m (k + 1)) _).mp
        (hJ_pow _ hdiff) k (by omega)
      rw [map_sub] at hdvd
      exact (pow_dvd_pow (p.val : ℤ_[p.val]) (le_max_left m (k + 1))).trans hdvd
    have hlim : ∀ k : ℕ, ∃ a : ℤ_[p.val], ∀ m : ℕ,
        (p.val : ℤ_[p.val]) ^ m ∣ PowerSeries.coeff k (f (max m (k + 1))) - a := by
      intro k
      obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[p.val])
        inferInstance (f := fun m => PowerSeries.coeff k (f (max m (k + 1))))
        (fun hmn => hcompat k _ _ hmn)
      refine ⟨a, fun m => ?_⟩
      have hm := ha m
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
      exact hm
    choose a ha using hlim
    let g : R := PowerSeries.mk a
    refine ⟨g, AdicCompletion.ext_evalₐ fun n => ?_⟩
    rw [AdicCompletion.evalₐ_of]
    have hfac := AdicCompletion.factor_evalₐTC (I := J) (m := n) (n := 2 * n) (by omega) z
    rw [← hfac, ← hf n]
    change Ideal.Quotient.mk (J ^ n) g =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ (f n))
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    refine hJ_le n ((mem_powerSeries_pow_sup_iff p n (g - f n)).mpr fun k hk => ?_)
    rw [map_sub, PowerSeries.coeff_mk]
    have hmax : max n (k + 1) = n := max_eq_left (by omega)
    have h1 := ha k n
    rw [hmax] at h1
    simpa only [neg_sub] using dvd_neg.mpr h1

end PrimeBaseHelpers

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The (p,h)-adic base is ℤₚ⟦h⟧,
with q corresponding to 1 plus the formal variable. -/
theorem prime_base_powerSeries (p : Nat.Primes) :
    let A := primeCompletion p (CommAlgCat.of S S)
    ∃ e : A ≃+* PowerSeries ℤ_[p.val],
      e (algebraMap S A Polynomial.X) = 1 + PowerSeries.X := by
  intro A
  let R := PowerSeries ℤ_[p.val]
  let φ : S →+* R :=
    Polynomial.eval₂RingHom (PowerSeries.C.comp (Int.castRingHom ℤ_[p.val])) (1 + PowerSeries.X)
  have hφX : φ Polynomial.X = 1 + PowerSeries.X := Polynomial.eval₂_X _ _
  have hφh : φ h = PowerSeries.X := by
    rw [h, map_sub, hφX, map_one, add_sub_cancel_left]
  have hφp : φ (p.val : S) = (p.val : R) := map_natCast φ p.val
  let σ : S ≃+* S :=
    RingEquiv.ofRingHom
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1))
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1))
      (by
        apply Polynomial.ringHom_ext'
        · apply RingHom.ext; intro z; simp
        · simp)
      (by
        apply Polynomial.ringHom_ext'
        · apply RingHom.ext; intro z; simp
        · simp)
  have hσX : σ Polynomial.X = Polynomial.X + 1 := Polynomial.eval₂_X _ _
  have hσ_symm_X : σ.symm Polynomial.X = h := Polynomial.eval₂_X _ _
  have hσ_h : σ h = Polynomial.X := by
    rw [← hσ_symm_X, RingEquiv.apply_symm_apply]
  let ψ : S →+* R := φ.comp σ.symm.toRingHom
  have hψ_coeff : ∀ (g : S) (k : ℕ), PowerSeries.coeff k (ψ g) = (g.coeff k : ℤ_[p.val]) := by
    have hψ_eq : ψ = (PowerSeries.map (Int.castRingHom ℤ_[p.val])).comp
        (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext; intro z
        change φ (σ.symm (Polynomial.C z)) =
          PowerSeries.map (Int.castRingHom ℤ_[p.val]) (Polynomial.coeToPowerSeries.ringHom (Polynomial.C z))
        have h1 : σ.symm (Polynomial.C z) = Polynomial.C z := Polynomial.eval₂_C _ _
        rw [h1, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, PowerSeries.map_C]
        exact Polynomial.eval₂_C _ _
      · simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          hσ_symm_X, hφh, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
          PowerSeries.map_X]
    intro g k
    rw [hψ_eq, RingHom.comp_apply, PowerSeries.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe, Int.coe_castRingHom]
  have hbij_mod : ∀ n : ℕ+,
      Function.Bijective (Ideal.quotientMap
        (I := Ideal.span {(p.val : S) ^ n.val} ⊔ Ideal.span {h ^ n.val})
        (Ideal.span {φ (p.val : S) ^ n.val} ⊔ Ideal.span {φ h ^ n.val}) φ (by
          refine sup_le ?_ ?_
          · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
          · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) := by
    intro n
    let L_S : Ideal S := Ideal.span {(p.val : S) ^ n.val} ⊔ Ideal.span {h ^ n.val}
    let L_P : Ideal R := Ideal.span {φ (p.val : S) ^ n.val} ⊔ Ideal.span {φ h ^ n.val}
    have hL_P : L_P = Ideal.span {(p.val : R) ^ n.val} ⊔ Ideal.span {(PowerSeries.X : R) ^ n.val} := by
      dsimp only [L_P]; rw [hφp, hφh]
    constructor
    · intro z₁ z₂ hz
      obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
      obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
      rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq, ← map_sub] at hz
      rw [Ideal.Quotient.eq]
      let g : S := σ (f₁ - f₂)
      have hψg : ψ g = φ (f₁ - f₂) := by
        dsimp only [ψ, g]
        rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply]
      have hg_mem : g ∈ Ideal.span {(p.val : S) ^ n.val} ⊔ Ideal.span {(Polynomial.X : S) ^ n.val} := by
        rw [mem_poly_pow_sup_iff]
        intro k hk
        have hdvd : (p.val : ℤ_[p.val]) ^ n.val ∣ (g.coeff k : ℤ_[p.val]) := by
          rw [← hψ_coeff g k, hψg]
          exact (mem_powerSeries_pow_sup_iff p n.val (φ (f₁ - f₂))).mp (hL_P ▸ hz) k hk
        have hker : PadicInt.toZModPow n.val (g.coeff k : ℤ_[p.val]) = 0 := by
          rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
          exact hdvd
        rw [map_intCast] at hker
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff k) (p.val ^ n.val)).mp hker
      have hmap : (Ideal.span {(p.val : S) ^ n.val} ⊔ Ideal.span {(Polynomial.X : S) ^ n.val}).map
          σ.symm.toRingHom = L_S := by
        rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
          map_pow, map_natCast, map_pow]
        change Ideal.span {(p.val : S) ^ n.val} ⊔ Ideal.span {σ.symm Polynomial.X ^ n.val} = L_S
        rw [hσ_symm_X]
      have hmem' : σ.symm g ∈ L_S := hmap ▸ Ideal.mem_map_of_mem σ.symm.toRingHom hg_mem
      simpa only [g, RingEquiv.symm_apply_apply] using hmem'
    · intro z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      let g : S := ∑ k ∈ Finset.range n.val,
        Polynomial.C ((PadicInt.toZModPow n.val (PowerSeries.coeff k f)).val : ℤ) * Polynomial.X ^ k
      refine ⟨Ideal.Quotient.mk L_S (σ.symm g), ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      change φ (σ.symm g) - f ∈ L_P
      rw [hL_P, mem_powerSeries_pow_sup_iff]
      intro k hk
      rw [map_sub]
      have hcg : PowerSeries.coeff k (φ (σ.symm g)) =
          ((PadicInt.toZModPow n.val (PowerSeries.coeff k f)).val : ℤ_[p.val]) := by
        change PowerSeries.coeff k (ψ g) = _
        rw [hψ_coeff g k]
        have hsum : g.coeff k = ∑ j ∈ Finset.range n.val,
            (Polynomial.C ((PadicInt.toZModPow n.val (PowerSeries.coeff j f)).val : ℤ) *
              Polynomial.X ^ j).coeff k := map_sum (Polynomial.lcoeff ℤ k) _ _
        rw [hsum, Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one,
            Int.cast_natCast]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne.symm, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr hk)).elim
      rw [hcg, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  let φₐ : S →ₐ[ℤ] R :=
    { φ with
      commutes' := fun z => by
        rw [eq_intCast (algebraMap ℤ S), eq_intCast (algebraMap ℤ R)]
        exact map_intCast φ z }
  have hbij_map := adicCompletion_map_bijective_two_gen (p.val : S) h φₐ hbij_mod
  have hJ_eq : Ideal.span {φₐ (p.val : S), φₐ h} = Ideal.span {(p.val : R), PowerSeries.X} := by
    change Ideal.span {φ (p.val : S), φ h} = _
    rw [hφp, hφh]
  have hbij_of : Function.Bijective (algebraMap R (AdicCompletion (Ideal.span {φₐ (p.val : S), φₐ h}) R)) := by
    have h1 := powerSeries_padicInt_of_bijective p
    change Function.Bijective (AdicCompletion.of (Ideal.span {φₐ (p.val : S), φₐ h}) R)
    rw [hJ_eq]
    exact h1
  let e₁ : A ≃+* AdicCompletion (Ideal.span {φₐ (p.val : S), φₐ h}) R :=
    RingEquiv.ofBijective (AdicCompletion.mapₐ φₐ _).toRingHom hbij_map
  let e₂ : R ≃+* AdicCompletion (Ideal.span {φₐ (p.val : S), φₐ h}) R :=
    RingEquiv.ofBijective (algebraMap R (AdicCompletion (Ideal.span {φₐ (p.val : S), φₐ h}) R)) hbij_of
  refine ⟨e₁.trans e₂.symm, ?_⟩
  apply e₂.injective
  rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change (AdicCompletion.mapₐ φₐ _) (AdicCompletion.of (Ideal.span {(p.val : S), h}) S Polynomial.X) =
    AdicCompletion.of _ R (1 + PowerSeries.X)
  rw [AdicCompletion.mapₐ_of]
  exact congrArg (AdicCompletion.of _ R) hφX

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The p-derivation on a (p,h)-adic completion
extends the given p-derivation on its dense subring. -/
@[expose, instance_reducible] def primeCompletionDelta (p : Nat.Primes) (A : CommAlgCat.{u} P)
    [DeltaRing p.val A] : DeltaRing p.val (primeCompletion p A) :=
  DeltaRing.adicCompletion (I := primeIdeal p A) (Ideal.subset_span (Set.mem_insert _ _))

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The completed ambient coefficient map
is a map of δ-rings for the p-derivations extended from P and Eₚ. -/
theorem Setup.primeFactor_coeff_isDeltaMap (V : Setup P R) (p : Nat.Primes) :
    let E := CommAlgCat.of P (V.E p)
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p (CommAlgCat.of P P)
    letI := primeCompletionDelta p E
    DeltaRing.IsDeltaMap p.val
      (primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)).toRingHom := by
  let E := CommAlgCat.of P (V.E p)
  let _ := V.toAmbient.deltaRing p
  exact isDeltaMap_adicCompletion_mapₐ
    (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert _ _))
    (Algebra.ofId P E) _ (V.coeff_isDeltaMap p)

section PrimeQPDHelpers

private theorem qInt_sub_h_pow_mem_span_prime (p : Nat.Primes) :
    ∃ r : S, qInt p.val = h ^ (p.val - 1) + (p.val : S) * r := by
  have hp_pos : 0 < p.val := p.property.pos
  have hX : (Polynomial.X : S) = h + 1 := by simp only [h, sub_add_cancel]
  have hmul : h * qInt p.val = Polynomial.X ^ p.val - 1 := by
    rw [mul_comm, qInt_eq_sum, ← QCrys.qInteger_eq_sum, h]
    exact QCrys.qInteger_mul_sub_one Polynomial.X p.val
  have hbin : Polynomial.X ^ p.val - 1 =
      h ^ p.val + ∑ k ∈ Finset.Ico 1 p.val, h ^ k * (Nat.choose p.val k : S) := by
    rw [hX, add_pow]
    have hsplit : Finset.range (p.val + 1) =
        insert 0 (insert p.val (Finset.Ico 1 p.val)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one]
    ring
  have hdvd_fac : ∀ n : ℕ, p.val ∣ n.factorial ↔ p.val ≤ n := fun n => by
    induction n with
    | zero =>
      exact ⟨fun hd => (p.property.not_dvd_one hd).elim, fun hle => by have := p.property.pos; omega⟩
    | succ n ih =>
      rw [Nat.factorial_succ, p.property.dvd_mul, ih]
      constructor
      · rintro (hd | hle)
        · exact Nat.le_of_dvd (Nat.succ_pos n) hd
        · omega
      · intro hle
        by_cases hle' : p.val ≤ n
        · exact Or.inr hle'
        · have heq : p.val = n + 1 := by omega
          exact Or.inl (heq ▸ dvd_rfl)
  have hdvd : ∀ k ∈ Finset.Ico 1 p.val, ∃ c : ℕ, Nat.choose p.val k = p.val * c := fun k hk => by
    have hk' := Finset.mem_Ico.mp hk
    have hch := Nat.choose_mul_factorial_mul_factorial (le_of_lt hk'.2)
    have hp_dvd_fac : p.val ∣ p.val.factorial := (hdvd_fac p.val).mpr le_rfl
    rw [← hch] at hp_dvd_fac
    have hnot1 : ¬ p.val ∣ k.factorial := by rw [hdvd_fac]; omega
    have hnot2 : ¬ p.val ∣ (p.val - k).factorial := by rw [hdvd_fac]; omega
    rcases p.property.dvd_mul.mp hp_dvd_fac with h1 | h2
    · rcases p.property.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact (hnot1 h4).elim
    · exact (hnot2 h2).elim
  choose c hc using hdvd
  let r : S := ∑ k ∈ Finset.Ico 1 p.val, if hk : k ∈ Finset.Ico 1 p.val then
    h ^ (k - 1) * (c k hk : S) else 0
  refine ⟨r, h_isRegular_S ?_⟩
  change h * qInt p.val = h * (h ^ (p.val - 1) + (p.val : S) * r)
  rw [hmul, hbin, mul_add, ← pow_succ', Nat.sub_add_cancel hp_pos]
  congr 1
  dsimp only [r]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [dite_eq_left hk, hc k hk, Nat.cast_mul]
  have hpow : h * h ^ (k - 1) = h ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  calc h ^ k * ((p.val : S) * (c k hk : S))
      = (h * h ^ (k - 1)) * ((p.val : S) * (c k hk : S)) := by rw [hpow]
    _ = h * ((p.val : S) * (h ^ (k - 1) * (c k hk : S))) := by ring

private theorem prime_regular_special_target (V : Presentation P R) (p : Nat.Primes) :
    let R₀ := R ⧸ level (algebraMap S R h) 1
    Function.Injective ((p.val : R₀) * ·) := by
  intro R₀
  let _ : Algebra.Smooth S R := V.smooth
  have _ : Module.Flat S R := inferInstance
  let _ : Algebra S ℤ := (Polynomial.evalRingHom (1 : ℤ)).toAlgebra
  have hmk : ∀ s : S, Ideal.Quotient.mk (level (algebraMap S R h) 1) (algebraMap S R s) =
      ((Polynomial.eval (1 : ℤ) s : ℤ) : R₀) := fun s => by
    have hs : s - Polynomial.C (Polynomial.eval 1 s) ∈ Ideal.span {h} := by
      rw [Ideal.mem_span_singleton]
      exact Polynomial.dvd_iff_isRoot.mpr (by
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_self])
    apply sub_eq_zero.mp
    have hC : ((Polynomial.eval (1 : ℤ) s : ℤ) : R₀) =
        Ideal.Quotient.mk (level (algebraMap S R h) 1)
          (algebraMap S R (Polynomial.C (Polynomial.eval 1 s))) := by
      have hC1 : Polynomial.C (Polynomial.eval (1 : ℤ) s) =
          ((Polynomial.eval (1 : ℤ) s : ℤ) : S) := eq_intCast (Polynomial.C : ℤ →+* S) _
      rw [hC1, map_intCast, map_intCast]
    rw [hC, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
    rw [hq, map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨algebraMap S R q, rfl⟩
  let toQ_bilin : ℤ →ₗ[S] (R →ₗ[S] R₀) :=
    { toFun := fun z =>
        { toFun := fun r => (z : R₀) * Ideal.Quotient.mk (level (algebraMap S R h) 1) r
          map_add' := fun r₁ r₂ => by rw [map_add, mul_add]
          map_smul' := fun s r => by
            rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
            change (z : R₀) * (Ideal.Quotient.mk (level (algebraMap S R h) 1) (algebraMap S R s) *
                Ideal.Quotient.mk (level (algebraMap S R h) 1) r) =
              Ideal.Quotient.mk (level (algebraMap S R h) 1) (algebraMap S R s) *
                ((z : R₀) * Ideal.Quotient.mk (level (algebraMap S R h) 1) r)
            ring }
      map_add' := fun z₁ z₂ => by
        ext r
        change ((z₁ + z₂ : ℤ) : R₀) * Ideal.Quotient.mk (level (algebraMap S R h) 1) r =
          (z₁ : R₀) * Ideal.Quotient.mk (level (algebraMap S R h) 1) r +
            (z₂ : R₀) * Ideal.Quotient.mk (level (algebraMap S R h) 1) r
        rw [Int.cast_add, add_mul]
      map_smul' := fun s z => by
        apply LinearMap.ext
        intro r
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def]
        change (((Polynomial.eval (1 : ℤ) s * z : ℤ) : R₀) *
            Ideal.Quotient.mk (level (algebraMap S R h) 1) r) =
          Ideal.Quotient.mk (level (algebraMap S R h) 1) (algebraMap S R s) *
            ((z : R₀) * Ideal.Quotient.mk (level (algebraMap S R h) 1) r)
        rw [hmk s, Int.cast_mul, mul_assoc] }
  let toQ : TensorProduct S ℤ R →ₗ[ℤ] R₀ :=
    (TensorProduct.lift toQ_bilin).restrictScalars ℤ
  have hker_toT : level (algebraMap S R h) 1 ≤
      RingHom.ker ((Algebra.TensorProduct.includeRight (R := S) (A := ℤ) (B := R)).toRingHom) := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change (1 : ℤ) ⊗ₜ[S] (algebraMap S R h) = 0
    have hsm : (1 : ℤ) ⊗ₜ[S] (h • (1 : R)) = (h • (1 : ℤ)) ⊗ₜ[S] (1 : R) :=
      (TensorProduct.smul_tmul h (1 : ℤ) (1 : R)).symm
    have h1 : (algebraMap S R h) = h • (1 : R) := by rw [Algebra.smul_def, mul_one]
    have h2 : (h • (1 : ℤ)) = 0 := by
      change Polynomial.eval (1 : ℤ) h * 1 = 0
      simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul]
    rw [h1, hsm, h2, TensorProduct.zero_tmul]
  let fromQ_ring : R₀ →+* TensorProduct S ℤ R :=
    Ideal.Quotient.lift _
      (Algebra.TensorProduct.includeRight (R := S) (A := ℤ) (B := R)).toRingHom hker_toT
  let fromQ : R₀ →ₗ[ℤ] TensorProduct S ℤ R :=
    { toFun := fromQ_ring
      map_add' := map_add fromQ_ring
      map_smul' := fun z x => by simp only [zsmul_eq_mul, map_mul, map_intCast, RingHom.id_apply] }
  have htoQ_tmul : ∀ (z : ℤ) (r : R),
      toQ (z ⊗ₜ[S] r) = (z : R₀) * Ideal.Quotient.mk (level (algebraMap S R h) 1) r := fun z r => by
    dsimp only [toQ, LinearMap.coe_restrictScalars]
    rw [TensorProduct.lift.tmul]
    rfl
  let e : TensorProduct S ℤ R ≃ₗ[ℤ] R₀ :=
    LinearEquiv.ofLinearMap toQ fromQ
      (by
        apply LinearMap.ext
        intro x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        have hf : fromQ (Ideal.Quotient.mk (level (algebraMap S R h) 1) r) = (1 : ℤ) ⊗ₜ[S] r := rfl
        rw [hf, htoQ_tmul, Int.cast_one, one_mul])
      (by
        apply LinearMap.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul z r =>
          rw [LinearMap.comp_apply, LinearMap.id_apply, htoQ_tmul]
          change fromQ_ring ((z : R₀) * Ideal.Quotient.mk _ r) = z ⊗ₜ[S] r
          rw [map_mul, map_intCast]
          change (z : TensorProduct S ℤ R) * ((1 : ℤ) ⊗ₜ[S] r) = z ⊗ₜ[S] r
          rw [← zsmul_eq_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | add x y hx hy =>
          simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at hx hy ⊢
          rw [hx, hy])
  have _ : Module.Flat ℤ (TensorProduct S ℤ R) := by
    convert Module.Flat.baseChange S ℤ R using 1
    exact Subsingleton.elim _ _
  have _ : Module.Flat ℤ R₀ := Module.Flat.of_linearEquiv e.symm
  have hpZ : IsRegular (p.val : ℤ) :=
    isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := R₀) hpZ
  intro x y hxy
  apply hreg
  dsimp only
  rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast]
  exact hxy

private theorem prime_pow_mult_product_valuation (p : Nat.Primes) [Fact p.val.Prime] (r : ℕ) :
    let m := p.val ^ r
    let P := ∏ j ∈ Finset.range p.val, Nat.choose ((j + 1) * m) m
    (m.factorial) ^ p.val * P = (p.val ^ (r + 1)).factorial ∧
      ∃ c : ℕ, P = p.val * c ∧ ¬ p.val ∣ c := by
  intro m P
  have hprod : ∀ k : ℕ, (m.factorial) ^ k * ∏ j ∈ Finset.range k, Nat.choose ((j + 1) * m) m =
      (k * m).factorial := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, zero_mul,
        Nat.factorial_zero]
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have hch := Nat.choose_mul_factorial_mul_factorial
        (Nat.le_mul_of_pos_left m (Nat.succ_pos k))
      have hsub : (k + 1) * m - m = k * m := by rw [add_mul, one_mul, Nat.add_sub_cancel]
      rw [hsub] at hch
      calc m.factorial ^ k * m.factorial *
            ((∏ j ∈ Finset.range k, Nat.choose ((j + 1) * m) m) * Nat.choose ((k + 1) * m) m)
          = Nat.choose ((k + 1) * m) m * m.factorial *
              (m.factorial ^ k * ∏ j ∈ Finset.range k, Nat.choose ((j + 1) * m) m) := by ring
        _ = Nat.choose ((k + 1) * m) m * m.factorial * (k * m).factorial := by rw [ih]
        _ = ((k + 1) * m).factorial := hch
  have hPeq : (m.factorial) ^ p.val * P = (p.val ^ (r + 1)).factorial := by
    have h1 := hprod p.val
    rwa [← pow_succ'] at h1
  refine ⟨hPeq, ?_⟩
  have hmult1 : multiplicity p.val 1 = 0 := multiplicity_eq_zero_of_not_dvd p.property.not_dvd_one
  have hmult_fac_mul : ∀ k : ℕ, multiplicity p.val (p.val * k).factorial =
      multiplicity p.val k.factorial + k := by
    intro k
    induction k with
    | zero => simp only [mul_zero, Nat.factorial_zero, hmult1, add_zero]
    | succ k ih =>
      have hstep : ∀ t : ℕ, t < p.val →
          multiplicity p.val (p.val * k + t).factorial = multiplicity p.val (p.val * k).factorial := by
        intro t
        induction t with
        | zero => intro _; rw [add_zero]
        | succ t iht =>
          intro ht
          rw [← Nat.add_assoc, Nat.factorial_succ,
            multiplicity_mul p.property.prime
              (FiniteMultiplicity.of_prime_left p.property.prime
                (mul_ne_zero (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _))),
            iht (by omega)]
          have hnd : ¬ p.val ∣ (p.val * k + t + 1) := by
            intro hd
            have h1 : p.val ∣ (t + 1) := by
              rw [Nat.add_assoc] at hd
              exact (Nat.dvd_add_right (dvd_mul_right p.val k)).mp hd
            have h2 := Nat.le_of_dvd (Nat.succ_pos t) h1
            omega
          rw [multiplicity_eq_zero_of_not_dvd hnd, zero_add]
      have hmul_eq : p.val * (k + 1) = (p.val * k + (p.val - 1)) + 1 := by
        rw [mul_add, mul_one]
        have hp1 : 1 ≤ p.val := p.property.pos
        omega
      rw [hmul_eq, Nat.factorial_succ, ← hmul_eq,
        multiplicity_mul p.property.prime
          (FiniteMultiplicity.of_prime_left p.property.prime
            (mul_ne_zero (mul_ne_zero p.property.ne_zero (Nat.succ_ne_zero k)) (Nat.factorial_ne_zero _))),
        multiplicity_mul p.property.prime
          (FiniteMultiplicity.of_prime_left p.property.prime
            (mul_ne_zero p.property.ne_zero (Nat.succ_ne_zero k))),
        hstep (p.val - 1) (Nat.sub_lt p.property.pos Nat.one_pos), ih,
        multiplicity_self (FiniteMultiplicity.of_prime_left p.property.prime p.property.ne_zero),
        Nat.factorial_succ,
        multiplicity_mul p.property.prime
          (FiniteMultiplicity.of_prime_left p.property.prime
            (mul_ne_zero (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)))]
      omega
  have hval_fac : ∀ n : ℕ,
      multiplicity p.val (p.val ^ (n + 1)).factorial =
        p.val * multiplicity p.val (p.val ^ n).factorial + 1 := by
    intro n
    induction n with
    | zero =>
      rw [pow_one, pow_zero, Nat.factorial_one, hmult1, mul_zero, zero_add]
      have h1 := hmult_fac_mul 1
      rw [mul_one, Nat.factorial_one, hmult1, zero_add] at h1
      exact h1
    | succ n ih =>
      have h1 := hmult_fac_mul (p.val ^ (n + 1))
      have h2 := hmult_fac_mul (p.val ^ n)
      rw [← pow_succ'] at h1 h2
      calc multiplicity p.val (p.val ^ (n + 1 + 1)).factorial
          = multiplicity p.val (p.val ^ (n + 1)).factorial + p.val ^ (n + 1) := h1
        _ = (p.val * multiplicity p.val (p.val ^ n).factorial + 1) + p.val ^ (n + 1) := by rw [ih]
        _ = p.val * (multiplicity p.val (p.val ^ n).factorial + p.val ^ n) + 1 := by
            rw [pow_succ']; ring
        _ = p.val * multiplicity p.val (p.val ^ (n + 1)).factorial + 1 := by rw [← h2]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPeq
    exact Nat.factorial_ne_zero _ hPeq.symm
  have hfin_lhs : FiniteMultiplicity p.val ((m.factorial) ^ p.val * P) :=
    FiniteMultiplicity.of_prime_left p.property.prime (by
      rw [hPeq]; exact Nat.factorial_ne_zero _)
  have hfin_P : FiniteMultiplicity p.val P :=
    FiniteMultiplicity.of_prime_left p.property.prime hP_ne
  have hmult_eq : multiplicity p.val (m.factorial ^ p.val) + multiplicity p.val P =
      multiplicity p.val (p.val ^ (r + 1)).factorial := by
    rw [← hPeq, multiplicity_mul p.property.prime hfin_lhs]
  have hmult_pow : multiplicity p.val (m.factorial ^ p.val) =
      p.val * multiplicity p.val m.factorial :=
    multiplicity_pow p.property.prime
  have hmult_P : multiplicity p.val P = 1 := by
    have h1 := hval_fac r
    dsimp only [m] at hmult_eq hmult_pow
    omega
  have hdvd1 : p.val ∣ P := by
    have h := hfin_P.pow_dvd_iff_le_multiplicity (k := 1)
    rw [pow_one, hmult_P] at h
    exact h.mpr le_rfl
  obtain ⟨c, hc⟩ := hdvd1
  refine ⟨c, hc, fun hpc => ?_⟩
  obtain ⟨d, rfl⟩ := hpc
  have hdvd2 : p.val ^ 2 ∣ P := ⟨d, by rw [hc, sq]; ring⟩
  have h2 := (hfin_P.pow_dvd_iff_le_multiplicity (k := 2)).mp hdvd2
  omega

private theorem choose_prime_pow_mul_not_dvd (p : Nat.Primes) [Fact p.val.Prime]
    (r d : ℕ) (hd : ¬ p.val ∣ d) :
    ¬ p.val ∣ Nat.choose (p.val ^ r * d) (p.val ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero, one_mul, Nat.choose_one_right] using hd
  | succ r ih =>
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p.val) (n := p.val ^ (r + 1) * d) (k := p.val ^ (r + 1))
    have hn_mod : p.val ^ (r + 1) * d % p.val = 0 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod_right]
    have hk_mod : p.val ^ (r + 1) % p.val = 0 := by
      rw [pow_succ', Nat.mul_mod_right]
    have hn_div : p.val ^ (r + 1) * d / p.val = p.val ^ r * d := by
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ p.property.pos]
    have hk_div : p.val ^ (r + 1) / p.val = p.val ^ r := by
      rw [pow_succ', Nat.mul_div_right _ p.property.pos]
    rw [hn_mod, hk_mod, hn_div, hk_div, Nat.choose_zero_right, one_mul] at hmod
    intro hdvd
    exact ih ((Nat.ModEq.dvd_iff hmod dvd_rfl).mp hdvd)

private theorem setup_B_to_D_primeCompletion_bijective (V : Setup P R) (p : Nat.Primes) :
    Function.Bijective (primeCompletionMap p (A := V.B) (A' := V.D) (toCompletion V.B)) := by
  refine adicCompletion_map_bijective_of_prime_pow p (toCompletion V.B) fun a => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero a.ne_zero
  have hbij_trunc : Function.Bijective (truncMap (toCompletion V.B) a.val) := by
    rw [hm]
    exact completion_trunc V m
  let eT : (V.B ⧸ level (parameter V.B) a.val) ≃+* (V.D ⧸ level (parameter V.D) a.val) :=
    (AlgEquiv.ofBijective _ hbij_trunc).toRingEquiv
  let qB := (DoubleQuot.quotQuotEquivQuotSup (level (parameter V.B) a.val) (level (p.val : V.B) a.val)).symm
  let qD := (DoubleQuot.quotQuotEquivQuotSup (level (parameter V.D) a.val) (level (p.val : V.D) a.val)).symm
  have hlvB : level (p.val : V.B) a.val = Ideal.span {(p.val : V.B) ^ a.val} :=
    Ideal.span_singleton_pow _ _
  have hlvD : level (p.val : V.D) a.val = Ideal.span {(p.val : V.D) ^ a.val} :=
    Ideal.span_singleton_pow _ _
  let eQ := Ideal.quotientEquiv
    ((level (p.val : V.B) a.val).map (Ideal.Quotient.mk (level (parameter V.B) a.val)))
    ((level (p.val : V.D) a.val).map (Ideal.Quotient.mk (level (parameter V.D) a.val)))
    eT (by
      rw [Ideal.map_map, hlvB, Ideal.map_span, Set.image_singleton,
        hlvD, Ideal.map_span, Set.image_singleton]
      change Ideal.span {eT (Ideal.Quotient.mk _ ((p.val : V.B) ^ a.val))} = _
      rw [map_pow, map_natCast, map_pow, map_natCast, map_pow, map_natCast])
  suffices hf₁ : Ideal.quotientMap (level (parameter V.D) a.val ⊔ level (p.val : V.D) a.val)
      (toCompletion V.B).toRingHom (prime_pow_comap_le p (toCompletion V.B) a.val a.val) =
      (qB.trans (eQ.trans qD.symm)).toRingHom by
    change Function.Bijective (Ideal.quotientMap
      (level (parameter V.D) a.val ⊔ level (p.val : V.D) a.val)
      (toCompletion V.B).toRingHom (prime_pow_comap_le p (toCompletion V.B) a.val a.val))
    rw [hf₁]
    exact (qB.trans (eQ.trans qD.symm)).bijective
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro b
  apply qD.injective
  have hl : qD (Ideal.Quotient.mk _ (toCompletion V.B b)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (level (parameter V.D) a.val) (toCompletion V.B b)) := rfl
  have hr : qD ((qB.trans (eQ.trans qD.symm)) (Ideal.Quotient.mk _ b)) =
      Ideal.Quotient.mk _ (eT (Ideal.Quotient.mk (level (parameter V.B) a.val) b)) := by
    change qD (qD.symm (eQ (qB (Ideal.Quotient.mk _ b)))) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  change qD (Ideal.Quotient.mk _ (toCompletion V.B b)) =
    qD ((qB.trans (eQ.trans qD.symm)) (Ideal.Quotient.mk _ b))
  rw [hl, hr]
  rfl

private theorem primeCompletion_D_reg_and_qInt_reg (V : Setup P R) (p : Nat.Primes) :
    let D' := primeCompletion p V.D
    Function.Injective ((p.val : D') * ·) ∧
      (∀ z : D', parameter D' * z ∈ Ideal.span {(p.val : D')} → z ∈ Ideal.span {(p.val : D')}) ∧
      (∀ z : D', algebraMap P D' (algebraMap S P (qInt p.val)) * z ∈ Ideal.span {(p.val : D')} →
        z ∈ Ideal.span {(p.val : D')}) ∧
      IsRegular (algebraMap P D' (algebraMap S P (qInt p.val))) := by
  intro D'
  have hsepD : ∀ x : V.D, (∀ n : ℕ, parameter V.D ^ n ∣ x) → x = 0 := by
    have hpar : parameter V.D = toCompletion V.B (parameter V.B) :=
      ((toCompletion V.B).commutes (algebraMap S P h)).symm
    rw [hpar]
    exact adicCompletion_principal_separated (parameter V.B)
  have hp_reg_D : Function.Injective ((p.val : V.D) * ·) :=
    regular_of_mod_regular (parameter V.D) (p.val : V.D) (h_regular_D V) hsepD
      V.rho (setup_rho_ker V) (by rw [map_natCast]; exact setup_prime_regular_C V p)
  have hcancel_p_hpow : ∀ (n : ℕ) (x : V.D),
      (p.val : V.D) * x ∈ level (parameter V.D) n → x ∈ level (parameter V.D) n := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [level, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro x hx
      rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨u, hu⟩ := hx
      have hx0 : V.rho x = 0 := by
        apply setup_prime_regular_C V p
        change (p.val : V.toPresentation.C) * V.rho x = (p.val : V.toPresentation.C) * 0
        rw [mul_zero, ← map_natCast V.rho, ← map_mul, hu, map_mul, map_pow]
        have hr0 : V.rho (parameter V.D) = 0 := by
          rw [← RingHom.mem_ker, setup_rho_ker]
          exact Ideal.mem_span_singleton_self _
        rw [hr0, zero_pow (Nat.succ_ne_zero n), zero_mul]
      have hx_mem : x ∈ Ideal.span {parameter V.D} := by rwa [← setup_rho_ker V, RingHom.mem_ker]
      obtain ⟨x₁, rfl⟩ := Ideal.mem_span_singleton.mp hx_mem
      have hpx₁ : (p.val : V.D) * x₁ ∈ level (parameter V.D) n := by
        rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        refine ⟨u, h_regular_D V ?_⟩
        change parameter V.D * ((p.val : V.D) * x₁) = parameter V.D * (parameter V.D ^ n * u)
        rw [pow_succ'] at hu
        linear_combination hu
      have hx₁ := ih x₁ hpx₁
      rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx₁
      obtain ⟨v, hv⟩ := hx₁
      exact ⟨v, by rw [hv, pow_succ']; ring⟩
  have hA : ∀ (n k : ℕ) (x : V.D),
      (p.val : V.D) * x ∈ level (parameter V.D) n ⊔ level (p.val : V.D) (k + 1) →
        x ∈ level (parameter V.D) n ⊔ level (p.val : V.D) k := by
    intro n k x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
    obtain ⟨v, rfl⟩ := hb
    have hsub : (p.val : V.D) * (x - (p.val : V.D) ^ k * v) ∈ level (parameter V.D) n := by
      have heq : (p.val : V.D) * (x - (p.val : V.D) ^ k * v) = a := by
        rw [mul_sub, ← hab, pow_succ']; ring
      rw [heq]; exact ha
    have hmem := hcancel_p_hpow n _ hsub
    have hx_eq : x = (x - (p.val : V.D) ^ k * v) + (p.val : V.D) ^ k * v := by ring
    rw [hx_eq]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hmem)
      (Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.mpr ⟨v, rfl⟩))
  have hB1 : ∀ x : V.D, parameter V.D * x ∈ Ideal.span {(p.val : V.D)} →
      x ∈ Ideal.span {(p.val : V.D)} := by
    intro x hx
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hx
    have hv0 : V.rho v = 0 := by
      apply setup_prime_regular_C V p
      change (p.val : V.toPresentation.C) * V.rho v = (p.val : V.toPresentation.C) * 0
      rw [mul_zero, ← map_natCast V.rho, ← map_mul, ← hv, map_mul]
      have hr0 : V.rho (parameter V.D) = 0 := by
        rw [← RingHom.mem_ker, setup_rho_ker]
        exact Ideal.mem_span_singleton_self _
      rw [hr0, zero_mul]
    have hv_mem : v ∈ Ideal.span {parameter V.D} := by rwa [← setup_rho_ker V, RingHom.mem_ker]
    obtain ⟨v₁, rfl⟩ := Ideal.mem_span_singleton.mp hv_mem
    refine Ideal.mem_span_singleton.mpr ⟨v₁, h_regular_D V ?_⟩
    change parameter V.D * x = parameter V.D * ((p.val : V.D) * v₁)
    rw [hv]; ring
  have hp_reg_D' : Function.Injective ((p.val : D') * ·) := by
    intro z₁ z₂ hz
    dsimp only at hz
    apply sub_eq_zero.mp
    let z : AdicCompletion (primeIdeal p V.D) V.D := z₁ - z₂
    have h0 : (p.val : AdicCompletion (primeIdeal p V.D) V.D) * z = 0 := by
      change (p.val : D') * (z₁ - z₂) = 0
      rw [mul_sub, hz, sub_self]
    change z = 0
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1)) z)
    have hpa : (p.val : V.D) * a ∈ primeIdeal p V.D ^ (2 * (n + 1)) := by
      have he := congrArg (AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1))) h0
      rw [map_mul, map_natCast, map_zero, ← ha] at he
      change Ideal.Quotient.mk _ (p.val : V.D) * Ideal.Quotient.mk _ a = 0 at he
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at he
      exact he
    have ha_sup := hA (n + 1) n a (primeIdeal_pow_two_mul_le p V.D (n + 1) hpa)
    have ha_mem : a ∈ primeIdeal p V.D ^ n := by
      refine prime_pow_sup_le_primeIdeal_pow p V.D n ?_
      have hle : level (parameter V.D) (n + 1) ⊔ level (p.val : V.D) n ≤
          level (parameter V.D) n ⊔ level (p.val : V.D) n :=
        sup_le ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans le_sup_left) le_sup_right
      exact hle ha_sup
    have hfac := AdicCompletion.factor_evalₐTC (I := primeIdeal p V.D) (m := n)
      (n := 2 * (n + 1)) (by omega) z
    rw [← hfac, ← ha]
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
        (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact ha_mem
  have hh_mod_p : ∀ z : D', parameter D' * z ∈ Ideal.span {(p.val : D')} →
      z ∈ Ideal.span {(p.val : D')} := by
    intro z hz
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hz
    let zA : AdicCompletion (primeIdeal p V.D) V.D := z
    let wA : AdicCompletion (primeIdeal p V.D) V.D := w
    have hwA : algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D) (parameter V.D) * zA =
        (p.val : AdicCompletion (primeIdeal p V.D) V.D) * wA := hw
    have hlift : ∀ n : ℕ, ∃ (a b c : V.D),
        AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1)) zA = Ideal.Quotient.mk _ a ∧
        AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1)) wA = Ideal.Quotient.mk _ b ∧
        a - (p.val : V.D) * c ∈ level (parameter V.D) n := by
      intro n
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1)) zA)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1)) wA)
      have hdiff : parameter V.D * a - (p.val : V.D) * b ∈ primeIdeal p V.D ^ (2 * (n + 1)) := by
        have he := congrArg (AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1))) hwA
        rw [map_mul, map_mul, (AdicCompletion.evalₐ (primeIdeal p V.D) (2 * (n + 1))).commutes,
          map_natCast, ← ha, ← hb] at he
        change Ideal.Quotient.mk _ (parameter V.D) * Ideal.Quotient.mk _ a =
          Ideal.Quotient.mk _ (p.val : V.D) * Ideal.Quotient.mk _ b at he
        rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at he
        exact he
      obtain ⟨u', hu', v', hv', huv⟩ := Submodule.mem_sup.mp
        (primeIdeal_pow_two_mul_le p V.D (n + 1) hdiff)
      rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu' hv'
      obtain ⟨u, rfl⟩ := hu'
      obtain ⟨v, rfl⟩ := hv'
      have hmul_eq : parameter V.D * (a - parameter V.D ^ n * u) =
          (p.val : V.D) * (b + (p.val : V.D) ^ n * v) := by
        rw [pow_succ', pow_succ'] at huv
        linear_combination -huv
      have hdvd : a - parameter V.D ^ n * u ∈ Ideal.span {(p.val : V.D)} :=
        hB1 _ (Ideal.mem_span_singleton.mpr ⟨b + (p.val : V.D) ^ n * v, hmul_eq⟩)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdvd
      refine ⟨a, b, c, ha.symm, hb.symm, ?_⟩
      rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨u, by linear_combination hc⟩
    choose a b c ha hb hac using hlift
    have hcauchy : ∀ n : ℕ, c n ≡ c (n + 1) [SMOD (primeIdeal p V.D ^ n • ⊤ : Submodule V.D V.D)] := by
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have haa : a n - a (n + 1) ∈ primeIdeal p V.D ^ (2 * (n + 1)) := by
        have hfac := AdicCompletion.factor_evalₐTC (I := primeIdeal p V.D) (m := 2 * (n + 1))
          (n := 2 * (n + 2)) (by omega) zA
        rw [ha n, ha (n + 1)] at hfac
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
          (Ideal.Quotient.mk _ (a (n + 1))) = Ideal.Quotient.mk _ (a n) at hfac
        rw [Ideal.Quotient.factor_mk] at hfac
        exact Ideal.Quotient.eq.mp hfac.symm
      have haa_sup : a n - a (n + 1) ∈ level (parameter V.D) n ⊔ level (p.val : V.D) (n + 1) := by
        have hle : level (parameter V.D) (n + 1) ⊔ level (p.val : V.D) (n + 1) ≤
            level (parameter V.D) n ⊔ level (p.val : V.D) (n + 1) :=
          sup_le ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans le_sup_left) le_sup_right
        exact hle (primeIdeal_pow_two_mul_le p V.D (n + 1) haa)
      have hac1 : a (n + 1) - (p.val : V.D) * c (n + 1) ∈ level (parameter V.D) n :=
        Ideal.pow_le_pow_right (Nat.le_succ n) (hac (n + 1))
      have hpc : (p.val : V.D) * (c n - c (n + 1)) ∈
          level (parameter V.D) n ⊔ level (p.val : V.D) (n + 1) := by
        have heq : (p.val : V.D) * (c n - c (n + 1)) =
            (a n - a (n + 1)) - (a n - (p.val : V.D) * c n) +
              (a (n + 1) - (p.val : V.D) * c (n + 1)) := by ring
        rw [heq]
        exact Ideal.add_mem _ (Ideal.sub_mem _ haa_sup (Ideal.mem_sup_left (hac n)))
          (Ideal.mem_sup_left hac1)
      exact prime_pow_sup_le_primeIdeal_pow p V.D n (hA n n (c n - c (n + 1)) hpc)
    let cs : AdicCompletion.AdicCauchySequence (primeIdeal p V.D) V.D :=
      AdicCompletion.AdicCauchySequence.mk (primeIdeal p V.D) V.D c hcauchy
    let cLimA : AdicCompletion (primeIdeal p V.D) V.D := AdicCompletion.mk (primeIdeal p V.D) V.D cs
    let cLim : D' := cLimA
    refine Ideal.mem_span_singleton.mpr ⟨cLim, ?_⟩
    change zA = (p.val : AdicCompletion (primeIdeal p V.D) V.D) * cLimA
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_mul, map_natCast]
    dsimp only [cLimA]
    rw [AdicCompletion.evalₐ_mk]
    have hfac := AdicCompletion.factor_evalₐTC (I := primeIdeal p V.D) (m := n)
      (n := 2 * (n + 1)) (by omega) zA
    rw [← hfac, ha n]
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ (a n)) =
      Ideal.Quotient.mk _ (p.val : V.D) * Ideal.Quotient.mk _ (c n)
    rw [Ideal.Quotient.factor_mk, ← map_mul, Ideal.Quotient.eq]
    exact prime_pow_sup_le_primeIdeal_pow p V.D n (Ideal.mem_sup_left (hac n))
  have hhpow_mod_p : ∀ (m : ℕ) (z : D'), parameter D' ^ m * z ∈ Ideal.span {(p.val : D')} →
      z ∈ Ideal.span {(p.val : D')} := by
    intro m
    induction m with
    | zero => intro z hz; rwa [pow_zero, one_mul] at hz
    | succ m ih =>
      intro z hz
      rw [pow_succ', mul_assoc] at hz
      exact ih z (hh_mod_p _ hz)
  have hqInt_mod_p : ∀ z : D', algebraMap P D' (algebraMap S P (qInt p.val)) * z ∈
      Ideal.span {(p.val : D')} → z ∈ Ideal.span {(p.val : D')} := by
    obtain ⟨r, hr⟩ := qInt_sub_h_pow_mem_span_prime p
    have hq_eq : algebraMap P D' (algebraMap S P (qInt p.val)) =
        parameter D' ^ (p.val - 1) + (p.val : D') * algebraMap P D' (algebraMap S P r) := by
      rw [hr, map_add, map_add, map_pow, map_pow, map_mul, map_mul, map_natCast, map_natCast]
      rfl
    intro z hz
    rw [hq_eq, add_mul, mul_assoc] at hz
    have h1 : parameter D' ^ (p.val - 1) * z ∈ Ideal.span {(p.val : D')} := by
      have hpr : (p.val : D') * (algebraMap P D' (algebraMap S P r) * z) ∈
          Ideal.span {(p.val : D')} :=
        Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
      simpa only [add_sub_cancel_right] using Ideal.sub_mem _ hz hpr
    exact hhpow_mod_p (p.val - 1) z h1
  have hsep_p : ∀ z : D', (∀ n : ℕ, (p.val : D') ^ n ∣ z) → z = 0 := by
    intro z hz
    apply adicCompletion_separated (primeIdeal p V.D) (Submodule.fg_span (Set.toFinite _))
    intro n
    obtain ⟨w, rfl⟩ := hz n
    have hp_mem : (p.val : D') ∈ (primeIdeal p V.D).map (algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D)) := by
      change algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D) (p.val : V.D) ∈ _
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp_mem n)
  have hqInt_reg : IsRegular (algebraMap P D' (algebraMap S P (qInt p.val))) := by
    have hleft : IsLeftRegular (algebraMap P D' (algebraMap S P (qInt p.val))) := by
      change Function.Injective (algebraMap P D' (algebraMap S P (qInt p.val)) * ·)
      refine regular_of_mod_regular (p.val : D') (algebraMap P D' (algebraMap S P (qInt p.val)))
        hp_reg_D' hsep_p (Ideal.Quotient.mk (Ideal.span {(p.val : D')})) (Ideal.mk_ker) ?_
      intro x₁ x₂ hx
      obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      change Ideal.Quotient.mk _ (algebraMap P D' (algebraMap S P (qInt p.val))) *
          Ideal.Quotient.mk _ z₁ =
        Ideal.Quotient.mk _ (algebraMap P D' (algebraMap S P (qInt p.val))) *
          Ideal.Quotient.mk _ z₂ at hx
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hx
      exact Ideal.Quotient.eq.mpr (hqInt_mod_p (z₁ - z₂) hx)
    exact ⟨hleft, fun x y hxy => hleft (by simpa only [mul_comm] using hxy)⟩
  exact ⟨hp_reg_D', hh_mod_p, hqInt_mod_p, hqInt_reg⟩

private theorem ker_adicCompletion_two_gen_quot {A : Type*} [CommRing A] (a b : A)
    (k : ℕ) (hk : 1 ≤ k) (z : AdicCompletion (Ideal.span {b, a}) A)
    (hz : ∃ x : A, AdicCompletion.evalₐ (Ideal.span {b, a}) (2 * k) z = Ideal.Quotient.mk _ x ∧
      x ∈ Ideal.span {a} ⊔ Ideal.span {b ^ k}) :
    let I := Ideal.span {b, a}
    z ∈ Ideal.span {algebraMap A (AdicCompletion I A) a} ⊔
      Ideal.span {(algebraMap A (AdicCompletion I A) b) ^ k} := by
  intro I
  have hI_pow : ∀ n : ℕ, I ^ (2 * n) ≤ Ideal.span {b ^ n} ⊔ Ideal.span {a ^ n} := fun n => by
    have hsp : I = Ideal.span {b} ⊔ Ideal.span {a} := Ideal.span_insert _ _
    rw [hsp]
    refine (ideal_sup_pow_le_iSup _ _ (2 * n)).trans (iSup₂_le fun i hi => ?_)
    have hik : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : n ≤ i
    · rw [← Ideal.span_singleton_pow b n]
      exact (inf_le_left.trans (Ideal.pow_le_pow_right h)).trans le_sup_left
    · have h' : n ≤ 2 * n - i := by omega
      rw [← Ideal.span_singleton_pow a n]
      exact (inf_le_right.trans (Ideal.pow_le_pow_right h')).trans le_sup_right
  have hI_le : ∀ n : ℕ, Ideal.span {b ^ n} ⊔ Ideal.span {a ^ n} ≤ I ^ n := fun n => by
    refine sup_le ?_ ?_
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))) n
    · rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))) n
  choose a_seq ha_seq using fun n : ℕ =>
    Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (2 * (n + k)) z)
  have hstep : ∀ n : ℕ, ∃ r s : A,
      a_seq (n + 1) - a_seq n = b ^ (n + k) * r + a ^ (n + k) * s := by
    intro n
    have hfac := AdicCompletion.factor_evalₐTC (I := I) (m := 2 * (n + k))
      (n := 2 * (n + 1 + k)) (by omega) z
    rw [← ha_seq n, ← ha_seq (n + 1)] at hfac
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
      (Ideal.Quotient.mk _ (a_seq (n + 1))) = Ideal.Quotient.mk _ (a_seq n) at hfac
    rw [Ideal.Quotient.factor_mk] at hfac
    have hdiff : a_seq (n + 1) - a_seq n ∈ I ^ (2 * (n + k)) := Ideal.Quotient.eq.mp hfac
    obtain ⟨p', hp', q', hq', hpq⟩ := Submodule.mem_sup.mp (hI_pow (n + k) hdiff)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp'
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq'
    exact ⟨r, s, hpq.symm⟩
  choose r_seq s_seq hrs using hstep
  obtain ⟨x₀, hx₀_ev, hx₀_mem⟩ := hz
  have ha0_mem : a_seq 0 ∈ Ideal.span {a} ⊔ Ideal.span {b ^ k} := by
    have hdiff : a_seq 0 - x₀ ∈ I ^ (2 * k) := by
      have h0 := ha_seq 0
      rw [zero_add] at h0
      have h1 : Ideal.Quotient.mk (I ^ (2 * k)) (a_seq 0) = Ideal.Quotient.mk (I ^ (2 * k)) x₀ :=
        h0.trans hx₀_ev
      exact Ideal.Quotient.eq.mp h1
    have hsup : a_seq 0 - x₀ ∈ Ideal.span {a} ⊔ Ideal.span {b ^ k} := by
      have hle : Ideal.span {b ^ k} ⊔ Ideal.span {a ^ k} ≤ Ideal.span {a} ⊔ Ideal.span {b ^ k} :=
        sup_le le_sup_right (by
          rw [← Ideal.span_singleton_pow a k]
          exact (Ideal.pow_le_pow_right hk).trans (by rw [pow_one]; exact le_sup_left))
      exact hle (hI_pow k hdiff)
    simpa only [sub_add_cancel] using Ideal.add_mem _ hsup hx₀_mem
  obtain ⟨u₀', hu₀', v₀', hv₀', huv₀⟩ := Submodule.mem_sup.mp ha0_mem
  obtain ⟨u₀, rfl⟩ := Ideal.mem_span_singleton.mp hu₀'
  obtain ⟨v₀, rfl⟩ := Ideal.mem_span_singleton.mp hv₀'
  let uv : ℕ → A × A := Nat.rec (u₀, v₀) fun n p =>
    (p.1 + a ^ (n + k - 1) * s_seq n, p.2 + b ^ n * r_seq n)
  have huv_eq : ∀ n : ℕ, a * (uv n).1 + b ^ k * (uv n).2 = a_seq n := by
    intro n
    induction n with
    | zero => exact huv₀
    | succ n ih =>
      change a * ((uv n).1 + a ^ (n + k - 1) * s_seq n) +
          b ^ k * ((uv n).2 + b ^ n * r_seq n) = a_seq (n + 1)
      have hpa : a * a ^ (n + k - 1) = a ^ (n + k) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpb : b ^ k * b ^ n = b ^ (n + k) := by rw [← pow_add, Nat.add_comm]
      calc a * ((uv n).1 + a ^ (n + k - 1) * s_seq n) +
            b ^ k * ((uv n).2 + b ^ n * r_seq n)
          = (a * (uv n).1 + b ^ k * (uv n).2) +
              (b ^ k * b ^ n * r_seq n + a * a ^ (n + k - 1) * s_seq n) := by ring
        _ = a_seq n + (b ^ (n + k) * r_seq n + a ^ (n + k) * s_seq n) := by rw [ih, hpa, hpb]
        _ = a_seq n + (a_seq (n + 1) - a_seq n) := by rw [← hrs n]
        _ = a_seq (n + 1) := by ring
  have hu_cauchy : ∀ n : ℕ, (uv n).1 ≡ (uv (n + 1)).1 [SMOD (I ^ n • ⊤ : Submodule A A)] := by
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    change (uv n).1 - ((uv n).1 + a ^ (n + k - 1) * s_seq n) ∈ I ^ n
    have hdiff : (uv n).1 - ((uv n).1 + a ^ (n + k - 1) * s_seq n) =
        -(a ^ (n + k - 1) * s_seq n) := by ring
    rw [hdiff]
    refine neg_mem (hI_le n (Ideal.mem_sup_right ?_))
    rw [Ideal.mem_span_singleton]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n ≤ n + k - 1 by omega)
    exact ⟨a ^ d * s_seq n, by rw [hd, pow_add]; ring⟩
  have hv_cauchy : ∀ n : ℕ, (uv n).2 ≡ (uv (n + 1)).2 [SMOD (I ^ n • ⊤ : Submodule A A)] := by
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    change (uv n).2 - ((uv n).2 + b ^ n * r_seq n) ∈ I ^ n
    have hdiff : (uv n).2 - ((uv n).2 + b ^ n * r_seq n) = -(b ^ n * r_seq n) := by ring
    rw [hdiff]
    exact neg_mem (hI_le n (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨r_seq n, rfl⟩)))
  let u : AdicCompletion I A := AdicCompletion.mk I A
    (AdicCompletion.AdicCauchySequence.mk I A (fun n => (uv n).1) hu_cauchy)
  let v : AdicCompletion I A := AdicCompletion.mk I A
    (AdicCompletion.AdicCauchySequence.mk I A (fun n => (uv n).2) hv_cauchy)
  have hz_eq : z = algebraMap A (AdicCompletion I A) a * u +
      (algebraMap A (AdicCompletion I A) b) ^ k * v := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_add, map_mul, map_mul, map_pow, (AdicCompletion.evalₐ I n).commutes,
      (AdicCompletion.evalₐ I n).commutes]
    dsimp only [u, v]
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    have hfac := AdicCompletion.factor_evalₐTC (I := I) (m := n) (n := 2 * (n + k)) (by omega) z
    rw [← hfac, ← ha_seq n]
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
        (Ideal.Quotient.mk _ (a_seq n)) =
      Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (uv n).1 +
        Ideal.Quotient.mk _ b ^ k * Ideal.Quotient.mk _ (uv n).2
    rw [Ideal.Quotient.factor_mk, ← map_pow, ← map_mul, ← map_mul, ← map_add, huv_eq n]
  rw [hz_eq]
  exact Ideal.add_mem _
    (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨u, rfl⟩))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨v, rfl⟩))

private theorem specialEnvelope_ideal_eq_dpow_span (V : Setup P R) :
    V.toPresentation.specialEnvelope.object.ideal =
      Ideal.span {y : V.toPresentation.specialEnvelope.object | ∃ (m : ℕ) (s : V.indices), m ≠ 0 ∧
        y = V.toPresentation.specialEnvelope.object.dividedPowers.dpow m
          (algebraMap P V.toPresentation.C (V.x s))} := by
  classical
  let E := V.toPresentation.specialEnvelope
  let γ := E.object.dividedPowers
  let P₀ := trunc (CommAlgCat.of P P) 1
  let S_gen : Set E.object :=
    Set.range (fun s : V.indices => (algebraMap P V.toPresentation.C (V.x s) : E.object))
  have hS_sub : S_gen ⊆ (E.object.ideal : Set E.object) := by
    rintro _ ⟨s, rfl⟩
    have hxs : V.x s ∈ V.toPresentation.J := by
      rw [Presentation.J, ← V.generates]
      exact Ideal.subset_span (Set.mem_range_self s)
    exact E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hxs))
  let L := DividedPowers.SubDPIdeal.span γ S_gen
  have hL_eq : L.carrier = Ideal.span {y : E.object | ∃ (m : ℕ) (s : V.indices), m ≠ 0 ∧
      y = γ.dpow m (algebraMap P V.toPresentation.C (V.x s))} := by
    rw [DividedPowers.SubDPIdeal.span_carrier_eq_dpow_span γ hS_sub]
    congr 1
    ext y
    constructor
    · rintro ⟨m, hm, _, ⟨s, rfl⟩, rfl⟩
      exact ⟨m, s, hm, rfl⟩
    · rintro ⟨m, s, hm, rfl⟩
      exact ⟨m, hm, algebraMap P V.toPresentation.C (V.x s), ⟨s, rfl⟩, rfl⟩
  rw [← hL_eq]
  refine le_antisymm ?_ L.isSubideal
  let C_sub : DividedPowerRing.{u} :=
    DividedPowerRing.of E.object.carrier L.carrier L.toIsSubDPIdeal.dividedPowers
  have hcarries : Ideal.map E.algebraMap.toRingHom
      (Ideal.map (algebraMap P P₀) V.toPresentation.J) ≤ L.carrier := by
    have h1 : ∀ s : V.indices, E.algebraMap.toRingHom (algebraMap P P₀ (V.x s)) ∈ L.carrier := fun s => by
      rw [hL_eq]
      exact Ideal.subset_span ⟨1, s, one_ne_zero, (γ.dpow_one (hS_sub (Set.mem_range_self s))).symm⟩
    refine Ideal.map_le_iff_le_comap.mpr ?_
    change Ideal.map (algebraMap P P₀) V.toPresentation.J ≤
      Ideal.comap E.algebraMap.toRingHom L.carrier
    refine Ideal.map_le_iff_le_comap.mpr ?_
    have hle : Ideal.span (Set.range V.x) ≤
        Ideal.comap (algebraMap P P₀) (Ideal.comap E.algebraMap.toRingHom L.carrier) := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      exact h1 s
    intro x hx
    exact hle (V.generates.symm ▸ hx)
  have hbase : (Crystalline.botDPRing P₀).dividedPowers.IsDPMorphism C_sub.dividedPowers
      E.structureMap.toRingHom := by
    refine DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
    · intro x hx; exact (Set.notMem_empty x hx).elim
    · intro n x hx; exact (Set.notMem_empty x hx).elim
  let a := DividedPowers.DPMorphism.mk' hbase
  let t : Crystalline.IdealPair.HomOver
      (Crystalline.IdealPair.Hom.ofRingHom (RingHom.id (Crystalline.botDPRing P₀))
        ((Ideal.map_bot (f := RingHom.id (Crystalline.botDPRing P₀))).le.trans bot_le))
      (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom E.algebraMap.toRingHom hcarries,
      Crystalline.IdealPair.Hom.ext_toRingHom _ _ E.algebraMap_comp⟩
  let q := (E.homEquiv C_sub a).symm t
  have hq_comp : q.val.toRingHom.comp E.algebraMap.toRingHom = E.algebraMap.toRingHom := by
    have h := congrArg Subtype.val ((E.homEquiv C_sub a).apply_symm_apply t)
    rw [E.homEquiv_apply] at h
    exact congrArg Crystalline.IdealPair.Hom.toRingHom h
  let incl : DividedPowers.DPMorphism C_sub.dividedPowers γ :=
    DividedPowers.DPMorphism.mk' L.toIsSubDPIdeal.isDPMorphism
  let q_env : {f : DividedPowers.DPMorphism γ γ // f.comp E.structureMap = E.structureMap} :=
    ⟨incl.comp q.val, by
      ext x
      exact RingHom.congr_fun (congrArg DividedPowers.DPMorphism.toRingHom q.property) x⟩
  let id_env : {f : DividedPowers.DPMorphism γ γ // f.comp E.structureMap = E.structureMap} :=
    ⟨DividedPowers.DPMorphism.id γ, by ext x; rfl⟩
  have hq_eq_id : q.val.toRingHom = RingHom.id E.object.carrier := by
    have heq : q_env = id_env := (E.homEquiv E.object E.structureMap).injective (by
      apply Subtype.ext
      rw [E.homEquiv_apply, E.homEquiv_apply]
      apply Crystalline.IdealPair.Hom.ext_toRingHom
      change ((RingHom.id _).comp q.val.toRingHom).comp E.algebraMap.toRingHom =
        (RingHom.id _).comp E.algebraMap.toRingHom
      rw [RingHom.id_comp, RingHom.id_comp, hq_comp])
    exact congrArg (fun φ => φ.val.toRingHom) heq
  intro x hx
  have hx' : q.val.toRingHom x ∈ L.carrier :=
    q.val.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hx)
  rwa [hq_eq_id] at hx'

private def primeFactorGammaSeq (V : Setup P R) (p : Nat.Primes) [Fact p.val.Prime] :
    ℕ → V.indices → primeCompletion p (CommAlgCat.of P (V.E p))
  | 0, s => algebraMap P (primeCompletion p (CommAlgCat.of P (V.E p))) (V.x s)
  | r + 1, s =>
    let E := CommAlgCat.of P (V.E p)
    let D := primeCompletion p E
    letI := primeCompletionDelta p E
    QCrys.gamma p.val (algebraMap P D (algebraMap S P Polynomial.X)) (primeFactorGammaSeq V p r s)

private theorem primeFactor_gamma_seq_density (V : Setup P R) (p : Nat.Primes) [Fact p.val.Prime] :
    let E := CommAlgCat.of P (V.E p)
    let D := primeCompletion p E
    letI := primeCompletionDelta p E
    let q := algebraMap P D (algebraMap S P Polynomial.X)
    let K₀ : Ideal D :=
      Ideal.span ({parameter D} ∪ Set.range (fun rs : ℕ × V.indices => primeFactorGammaSeq V p rs.1 rs.2))
    IsRegular (QCrys.qInteger q p.val) ∧
      (∀ z : D, QCrys.qInteger q p.val * z ∈ Ideal.span {(p.val : D)} → z ∈ Ideal.span {(p.val : D)}) ∧
      DeltaRing.delta p.val q = 0 ∧
      K₀ ≤ QCrys.frobeniusPreimageIdeal p.val q ∧
      ∀ k : ℕ, RingHom.ker (V.primeFactorAug p) ≤ K₀ ⊔ Ideal.span {(p.val : D) ^ k} := by
  intro E D
  let _ : DeltaRing p.val D := primeCompletionDelta p E
  intro q K₀
  let D' := primeCompletion p V.D
  let e₁ : D ≃ₐ[P] primeCompletion p V.B := V.primeFactorEquiv p
  let e₂ : primeCompletion p V.B ≃ₐ[P] D' :=
    AlgEquiv.ofBijective _ (setup_B_to_D_primeCompletion_bijective V p)
  let eD : D ≃ₐ[P] D' := e₁.trans e₂
  have hqInt_eq : QCrys.qInteger q p.val = algebraMap P D (algebraMap S P (qInt p.val)) := by
    rw [QCrys.qInteger_eq_sum, qInt_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_pow]
  obtain ⟨hp_reg_D', _, hqInt_mod_p_D', hqInt_reg_D'⟩ := primeCompletion_D_reg_and_qInt_reg V p
  have hqInt_reg : IsRegular (QCrys.qInteger q p.val) := by
    rw [hqInt_eq]
    have hleft : IsLeftRegular (algebraMap P D (algebraMap S P (qInt p.val))) := by
      intro z₁ z₂ hz
      apply eD.injective
      apply hqInt_reg_D'.left
      have h1 := congrArg eD hz
      simpa only [map_mul, AlgEquiv.commutes] using h1
    exact ⟨hleft, fun x y hxy => hleft (by simpa only [mul_comm] using hxy)⟩
  have hp_reg_D : Function.Injective ((p.val : D) * ·) := by
    intro z₁ z₂ hz
    apply eD.injective
    apply hp_reg_D'
    have h1 := congrArg eD hz
    simpa only [map_mul, map_natCast] using h1
  have hqInt_mod_p : ∀ z : D, QCrys.qInteger q p.val * z ∈ Ideal.span {(p.val : D)} →
      z ∈ Ideal.span {(p.val : D)} := by
    intro z hz
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hz
    have h1 : algebraMap P D' (algebraMap S P (qInt p.val)) * eD z ∈ Ideal.span {(p.val : D')} := by
      refine Ideal.mem_span_singleton.mpr ⟨eD w, ?_⟩
      have h2 := congrArg eD hw
      rw [hqInt_eq, map_mul, map_mul, eD.commutes, map_natCast] at h2
      exact h2
    obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton.mp (hqInt_mod_p_D' (eD z) h1)
    refine Ideal.mem_span_singleton.mpr ⟨eD.symm u', eD.injective ?_⟩
    rw [map_mul, map_natCast, AlgEquiv.apply_symm_apply]
    exact hu'
  have hp_mod_qInt : ∀ z : D, (p.val : D) * z ∈ Ideal.span {QCrys.qInteger q p.val} →
      z ∈ Ideal.span {QCrys.qInteger q p.val} := by
    intro z hz
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hz
    have hv_mem : v ∈ Ideal.span {(p.val : D)} :=
      hqInt_mod_p v (Ideal.mem_span_singleton.mpr ⟨z, hv.symm⟩)
    obtain ⟨v₁, rfl⟩ := Ideal.mem_span_singleton.mp hv_mem
    refine Ideal.mem_span_singleton.mpr ⟨v₁, hp_reg_D ?_⟩
    change (p.val : D) * z = (p.val : D) * (QCrys.qInteger q p.val * v₁)
    rw [hv]; ring
  let _ : DeltaRing p.val (AdicCompletion (primeIdeal p E) E) :=
    DeltaRing.adicCompletion (I := primeIdeal p E) (Ideal.subset_span (Set.mem_insert _ _))
  have hδq : DeltaRing.delta p.val q = 0 := by
    let _ : DeltaRing p.val P := V.toAmbient.deltaRing p
    have hδP : DeltaRing.delta p.val (algebraMap S P Polynomial.X) = 0 := by
      apply (V.toAmbient.prime_regular p).left
      have hfr := DeltaRing.frobenius_apply (p := p.val) (algebraMap S P Polynomial.X)
      rw [V.toAmbient.frobenius_deltaRing p, V.adams_q p.val p.property.ne_zero] at hfr
      change (p.val : P) * DeltaRing.delta p.val (algebraMap S P Polynomial.X) = (p.val : P) * 0
      rw [mul_zero]
      linear_combination -hfr
    have hδE : DeltaRing.delta p.val (algebraMap P (V.E p) (algebraMap S P Polynomial.X)) = 0 := by
      rw [← (V.coeff_isDeltaMap p).map_delta, hδP, map_zero]
    exact (DeltaRing.delta_adicCompletion_algebraMap (I := primeIdeal p E)
      (Ideal.subset_span (Set.mem_insert _ _))
      (algebraMap P (V.E p) (algebraMap S P Polynomial.X))).trans (by rw [hδE, map_zero]; rfl)
  have hgamma_stable : ∀ y : D, y ∈ QCrys.frobeniusPreimageIdeal p.val q →
      QCrys.gamma p.val q y ∈ QCrys.frobeniusPreimageIdeal p.val q := by
    intro y hy
    rw [QCrys.mem_frobeniusPreimageIdeal, ← Ideal.mem_span_singleton]
    have hid := congrArg (DeltaRing.frobenius p.val D) (QCrys.pAnalog_mul_gamma hy)
    rw [map_mul, map_add, DeltaRing.frobenius_apply y, map_add, map_pow, map_mul, map_natCast] at hid
    have hpow_mem : ∀ x : D, x ∈ Ideal.span {QCrys.qInteger q p.val} →
        x ^ p.val ∈ Ideal.span {QCrys.qInteger q p.val} := fun x hx => by
      have hxp : x ^ p.val = x * x ^ (p.val - 1) := by
        calc x ^ p.val = x ^ ((p.val - 1) + 1) := by rw [Nat.sub_add_cancel p.property.pos]
          _ = x * x ^ (p.val - 1) := pow_succ' x (p.val - 1)
      rw [hxp]
      exact Ideal.mul_mem_right _ _ hx
    have hφqP_sub : DeltaRing.frobenius p.val D (QCrys.qInteger q p.val) - (p.val : D) ∈
        Ideal.span {QCrys.qInteger q p.val} := by
      rw [DeltaRing.frobenius_apply]
      have h1 : QCrys.qInteger q p.val ^ p.val +
          (p.val : D) * DeltaRing.delta p.val (QCrys.qInteger q p.val) - (p.val : D) =
          QCrys.qInteger q p.val ^ p.val +
            (p.val : D) * (DeltaRing.delta p.val (QCrys.qInteger q p.val) - 1) := by ring
      rw [h1]
      exact Ideal.add_mem _
        (hpow_mem _ (Ideal.mem_span_singleton_self _))
        (Ideal.mul_mem_left _ _ (QCrys.delta_pAnalog_sub_one_mem hδq))
    have hφy : DeltaRing.frobenius p.val D y ∈ Ideal.span {QCrys.qInteger q p.val} :=
      Ideal.mem_span_singleton.mpr (QCrys.mem_frobeniusPreimageIdeal.mp hy)
    have hφy_pow : DeltaRing.frobenius p.val D y ^ p.val ∈ Ideal.span {QCrys.qInteger q p.val} :=
      hpow_mem _ hφy
    have hp_mul : (p.val : D) * DeltaRing.frobenius p.val D (QCrys.gamma p.val q y) ∈
        Ideal.span {QCrys.qInteger q p.val} := by
      have heq : (p.val : D) * DeltaRing.frobenius p.val D (QCrys.gamma p.val q y) =
          DeltaRing.frobenius p.val D y ^ p.val -
            (DeltaRing.frobenius p.val D (QCrys.qInteger q p.val) - (p.val : D)) *
              (DeltaRing.frobenius p.val D (QCrys.gamma p.val q y) +
                DeltaRing.frobenius p.val D (DeltaRing.delta p.val y)) := by
        linear_combination hid
      rw [heq]
      exact Ideal.sub_mem _ hφy_pow (Ideal.mul_mem_right _ _ hφqP_sub)
    exact hp_mod_qInt _ hp_mul
  have hG_pre : ∀ (r : ℕ) (s : V.indices),
      primeFactorGammaSeq V p r s ∈ QCrys.frobeniusPreimageIdeal p.val q := by
    intro r
    induction r with
    | zero =>
      intro s
      rw [QCrys.mem_frobeniusPreimageIdeal]
      refine ⟨algebraMap E (AdicCompletion (primeIdeal p E) E) (V.generator p s), ?_⟩
      let _ : DeltaRing p.val P := V.toAmbient.deltaRing p
      have hE : algebraMap P (V.E p) (algebraMap S P (qInt p.val)) * V.generator p s =
          DeltaRing.frobenius p.val (V.E p) (algebraMap P (V.E p) (V.x s)) := by
        rw [V.mul_generator p s, ← V.toAmbient.frobenius_deltaRing p]
        exact (V.coeff_isDeltaMap p).map_frobenius (V.x s)
      have hD := congrArg (algebraMap E (AdicCompletion (primeIdeal p E) E)) hE
      rw [map_mul] at hD
      have hδ_alg : DeltaRing.IsDeltaMap p.val
          (algebraMap E (AdicCompletion (primeIdeal p E) E)) :=
        ⟨fun a => (DeltaRing.delta_adicCompletion_algebraMap (I := primeIdeal p E)
          (Ideal.subset_span (Set.mem_insert _ _)) a).symm⟩
      rw [hδ_alg.map_frobenius] at hD
      rw [hqInt_eq]
      exact hD.symm
    | succ r ih =>
      intro s
      exact hgamma_stable _ (ih s)
  have hK₀_pre : K₀ ≤ QCrys.frobeniusPreimageIdeal p.val q := by
    rw [Ideal.span_le]
    rintro x (rfl | ⟨⟨r, s⟩, rfl⟩)
    · have hpar_eq : parameter D = q - 1 := by
        simp only [parameter, q, h, map_sub, map_one]
      rw [hpar_eq]
      exact QCrys.sub_one_mem_frobeniusPreimageIdeal hδq
    · exact hG_pre r s
  -- Build π_∞ : D →+* Ĉ_p and prove density!
  let C := V.toPresentation.C
  let C_hat := AdicCompletion (Ideal.span {(p.val : C)}) C
  have hrho_le : primeIdeal p V.D ≤ (Ideal.span {(p.val : C)}).comap V.rho.toIntAlgHom := by
    rw [primeIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · change V.rho (p.val : V.D) ∈ Ideal.span {(p.val : C)}
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _
    · change V.rho (parameter V.D) ∈ Ideal.span {(p.val : C)}
      have h0 : V.rho (parameter V.D) = 0 := by
        rw [← RingHom.mem_ker, setup_rho_ker]
        exact Ideal.mem_span_singleton_self _
      rw [h0]
      exact Ideal.zero_mem _
  let ρ_hat : D' →+* C_hat := (AdicCompletion.mapₐ V.rho.toIntAlgHom hrho_le).toRingHom
  let π_inf : D →+* C_hat := ρ_hat.comp eD.toRingHom
  have hπ_par : π_inf (parameter D) = 0 := by
    have heD_par : eD (parameter D) = parameter D' := eD.commutes (algebraMap S P h)
    change ρ_hat (eD (parameter D)) = 0
    rw [heD_par]
    change AdicCompletion.mapₐ V.rho.toIntAlgHom hrho_le
      (AdicCompletion.of (primeIdeal p V.D) V.D (parameter V.D)) = 0
    rw [AdicCompletion.mapₐ_of]
    have h0 : V.rho (parameter V.D) = 0 := by
      rw [← RingHom.mem_ker, setup_rho_ker]
      exact Ideal.mem_span_singleton_self _
    change algebraMap C C_hat (V.rho (parameter V.D)) = 0
    rw [h0, map_zero]
  have hπ_q : π_inf q = 1 := by
    have hq_sub : q - 1 = parameter D := by simp only [parameter, q, h, map_sub, map_one]
    exact sub_eq_zero.mp (by rw [← map_one π_inf, ← map_sub, hq_sub, hπ_par])
  have hπ_qInt : π_inf (QCrys.qInteger q p.val) = (p.val : C_hat) := by
    rw [QCrys.qInteger_eq_sum, map_sum]
    simp only [map_pow, hπ_q, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hπ_P : ∀ a : P, π_inf (algebraMap P D a) = algebraMap C C_hat (algebraMap P C a) := by
    intro a
    have heD_a : eD (algebraMap P D a) = algebraMap P D' a := eD.commutes a
    change ρ_hat (eD (algebraMap P D a)) = _
    rw [heD_a]
    change AdicCompletion.mapₐ V.rho.toIntAlgHom hrho_le
      (AdicCompletion.of (primeIdeal p V.D) V.D (algebraMap P V.D a)) = _
    rw [AdicCompletion.mapₐ_of]
    have hrho_a : V.rho (algebraMap P V.D a) = algebraMap P C a := by
      obtain ⟨e, he⟩ := V.rho_factors
      rw [he, RingHom.comp_apply]
      exact e.commutes a
    exact congrArg (algebraMap C C_hat) hrho_a
  have hp_reg_Chat : Function.Injective ((p.val : C_hat) * ·) :=
    adicCompletion_principal_regular (p.val : C) (setup_prime_regular_C V p)
  let γC := V.toPresentation.specialEnvelope.object.dividedPowers
  have hdpow_pow : ∀ (x : V.toPresentation.specialEnvelope.object)
      (hx : x ∈ V.toPresentation.specialEnvelope.object.ideal) (m k : ℕ),
      (γC.dpow m x) ^ k =
        ((∏ j ∈ Finset.range k, Nat.choose ((j + 1) * m) m : ℕ) :
          V.toPresentation.specialEnvelope.object) * γC.dpow (k * m) x := by
    intro x hx m k
    induction k with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.prod_empty, Nat.cast_one, one_mul, zero_mul,
        γC.dpow_zero hx]
    | succ k ih =>
      rw [pow_succ, ih, Finset.prod_range_succ, Nat.cast_mul, mul_assoc,
        γC.mul_dpow hx, show k * m + m = (k + 1) * m by ring,
        show Nat.choose ((k + 1) * m) (k * m) = Nat.choose ((k + 1) * m) m by
          rw [← Nat.choose_symm (Nat.le_mul_of_pos_left m (Nat.succ_pos k)),
            show (k + 1) * m - m = k * m by rw [add_mul, one_mul, Nat.add_sub_cancel]]]
      ring
  have hG_image : ∀ (r : ℕ) (s : V.indices), ∃ u : ℕ, ¬ p.val ∣ u ∧
      π_inf (primeFactorGammaSeq V p r s) =
        (u : C_hat) * algebraMap C C_hat (γC.dpow (p.val ^ r) (algebraMap P C (V.x s))) := by
    intro r s
    have hxs_mem : (algebraMap P C (V.x s) : V.toPresentation.specialEnvelope.object) ∈
        V.toPresentation.specialEnvelope.object.ideal := by
      have hxs : V.x s ∈ V.toPresentation.J := by
        rw [Presentation.J, ← V.generates]
        exact Ideal.subset_span (Set.mem_range_self s)
      exact V.toPresentation.specialEnvelope.algebraMap.ideal_comp
        (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hxs))
    induction r with
    | zero =>
      refine ⟨1, p.property.not_dvd_one, ?_⟩
      rw [Nat.cast_one, one_mul, pow_zero, γC.dpow_one hxs_mem]
      exact hπ_P (V.x s)
    | succ r ih =>
      obtain ⟨u, hu_ndvd, hu_eq⟩ := ih
      obtain ⟨_, c, hc_eq, hc_ndvd⟩ := prime_pow_mult_product_valuation p r
      refine ⟨u ^ p.val * c, fun hd => ?_, ?_⟩
      · rcases p.property.dvd_mul.mp hd with h1 | h2
        · exact hu_ndvd (p.property.dvd_of_dvd_pow h1)
        · exact hc_ndvd h2
      · apply hp_reg_Chat
        have hrel := congrArg π_inf (QCrys.pAnalog_mul_gamma (hG_pre r s))
        rw [map_mul, map_add, hπ_qInt, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
          map_natCast] at hrel
        have hp_G : (p.val : C_hat) * π_inf (primeFactorGammaSeq V p (r + 1) s) =
            π_inf (primeFactorGammaSeq V p r s) ^ p.val := by
          change (p.val : C_hat) * (π_inf (primeFactorGammaSeq V p (r + 1) s) + _) = _ at hrel
          linear_combination hrel
        change (p.val : C_hat) * π_inf (primeFactorGammaSeq V p (r + 1) s) =
          (p.val : C_hat) * (((u ^ p.val * c : ℕ) : C_hat) *
            algebraMap C C_hat (γC.dpow (p.val ^ (r + 1)) (algebraMap P C (V.x s))))
        rw [hp_G, hu_eq, mul_pow]
        let ιC : V.toPresentation.specialEnvelope.object →+* C_hat := algebraMap C C_hat
        have hpow_c : (ιC (γC.dpow (p.val ^ r) (algebraMap P C (V.x s)))) ^ p.val =
            ((∏ j ∈ Finset.range p.val, Nat.choose ((j + 1) * p.val ^ r) (p.val ^ r) : ℕ) : C_hat) *
              ιC (γC.dpow (p.val ^ (r + 1)) (algebraMap P C (V.x s))) := by
          have h1 := hdpow_pow (algebraMap P C (V.x s)) hxs_mem (p.val ^ r) p.val
          rw [← pow_succ'] at h1
          calc (ιC (γC.dpow (p.val ^ r) (algebraMap P C (V.x s)))) ^ p.val
              = ιC ((γC.dpow (p.val ^ r) (algebraMap P C (V.x s))) ^ p.val) := (map_pow ιC _ _).symm
            _ = ιC (((∏ j ∈ Finset.range p.val, Nat.choose ((j + 1) * p.val ^ r) (p.val ^ r) : ℕ) :
                  V.toPresentation.specialEnvelope.object) *
                γC.dpow (p.val ^ (r + 1)) (algebraMap P C (V.x s))) := congrArg ιC h1
            _ = _ := by rw [map_mul, map_natCast]
        change (u : C_hat) ^ p.val * (ιC (γC.dpow (p.val ^ r) (algebraMap P C (V.x s)))) ^ p.val =
          (p.val : C_hat) * (((u ^ p.val * c : ℕ) : C_hat) *
            ιC (γC.dpow (p.val ^ (r + 1)) (algebraMap P C (V.x s))))
        rw [hpow_c, hc_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
        ring
  -- Factor V.primeFactorAug p through π_inf!
  let R₀ := R ⧸ level (algebraMap S R h) 1
  let T_aug := AdicCompletion (Ideal.span {(p.val : R₀)}) R₀
  have hspAug_le : Ideal.span {(p.val : C)} ≤
      (Ideal.span {(p.val : R₀)}).comap V.toPresentation.specialAug.toIntAlgHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change V.toPresentation.specialAug (p.val : C) ∈ Ideal.span {(p.val : R₀)}
    rw [map_natCast]
    exact Ideal.mem_span_singleton_self _
  let spAug_hat : C_hat →+* T_aug :=
    (AdicCompletion.mapₐ V.toPresentation.specialAug.toIntAlgHom hspAug_le).toRingHom
  have haug_fac : spAug_hat.comp π_inf = V.primeFactorAug p := by
    have hcompE : (spAug_hat.comp π_inf).comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) =
        (V.primeFactorAug p).comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) := by
      apply RingHom.ext
      intro y
      have he1 : e₁ (algebraMap E (AdicCompletion (primeIdeal p E) E) y) =
          algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (V.factorToB p y) :=
        AdicCompletion.mapₐ_of (V.factorToB p) _ y
      have he2 : e₂ (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (V.factorToB p y)) =
          algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D)
            (toCompletion V.B (V.factorToB p y)) :=
        AdicCompletion.mapₐ_of (toCompletion V.B) _ (V.factorToB p y)
      have hρ : ρ_hat (algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D)
          (toCompletion V.B (V.factorToB p y))) =
          algebraMap C C_hat (V.rho (toCompletion V.B (V.factorToB p y))) :=
        AdicCompletion.mapₐ_of V.rho.toIntAlgHom hrho_le _
      have hsp : spAug_hat (algebraMap C C_hat (V.rho (toCompletion V.B (V.factorToB p y)))) =
          algebraMap R₀ T_aug (V.augmentation (toCompletion V.B (V.factorToB p y))) :=
        AdicCompletion.mapₐ_of V.toPresentation.specialAug.toIntAlgHom hspAug_le _
      have hl : (spAug_hat.comp π_inf) (algebraMap E (AdicCompletion (primeIdeal p E) E) y) =
          algebraMap R₀ T_aug (V.augmentation (toCompletion V.B (V.factorToB p y))) := by
        change spAug_hat (ρ_hat (e₂ (e₁ (algebraMap E (AdicCompletion (primeIdeal p E) E) y)))) = _
        rw [he1, he2, hρ, hsp]
      have hr : (V.primeFactorAug p) (algebraMap E (AdicCompletion (primeIdeal p E) E) y) =
          algebraMap R₀ T_aug (V.augmentation (toCompletion V.B (V.factorToB p y))) := by
        change V.primeAugmentation p (e₁ (algebraMap E (AdicCompletion (primeIdeal p E) E) y)) = _
        rw [he1]
        exact (V.exists_primeAugmentation p).exists.choose_spec (V.factorToB p y)
      exact hl.trans hr.symm
    let J_T : Ideal T_aug := (Ideal.span {(p.val : R₀)}).map (algebraMap R₀ T_aug)
    refine adicCompletion_hom_ext (primeIdeal p E) (Submodule.fg_span (Set.toFinite _)) J_T
      (adicCompletion_separated (Ideal.span {(p.val : R₀)}) (Submodule.fg_span_singleton _))
      hcompE ?_
    refine Ideal.map_le_iff_le_comap.mpr ?_
    dsimp only [primeIdeal]
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · change spAug_hat (π_inf (p.val : D)) ∈ J_T
      rw [map_natCast, map_natCast]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    · change spAug_hat (π_inf (parameter D)) ∈ J_T
      rw [hπ_par, map_zero]
      exact Ideal.zero_mem _
  -- Now prove density for every k : ℕ!
  refine ⟨hqInt_reg, hqInt_mod_p, hδq, hK₀_pre, fun k => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
    exact le_top
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  let ev_C : C_hat →+* (C ⧸ Ideal.span {(p.val : C)} ^ k) :=
    (AdicCompletion.evalₐ (Ideal.span {(p.val : C)}) k).toRingHom
  let ψ : D →+* (C ⧸ Ideal.span {(p.val : C)} ^ k) := ev_C.comp π_inf
  have hunit_mod : ∀ u : ℕ, ¬ p.val ∣ u → IsUnit (u : C ⧸ Ideal.span {(p.val : C)} ^ k) := by
    intro u hu
    have hcop : IsCoprime (u : ℤ) ((p.val : ℤ) ^ k) := by
      have h1 : Nat.Coprime u (p.val ^ k) :=
        ((p.property.coprime_iff_not_dvd).mpr hu).symm.pow_right k
      exact_mod_cast h1.isCoprime
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_iff_exists_inv.mpr ⟨(a : C ⧸ Ideal.span {(p.val : C)} ^ k), ?_⟩
    have h1 := congrArg (Int.castRingHom (C ⧸ Ideal.span {(p.val : C)} ^ k)) hab
    simp only [map_add, map_mul, map_pow, map_natCast, map_one] at h1
    have hpk0 : ((p.val : C ⧸ Ideal.span {(p.val : C)} ^ k)) ^ k = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(p.val : C)} ^ k) (p.val : C) ^ k = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    rw [hpk0, mul_zero, add_zero] at h1
    simpa only [mul_comm, Int.coe_castRingHom] using h1
  let mkC : V.toPresentation.specialEnvelope.object →+* (C ⧸ Ideal.span {(p.val : C)} ^ k) :=
    Ideal.Quotient.mk (Ideal.span {(p.val : C)} ^ k)
  have hdpow_in_K₀ : ∀ (m : ℕ) (hm : m ≠ 0) (s : V.indices),
      mkC (γC.dpow m (algebraMap P C (V.x s))) ∈ K₀.map ψ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm s
      have hxs_mem : (algebraMap P C (V.x s) : V.toPresentation.specialEnvelope.object) ∈
          V.toPresentation.specialEnvelope.object.ideal := by
        have hxs : V.x s ∈ V.toPresentation.J := by
          rw [Presentation.J, ← V.generates]
          exact Ideal.subset_span (Set.mem_range_self s)
        exact V.toPresentation.specialEnvelope.algebraMap.ideal_comp
          (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hxs))
      let r := multiplicity p.val m
      have hfin : FiniteMultiplicity p.val m :=
        FiniteMultiplicity.of_prime_left p.property.prime hm
      have hdvd : p.val ^ r ∣ m := pow_multiplicity_dvd p.val m
      obtain ⟨d, hd⟩ := hdvd
      have hd_ndvd : ¬ p.val ∣ d := by
        intro hpd
        obtain ⟨d', rfl⟩ := hpd
        have hdvd' : p.val ^ (r + 1) ∣ m := ⟨d', by rw [hd, pow_succ]; ring⟩
        have hle := (hfin.pow_dvd_iff_le_multiplicity (k := r + 1)).mp hdvd'
        omega
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h
        · rw [mul_zero] at hd; exact (hm hd).elim
        · exact h
      have hpr_mem : mkC (γC.dpow (p.val ^ r) (algebraMap P C (V.x s))) ∈ K₀.map ψ := by
        obtain ⟨u, hu_ndvd, hu_eq⟩ := hG_image r s
        have hG_mem : ψ (primeFactorGammaSeq V p r s) ∈ K₀.map ψ :=
          Ideal.mem_map_of_mem ψ (Ideal.subset_span (Set.mem_union_right _ ⟨(r, s), rfl⟩))
        have hψG : ψ (primeFactorGammaSeq V p r s) =
            (u : C ⧸ Ideal.span {(p.val : C)} ^ k) *
              mkC (γC.dpow (p.val ^ r) (algebraMap P C (V.x s))) := by
          change ev_C (π_inf (primeFactorGammaSeq V p r s)) = _
          rw [hu_eq, map_mul, map_natCast]
          exact congrArg ((u : C ⧸ Ideal.span {(p.val : C)} ^ k) * ·)
            ((AdicCompletion.evalₐ (Ideal.span {(p.val : C)}) k).commutes _)
        rw [hψG] at hG_mem
        obtain ⟨v, hv⟩ := hunit_mod u hu_ndvd
        have hmul := Ideal.mul_mem_left (K₀.map ψ) (↑v⁻¹) hG_mem
        rw [← mul_assoc, ← hv, Units.inv_mul, one_mul] at hmul
        exact hmul
      by_cases hd1 : d = 1
      · rw [hd, hd1, mul_one]
        exact hpr_mem
      · have hd2 : 2 ≤ d := by omega
        have hm_sub_pos : 0 < m - p.val ^ r := by
          rw [hd]
          have h1 : p.val ^ r * 1 < p.val ^ r * d :=
            Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos p.property.pos r)
          rw [mul_one] at h1
          omega
        have hm_sub_lt : m - p.val ^ r < m := Nat.sub_lt (Nat.pos_of_ne_zero hm) (pow_pos p.property.pos r)
        have hsub_mem := ih (m - p.val ^ r) hm_sub_lt hm_sub_pos.ne' s
        have hmul_dp := γC.mul_dpow (m := p.val ^ r) (n := m - p.val ^ r) hxs_mem
        have hadd_eq : p.val ^ r + (m - p.val ^ r) = m :=
          Nat.add_sub_of_le (by rw [hd]; exact Nat.le_mul_of_pos_right _ hd_pos)
        rw [hadd_eq] at hmul_dp
        have hprod_mem : mkC
            ((Nat.choose m (p.val ^ r) : V.toPresentation.specialEnvelope.object) *
              γC.dpow m (algebraMap P C (V.x s))) ∈ K₀.map ψ := by
          rw [← hmul_dp, map_mul]
          exact Ideal.mul_mem_right _ _ hpr_mem
        rw [map_mul, map_natCast] at hprod_mem
        have hch_ndvd : ¬ p.val ∣ Nat.choose m (p.val ^ r) := by
          rw [hd]
          exact choose_prime_pow_mul_not_dvd p r d hd_ndvd
        obtain ⟨v, hv⟩ := hunit_mod (Nat.choose m (p.val ^ r)) hch_ndvd
        have hmul := Ideal.mul_mem_left (K₀.map ψ) (↑v⁻¹) hprod_mem
        rw [← mul_assoc, ← hv, Units.inv_mul, one_mul] at hmul
        exact hmul
  have hI_C_in_K₀ : ∀ c ∈ V.toPresentation.specialEnvelope.object.ideal,
      mkC c ∈ K₀.map ψ := by
    intro c hc
    rw [specialEnvelope_ideal_eq_dpow_span V] at hc
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Ideal.zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
      (fun r x _ hx => by
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hx) hc
    rintro _ ⟨m, s, hm, rfl⟩
    exact hdpow_in_K₀ m hm s
  intro x hx
  have hx_sp : spAug_hat (π_inf x) = 0 := by
    have h1 : (spAug_hat.comp π_inf) x = 0 := by rw [haug_fac]; exact hx
    exact h1
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (ev_C (π_inf x))
  have hsp_c : V.toPresentation.specialAug c ∈ Ideal.span {(p.val : R₀)} ^ k := by
    have hev := congrArg (AdicCompletion.evalₐ (Ideal.span {(p.val : R₀)}) k) hx_sp
    change AdicCompletion.evalₐ (Ideal.span {(p.val : R₀)}) k
        (AdicCompletion.mapₐ V.toPresentation.specialAug.toIntAlgHom hspAug_le (π_inf x)) =
      AdicCompletion.evalₐ (Ideal.span {(p.val : R₀)}) k 0 at hev
    rw [AdicCompletion.evalₐ_mapₐ, map_zero] at hev
    have hc' : AdicCompletion.evalₐ (Ideal.span {(p.val : C)}) k (π_inf x) =
        Ideal.Quotient.mk _ c := hc.symm
    rw [hc', Ideal.quotientMap_mk] at hev
    exact Ideal.Quotient.eq_zero_iff_mem.mp hev
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsp_c
  obtain ⟨r₀, hr₀⟩ := hsp_c
  have hsp_surj : Function.Surjective V.toPresentation.specialAug := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := V.onto r
    refine ⟨algebraMap P C a, ?_⟩
    have hspec := RingHom.congr_fun V.toPresentation.specialAug_spec.1 a
    change V.toPresentation.specialAug (algebraMap P C a) = Ideal.Quotient.mk _ (V.ε a) at hspec
    rw [hspec, ha]
  obtain ⟨c₁, hc₁⟩ := hsp_surj r₀
  let c' : V.toPresentation.specialEnvelope.object := c - (p.val : C) ^ k * c₁
  have hc'_mem : c' ∈ V.toPresentation.specialEnvelope.object.ideal := by
    rw [← Presentation.ker_specialAug]
    show V.toPresentation.specialAug c' = 0
    dsimp only [c']
    rw [map_sub, map_mul, map_pow, map_natCast, hc₁, hr₀, sub_self]
  have hc'_mk : mkC c' = ev_C (π_inf x) := by
    change Ideal.Quotient.mk (Ideal.span {(p.val : C)} ^ k) c' = ev_C (π_inf x)
    rw [← hc]
    apply Ideal.Quotient.eq.mpr
    dsimp only [c']
    have hdiff : (c : C) - (p.val : C) ^ k * c₁ - c = -((p.val : C) ^ k * c₁) := by ring
    rw [hdiff, Ideal.span_singleton_pow]
    exact neg_mem (Ideal.mem_span_singleton.mpr ⟨c₁, rfl⟩)
  have hψx_mem : ψ x ∈ K₀.map ψ := by
    change ev_C (π_inf x) ∈ K₀.map ψ
    rw [← hc'_mk]
    exact hI_C_in_K₀ c' hc'_mem
  have hψ_surj : Function.Surjective ψ := by
    intro z
    obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨d₀, hd₀⟩ : ∃ d₀ : V.D, V.rho d₀ = c₀ := by
      obtain ⟨e, he⟩ := V.rho_factors
      obtain ⟨q₀, hq₀⟩ := Ideal.Quotient.mk_surjective (e.symm c₀)
      refine ⟨q₀, ?_⟩
      rw [he, RingHom.comp_apply]
      change e (Ideal.Quotient.mk _ q₀) = c₀
      rw [hq₀, AlgEquiv.apply_symm_apply]
    let y' : D' := algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D) d₀
    refine ⟨eD.symm y', ?_⟩
    change ev_C (ρ_hat (eD (eD.symm y'))) = _
    rw [AlgEquiv.apply_symm_apply]
    change ev_C (AdicCompletion.mapₐ V.rho.toIntAlgHom hrho_le
      (AdicCompletion.of (primeIdeal p V.D) V.D d₀)) = _
    rw [AdicCompletion.mapₐ_of]
    change AdicCompletion.evalₐ (Ideal.span {(p.val : C)}) k (algebraMap C C_hat (V.rho d₀)) = _
    rw [(AdicCompletion.evalₐ (Ideal.span {(p.val : C)}) k).commutes, hd₀]
    rfl
  obtain ⟨y, hyK₀, hψy⟩ : ∃ y ∈ K₀, ψ y = ψ x := by
    rw [Ideal.mem_map_iff_of_surjective ψ hψ_surj] at hψx_mem
    exact hψx_mem
  have hdiff_ker : ψ (x - y) = 0 := by rw [map_sub, hψy, sub_self]
  -- Show x - y ∈ Ideal.span {parameter D} ⊔ Ideal.span {p ^ k} using ker_adicCompletion_two_gen_quot!
  let z' : AdicCompletion (primeIdeal p V.D) V.D := eD (x - y)
  have hz'_mem : z' ∈ Ideal.span {algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D) (parameter V.D)} ⊔
      Ideal.span {(algebraMap V.D (AdicCompletion (primeIdeal p V.D) V.D) (p.val : V.D)) ^ k} := by
    refine ker_adicCompletion_two_gen_quot (parameter V.D) (p.val : V.D) k hk1 z' ?_
    obtain ⟨d₀, hd₀⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (primeIdeal p V.D) (2 * k) z')
    refine ⟨d₀, hd₀.symm, ?_⟩
    have hfac := AdicCompletion.factor_evalₐTC (I := primeIdeal p V.D) (m := k) (n := 2 * k)
      (by omega) z'
    rw [← hd₀] at hfac
    have hev_k : AdicCompletion.evalₐ (primeIdeal p V.D) k z' =
        Ideal.Quotient.mk (primeIdeal p V.D ^ k) d₀ := by
      rw [← hfac]
      exact Ideal.Quotient.factor_mk _ d₀
    have hrho_d₀ : V.rho d₀ ∈ Ideal.span {(p.val : C)} ^ k := by
      have h1 : AdicCompletion.evalₐ (Ideal.span {(p.val : C)}) k (ρ_hat z') = 0 := hdiff_ker
      change AdicCompletion.evalₐ (Ideal.span {(p.val : C)}) k
          (AdicCompletion.mapₐ V.rho.toIntAlgHom hrho_le z') = 0 at h1
      rw [AdicCompletion.evalₐ_mapₐ, hev_k, Ideal.quotientMap_mk] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hrho_d₀
    obtain ⟨c₂, hc₂⟩ := hrho_d₀
    obtain ⟨d₂, hd₂⟩ : ∃ d₂ : V.D, V.rho d₂ = c₂ := by
      obtain ⟨e, he⟩ := V.rho_factors
      obtain ⟨q₀, hq₀⟩ := Ideal.Quotient.mk_surjective (e.symm c₂)
      refine ⟨q₀, ?_⟩
      rw [he, RingHom.comp_apply]
      change e (Ideal.Quotient.mk _ q₀) = c₂
      rw [hq₀, AlgEquiv.apply_symm_apply]
    have hker_d : d₀ - (p.val : V.D) ^ k * d₂ ∈ Ideal.span {parameter V.D} := by
      rw [← setup_rho_ker V, RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast, hd₂, hc₂,
        sub_self]
    have hd₀_eq : d₀ = (d₀ - (p.val : V.D) ^ k * d₂) + (p.val : V.D) ^ k * d₂ := by ring
    rw [hd₀_eq]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hker_d)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨d₂, rfl⟩))
  obtain ⟨u', hu', v', hv', huv'⟩ := Submodule.mem_sup.mp hz'_mem
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hu'
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hv'
  let uD' : D' := u
  let vD' : D' := v
  have hxy_eq : x - y = parameter D * eD.symm uD' + (p.val : D) ^ k * eD.symm vD' := by
    apply eD.injective
    have heD_par : eD (parameter D) = parameter D' := eD.commutes (algebraMap S P h)
    rw [map_add, map_mul, map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, heD_par]
    exact huv'.symm
  have hx_eq : x = (y + parameter D * eD.symm uD') + (p.val : D) ^ k * eD.symm vD' := by
    linear_combination hxy_eq
  rw [hx_eq]
  exact Ideal.add_mem _
    (Ideal.mem_sup_left (Ideal.add_mem _ hyK₀
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_union_left _ rfl)))))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨eD.symm vD', rfl⟩))

end PrimeQPDHelpers

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. For finite relatively regular equations the
augmentation ideal on the completed p-factor contains (h,J), admits q-divided
powers, and is closed. The q-integer [p] is regular on the completed p-factor. -/
theorem Setup.primeFactor_qPD (V : Setup P R) (p : Nat.Primes) (hfin : V.indices.Finite) :
    let E := CommAlgCat.of P (V.E p)
    let D := primeCompletion p E
    letI := primeCompletionDelta p E
    let q := algebraMap P D (algebraMap S P Polynomial.X)
    let K := RingHom.ker (V.primeFactorAug p)
    IsRegular (QCrys.qInteger q p.val) ∧ V.toPresentation.a.map (algebraMap P D) ≤ K ∧
      K ≤ QCrys.frobeniusPreimageIdeal p.val q ∧ (∀ x ∈ K, QCrys.gamma p.val q x ∈ K) ∧
      (⨅ n : ℕ, K ⊔ primeIdeal p D ^ n) = K := by
  let _ := hfin
  let E := CommAlgCat.of P (V.E p)
  let D := primeCompletion p E
  let _ : DeltaRing p.val D := primeCompletionDelta p E
  let q := algebraMap P D (algebraMap S P Polynomial.X)
  let K := RingHom.ker (V.primeFactorAug p)
  let R₀ := R ⧸ level (algebraMap S R h) 1
  let T_aug := AdicCompletion (Ideal.span {(p.val : R₀)}) R₀
  obtain ⟨hqreg, hqInt_mod_p, hδq, hK₀_pre, hdens⟩ := primeFactor_gamma_seq_density V p
  have haug_par : V.primeFactorAug p (parameter D) = 0 := by
    change V.primeAugmentation p (primeCompletionMap p (A := E) (A' := V.B) (V.factorToB p) (parameter D)) = 0
    have h1 : primeCompletionMap p (A := E) (A' := V.B) (V.factorToB p) (parameter D) =
        parameter (primeCompletion p V.B) :=
      (primeCompletionMap p (A := E) (A' := V.B) (V.factorToB p)).commutes (algebraMap S P h)
    rw [h1]
    have h2 := (V.exists_primeAugmentation p).exists.choose_spec (parameter V.B)
    change V.primeAugmentation p (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (parameter V.B)) = _ at h2
    change V.primeAugmentation p (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (parameter V.B)) = 0
    rw [h2]
    have hpar : toCompletion V.B (parameter V.B) = parameter V.D :=
      (toCompletion V.B).commutes (algebraMap S P h)
    have hrho0 : V.rho (parameter V.D) = 0 := by
      rw [← RingHom.mem_ker, setup_rho_ker]
      exact Ideal.mem_span_singleton_self _
    change algebraMap R₀ T_aug (V.toPresentation.specialAug (V.rho (toCompletion V.B (parameter V.B)))) = 0
    rw [hpar, hrho0, map_zero, map_zero]
  have ha_le_K : V.toPresentation.a.map (algebraMap P D) ≤ K := by
    rw [Ideal.map_le_iff_le_comap, Presentation.a]
    refine sup_le ?_ ?_
    · intro x hx
      change V.primeFactorAug p (algebraMap P D x) = 0
      change V.primeAugmentation p (primeCompletionMap p (A := E) (A' := V.B) (V.factorToB p) (algebraMap P D x)) = 0
      rw [(primeCompletionMap p (A := E) (A' := V.B) (V.factorToB p)).commutes x]
      have h2 := (V.exists_primeAugmentation p).exists.choose_spec (algebraMap P V.B x)
      change V.primeAugmentation p (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (algebraMap P V.B x)) = _ at h2
      change V.primeAugmentation p (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) (algebraMap P V.B x)) = 0
      rw [h2]
      have hBD : toCompletion V.B (algebraMap P V.B x) = algebraMap P V.D x :=
        (toCompletion V.B).commutes x
      have hrho_x : V.rho (algebraMap P V.D x) = algebraMap P V.toPresentation.C x := by
        obtain ⟨e, he⟩ := V.rho_factors
        rw [he, RingHom.comp_apply]
        exact e.commutes x
      have hsp_x := RingHom.congr_fun V.toPresentation.specialAug_spec.1 x
      change V.toPresentation.specialAug (algebraMap P V.toPresentation.C x) =
        Ideal.Quotient.mk _ (V.ε x) at hsp_x
      change algebraMap R₀ T_aug (V.toPresentation.specialAug (V.rho (toCompletion V.B (algebraMap P V.B x)))) = 0
      have hx0 : V.ε x = 0 := hx
      rw [hBD, hrho_x, hsp_x, hx0, map_zero, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact haug_par
  have hK_closed : (⨅ n : ℕ, K ⊔ primeIdeal p D ^ n) = K := by
    refine le_antisymm ?_ (le_iInf fun _ => le_sup_left)
    intro x hx
    rw [Ideal.mem_iInf] at hx
    change V.primeFactorAug p x = 0
    apply adicCompletion_separated (Ideal.span {(p.val : R₀)}) (Submodule.fg_span_singleton _)
    intro n
    have hxn := hx n
    have hmap := Ideal.mem_map_of_mem (V.primeFactorAug p) hxn
    rw [Ideal.map_sup, Ideal.map_pow] at hmap
    have hK0 : K.map (V.primeFactorAug p) = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, Ideal.mem_bot]
      exact hy
    rw [hK0, bot_sup_eq] at hmap
    have hpi_le : (primeIdeal p D).map (V.primeFactorAug p) ≤
        (Ideal.span {(p.val : R₀)}).map (algebraMap R₀ T_aug) := by
      rw [Ideal.map_le_iff_le_comap, primeIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      · rw [SetLike.mem_coe, Ideal.mem_comap, haug_par]
        exact Ideal.zero_mem _
    exact Ideal.pow_right_mono hpi_le n hmap
  have hqInt_closed : ∀ z : D,
      (∀ n : ℕ, z ∈ Ideal.span {QCrys.qInteger q p.val} ⊔ Ideal.span {(p.val : D) ^ n}) →
        z ∈ Ideal.span {QCrys.qInteger q p.val} := by
    intro z hz
    have hqInt_mod_pow : ∀ (n : ℕ) (w : D),
        QCrys.qInteger q p.val * w ∈ Ideal.span {(p.val : D) ^ n} →
          w ∈ Ideal.span {(p.val : D) ^ n} := by
      intro n
      induction n with
      | zero =>
        intro w _
        rw [pow_zero, Ideal.span_singleton_one]
        exact Submodule.mem_top
      | succ n ih =>
        intro w hw
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hw
        have hw1 : w ∈ Ideal.span {(p.val : D)} :=
          hqInt_mod_p w (Ideal.mem_span_singleton.mpr ⟨(p.val : D) ^ n * u, by rw [hu, pow_succ']; ring⟩)
        obtain ⟨w₁, rfl⟩ := Ideal.mem_span_singleton.mp hw1
        have hqw₁ : QCrys.qInteger q p.val * w₁ ∈ Ideal.span {(p.val : D) ^ n} := by
          refine Ideal.mem_span_singleton.mpr ⟨u, ?_⟩
          -- use regularity of p on D (follows from regularity on D' or just transport via primeCompletion_D)
          have hp_reg : Function.Injective ((p.val : D) * ·) := by
            let eD := (V.primeFactorEquiv p).trans
              (AlgEquiv.ofBijective _ (setup_B_to_D_primeCompletion_bijective V p))
            intro x₁ x₂ h
            apply eD.injective
            exact (primeCompletion_D_reg_and_qInt_reg V p).1 (by
              have h' := congrArg eD h
              simpa only [map_mul, map_natCast] using h')
          apply hp_reg
          change (p.val : D) * (QCrys.qInteger q p.val * w₁) = (p.val : D) * ((p.val : D) ^ n * u)
          rw [pow_succ'] at hu
          linear_combination hu
        obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (ih w₁ hqw₁)
        exact Ideal.mem_span_singleton.mpr ⟨v, by rw [hv, pow_succ']; ring⟩
    have hrep : ∀ n : ℕ, ∃ a b : D, z = QCrys.qInteger q p.val * a + (p.val : D) ^ n * b := by
      intro n
      obtain ⟨a', ha', b', hb', hab⟩ := Submodule.mem_sup.mp (hz n)
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp ha'
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hb'
      exact ⟨a, b, hab.symm⟩
    choose a b hab using hrep
    have hD_comp : IsAdicComplete (primeIdeal p D) D := by
      have h1 : IsAdicComplete (primeIdeal p E) (AdicCompletion (primeIdeal p E) E) :=
        AdicCompletion.isAdicComplete (Submodule.fg_span (Set.toFinite _))
      have h2 : IsAdicComplete
          ((primeIdeal p E).map (algebraMap E (AdicCompletion (primeIdeal p E) E)))
          (AdicCompletion (primeIdeal p E) E) :=
        (IsAdicComplete.map_algebraMap_iff (primeIdeal p E)
          (AdicCompletion (primeIdeal p E) E)).mpr h1
      have hmap : (primeIdeal p E).map (algebraMap E (AdicCompletion (primeIdeal p E) E)) =
          (primeIdeal p D : Ideal (AdicCompletion (primeIdeal p E) E)) := by
        let f := algebraMap E (AdicCompletion (primeIdeal p E) E)
        show (Ideal.span {(p.val : E), parameter E}).map f =
          Ideal.span {(p.val : AdicCompletion (primeIdeal p E) E), parameter D}
        rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
        rfl
      exact hmap ▸ h2
    have ha_cauchy : ∀ {m n : ℕ}, m ≤ n →
        a m ≡ a n [SMOD (primeIdeal p D ^ m • ⊤ : Submodule D D)] := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hmul : QCrys.qInteger q p.val * (a m - a n) ∈ Ideal.span {(p.val : D) ^ m} := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        refine Ideal.mem_span_singleton.mpr ⟨(p.val : D) ^ d * b (m + d) - b m, ?_⟩
        have h1 := hab m
        have h2 := hab (m + d)
        rw [pow_add] at h2
        linear_combination h2 - h1
      have hmem := hqInt_mod_pow m (a m - a n) hmul
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
      rw [hu]
      exact Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) m)
    obtain ⟨aLim, haLim⟩ := IsPrecomplete.prec (I := primeIdeal p D) (M := D)
      hD_comp.toIsPrecomplete ha_cauchy
    refine Ideal.mem_span_singleton.mpr ⟨aLim, ?_⟩
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := primeIdeal p D) (M := D)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 : a n - aLim ∈ primeIdeal p D ^ n := by
      have hn := haLim n
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn
    have heq : z - QCrys.qInteger q p.val * aLim =
        QCrys.qInteger q p.val * (a n - aLim) + (p.val : D) ^ n * b n := by
      linear_combination hab n
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n))
  have hK_pre : K ≤ QCrys.frobeniusPreimageIdeal p.val q := by
    intro x hx
    rw [QCrys.mem_frobeniusPreimageIdeal, ← Ideal.mem_span_singleton]
    refine hqInt_closed (DeltaRing.frobenius p.val D x) fun n => ?_
    obtain ⟨y, hyK₀, z, hz, hyz⟩ := Submodule.mem_sup.mp (hdens n hx)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hφ := congrArg (DeltaRing.frobenius p.val D) hyz
    rw [map_add, map_mul, map_pow, map_natCast] at hφ
    rw [← hφ]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (QCrys.mem_frobeniusPreimageIdeal.mp (hK₀_pre hyK₀))))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨DeltaRing.frobenius p.val D w, rfl⟩))
  have hK_gamma : ∀ x ∈ K, QCrys.gamma p.val q x ∈ K := by
    intro x hx
    change V.primeFactorAug p (QCrys.gamma p.val q x) = 0
    have hp_reg_T : Function.Injective ((p.val : T_aug) * ·) :=
      adicCompletion_principal_regular (p.val : R₀) (prime_regular_special_target V.toPresentation p)
    apply hp_reg_T
    have hrel := congrArg (V.primeFactorAug p) (QCrys.pAnalog_mul_gamma (hK_pre hx))
    have haug_q : V.primeFactorAug p q = 1 := by
      have hq_sub : q - 1 = parameter D := by simp only [parameter, q, h, map_sub, map_one]
      exact sub_eq_zero.mp (by rw [← map_one (V.primeFactorAug p), ← map_sub, hq_sub, haug_par])
    have haug_qInt : V.primeFactorAug p (QCrys.qInteger q p.val) = (p.val : T_aug) := by
      rw [QCrys.qInteger_eq_sum, map_sum]
      simp only [map_pow, haug_q, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [map_mul, map_add, haug_qInt, DeltaRing.frobenius_apply x, map_add, map_pow, map_mul,
      map_natCast, hx, zero_pow p.property.ne_zero, zero_add] at hrel
    change (p.val : T_aug) * V.primeFactorAug p (QCrys.gamma p.val q x) = (p.val : T_aug) * 0
    rw [mul_zero]
    linear_combination hrel
  exact ⟨hqreg, ha_le_K, hK_pre, hK_gamma, hK_closed⟩

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The completed q-PD adjunction of Bhatt–Scholze,
Lemma 16.10(1). A δ-map from the completed ambient algebra taking (h,J) into a
closed q-PD ideal extends uniquely across the completed p-factor as a map of pairs.
The base is the (p,h)-adic completion of ℤ[q], with base ideal (h). -/
theorem Setup.primeFactor_universal (V : Setup P R) (p : Nat.Primes) (hfin : V.indices.Finite)
    (T : Type*) [CommRing T] [DeltaRing p.val T] (K : Ideal T)
    (a : primeCompletion p (CommAlgCat.of P P) →+* T)
    (hδ : letI := V.toAmbient.deltaRing p
          letI := primeCompletionDelta p (CommAlgCat.of P P)
          DeltaRing.IsDeltaMap p.val a) :
    let completedP := primeCompletion p (CommAlgCat.of P P)
    let coeff := a.comp (algebraMap P completedP)
    let q := coeff (algebraMap S P Polynomial.X)
    let I := Ideal.span {(p.val : T), coeff (algebraMap S P h)}
    let E := CommAlgCat.of P (V.E p)
    let D := primeCompletion p E
    letI := primeCompletionDelta p E
    IsAdicComplete I T → (⨅ n : ℕ, K ⊔ I ^ n) = K →
      IsRegular (QCrys.qInteger q p.val) → K ≤ QCrys.frobeniusPreimageIdeal p.val q →
      (∀ x ∈ K, QCrys.gamma p.val q x ∈ K) → V.toPresentation.a ≤ K.comap coeff →
      ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧
        g.comp (primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)).toRingHom = a ∧
        RingHom.ker (V.primeFactorAug p) ≤ K.comap g := by
  let _ := hfin
  intro completedP coeff q I E D hcomp hKclosed hqreg hKpre hKγ haK
  let _ : DeltaRing p.val P := V.toAmbient.deltaRing p
  let _ : DeltaRing p.val completedP := primeCompletionDelta p (CommAlgCat.of P P)
  let _ : DeltaRing p.val D := primeCompletionDelta p E
  let _ : DeltaRing p.val (AdicCompletion (primeIdeal p (CommAlgCat.of P P)) P) :=
    DeltaRing.adicCompletion (I := primeIdeal p (CommAlgCat.of P P))
      (Ideal.subset_span (Set.mem_insert _ _))
  let _ : DeltaRing p.val (AdicCompletion (primeIdeal p E) E) :=
    DeltaRing.adicCompletion (I := primeIdeal p E) (Ideal.subset_span (Set.mem_insert _ _))
  let _ : Algebra P T := coeff.toAlgebra
  have hδ_coeff : DeltaRing.IsDeltaMap p.val (algebraMap P T) := by
    refine ⟨fun x => ?_⟩
    change a (algebraMap P (AdicCompletion (primeIdeal p (CommAlgCat.of P P)) P)
        (DeltaRing.delta p.val x)) =
      DeltaRing.delta p.val
        (a (algebraMap P (AdicCompletion (primeIdeal p (CommAlgCat.of P P)) P) x))
    rw [← DeltaRing.delta_adicCompletion_algebraMap (I := primeIdeal p (CommAlgCat.of P P))
      (Ideal.subset_span (Set.mem_insert _ _)) x]
    exact hδ.map_delta _
  have hcoeff_x_K : ∀ s : V.indices, coeff (V.x s) ∈ K := fun s => by
    have hxs : V.x s ∈ V.toPresentation.J := by
      rw [Presentation.J, ← V.generates]
      exact Ideal.subset_span (Set.mem_range_self s)
    exact haK (Ideal.mem_sup_left hxs)
  let u : V.indices → T := fun s =>
    QCrys.gamma p.val q (coeff (V.x s)) + DeltaRing.delta p.val (coeff (V.x s))
  have hqInt_T : coeff (algebraMap S P (qInt p.val)) = QCrys.qInteger q p.val := by
    rw [QCrys.qInteger_eq_sum, qInt_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_pow]
  have hu : ∀ s : V.indices,
      algebraMap P T (algebraMap S P (qInt p.val)) * u s =
        algebraMap P T (V.lambda.adams p.val (V.x s)) := fun s => by
    change coeff (algebraMap S P (qInt p.val)) * u s = coeff (V.lambda.adams p.val (V.x s))
    rw [hqInt_T, QCrys.pAnalog_mul_gamma (hKpre (hcoeff_x_K s)),
      ← V.toAmbient.frobenius_deltaRing p]
    exact (hδ_coeff.map_frobenius (V.x s)).symm
  obtain ⟨g₀, ⟨hg₀_δ, hg₀_gen⟩, hg₀_uniq⟩ := V.existsUnique_deltaLift p T hδ_coeff u hu
  have hg₀_I : primeIdeal p E ≤ I.comap g₀.toRingHom.toIntAlgHom := by
    rw [primeIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · change g₀ (p.val : E) ∈ I
      rw [map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · change g₀ (algebraMap P E (algebraMap S P h)) ∈ I
      rw [g₀.commutes]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let g_hat : D →+* AdicCompletion I T := (AdicCompletion.mapₐ g₀.toRingHom.toIntAlgHom hg₀_I).toRingHom
  let eT : T ≃+* AdicCompletion I T :=
    RingEquiv.ofBijective (algebraMap T (AdicCompletion I T)) (AdicCompletion.of_bijective_iff.mpr hcomp)
  let g : D →+* T := eT.symm.toRingHom.comp g_hat
  have hg_alg : g.comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) = g₀.toRingHom := by
    apply RingHom.ext
    intro x
    change eT.symm (AdicCompletion.mapₐ g₀.toRingHom.toIntAlgHom hg₀_I
      (AdicCompletion.of (primeIdeal p E) E x)) = g₀ x
    rw [AdicCompletion.mapₐ_of]
    exact eT.symm_apply_apply (g₀ x)
  have hsep_T : ∀ y : T, (∀ n : ℕ, y ∈ I ^ n) → y = 0 := fun y hy => by
    have _ := hcomp
    apply IsHausdorff.haus' (I := I) (M := T)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    exact hy n
  -- g is a δ_p-map using DeltaRing.eq_adicCompletion!
  have hg_δ : DeltaRing.IsDeltaMap p.val g := by
    let hpT : (p.val : T) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
    let dT : DeltaRing p.val (AdicCompletion I T) :=
      { delta := fun z => eT (DeltaRing.delta p.val (eT.symm z))
        delta_zero := by rw [map_zero, DeltaRing.delta_zero, map_zero]
        delta_one := by rw [map_one, DeltaRing.delta_one, map_zero]
        delta_add := fun x y => by
          rw [map_add, DeltaRing.delta_add, map_add, map_add,
            DeltaRing.map_addCorrection eT, RingEquiv.apply_symm_apply,
            RingEquiv.apply_symm_apply]
        delta_mul := fun x y => by
          rw [map_mul, DeltaRing.delta_mul, map_add, map_add, map_mul, map_mul, map_mul,
            map_mul, map_pow, map_pow, map_natCast, RingEquiv.apply_symm_apply,
            RingEquiv.apply_symm_apply] }
    have hdT_eq : dT = DeltaRing.adicCompletion hpT :=
      DeltaRing.eq_adicCompletion (Submodule.fg_span (Set.toFinite _)) hpT dT fun t => by
        change eT (DeltaRing.delta p.val (eT.symm (eT t))) = eT (DeltaRing.delta p.val t)
        rw [RingEquiv.symm_apply_apply]
    let _ : DeltaRing p.val (AdicCompletion I T) := DeltaRing.adicCompletion hpT
    have hg_hat_δ : DeltaRing.IsDeltaMap p.val g_hat :=
      isDeltaMap_adicCompletion_mapₐ (Ideal.subset_span (Set.mem_insert _ _)) hpT
        g₀.toRingHom.toIntAlgHom hg₀_I hg₀_δ
    refine ⟨fun x => ?_⟩
    apply eT.injective
    calc eT (g (DeltaRing.delta p.val x))
        = g_hat (DeltaRing.delta p.val x) := eT.apply_symm_apply _
      _ = (DeltaRing.adicCompletion hpT).delta (g_hat x) := hg_hat_δ.map_delta x
      _ = dT.delta (g_hat x) :=
          congrArg (fun d : DeltaRing p.val (AdicCompletion I T) => d.delta (g_hat x)) hdT_eq.symm
      _ = eT (DeltaRing.delta p.val (g x)) := rfl
  -- g ∘ primeCompletionMap = a!
  have hg_comp : g.comp (primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)).toRingHom = a := by
    let P₀ := CommAlgCat.of P P
    let lhsA : AdicCompletion (primeIdeal p P₀) P₀ →+* T :=
      g.comp (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).toRingHom
    let rhsA : AdicCompletion (primeIdeal p P₀) P₀ →+* T := a
    have hcompP : lhsA.comp (algebraMap P₀ (AdicCompletion (primeIdeal p P₀) P₀)) =
        rhsA.comp (algebraMap P₀ (AdicCompletion (primeIdeal p P₀) P₀)) := by
      apply RingHom.ext
      intro x
      change g (AdicCompletion.mapₐ (Algebra.ofId P E) _ (AdicCompletion.of _ P x)) = coeff x
      rw [AdicCompletion.mapₐ_of]
      change (g.comp (algebraMap E (AdicCompletion (primeIdeal p E) E))) (algebraMap P E x) = coeff x
      rw [hg_alg]
      exact g₀.commutes x
    show lhsA = rhsA
    refine adicCompletion_hom_ext (primeIdeal p P₀)
      (Submodule.fg_span (Set.toFinite _)) I hsep_T hcompP ?_
    rw [hcompP]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    change Ideal.span {(p.val : P), algebraMap S P h} ≤ Ideal.comap coeff I
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · change coeff (p.val : P) ∈ I
      rw [map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  -- ker (V.primeFactorAug p) ≤ K.comap g using primeFactor_gamma_seq_density!
  have hg_ker : RingHom.ker (V.primeFactorAug p) ≤ K.comap g := by
    obtain ⟨_, _, _, hK₀_pre, hdens⟩ := primeFactor_gamma_seq_density V p
    have hg_P : ∀ x : P, g (algebraMap P D x) = coeff x := fun x => by
      have h1 : algebraMap P D x =
          primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)
            (algebraMap P completedP x) :=
        ((primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)).commutes x).symm
      rw [h1]
      exact RingHom.congr_fun hg_comp (algebraMap P completedP x)
    have hg_q : g (algebraMap P D (algebraMap S P Polynomial.X)) = q := hg_P _
    have hg_G : ∀ (r : ℕ) (s : V.indices), g (primeFactorGammaSeq V p r s) ∈ K := by
      intro r s
      induction r with
      | zero =>
        change g (algebraMap P D (V.x s)) ∈ K
        rw [hg_P]
        exact hcoeff_x_K s
      | succ r ih =>
        have hGr_pre : primeFactorGammaSeq V p r s ∈
            QCrys.frobeniusPreimageIdeal p.val (algebraMap P D (algebraMap S P Polynomial.X)) :=
          hK₀_pre (Ideal.subset_span (Set.mem_union_right _ ⟨(r, s), rfl⟩))
        have hrel := congrArg g (QCrys.pAnalog_mul_gamma hGr_pre)
        rw [map_mul, map_add, hg_δ.map_delta, hg_δ.map_frobenius] at hrel
        have hqInt_g : g (QCrys.qInteger (algebraMap P D (algebraMap S P Polynomial.X)) p.val) =
            QCrys.qInteger q p.val := by
          rw [QCrys.qInteger_eq_sum, QCrys.qInteger_eq_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_pow, hg_q]
        rw [hqInt_g] at hrel
        have hT := QCrys.pAnalog_mul_gamma (hKpre ih)
        have hsum_eq : g (primeFactorGammaSeq V p (r + 1) s) +
            DeltaRing.delta p.val (g (primeFactorGammaSeq V p r s)) =
            QCrys.gamma p.val q (g (primeFactorGammaSeq V p r s)) +
            DeltaRing.delta p.val (g (primeFactorGammaSeq V p r s)) :=
          hqreg.left (hrel.trans hT.symm)
        have heq : g (primeFactorGammaSeq V p (r + 1) s) =
            QCrys.gamma p.val q (g (primeFactorGammaSeq V p r s)) :=
          add_right_cancel hsum_eq
        rw [heq]
        exact hKγ _ ih
    have hK₀_le : Ideal.span ({parameter D} ∪
        Set.range (fun rs : ℕ × V.indices => primeFactorGammaSeq V p rs.1 rs.2)) ≤ K.comap g := by
      rw [Ideal.span_le]
      rintro z (rfl | ⟨⟨r, s⟩, rfl⟩)
      · change g (algebraMap P D (algebraMap S P h)) ∈ K
        rw [hg_P]
        exact haK (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      · exact hg_G r s
    intro x hx
    change g x ∈ K
    rw [← hKclosed, Ideal.mem_iInf]
    intro n
    obtain ⟨y, hyK₀, z, hz, hyz⟩ := Submodule.mem_sup.mp (hdens n hx)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hgx := congrArg g hyz
    rw [map_add, map_mul, map_pow, map_natCast] at hgx
    rw [← hgx]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (hK₀_le hyK₀))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n)))
  -- Uniqueness of g!
  refine ⟨g, ⟨hg_δ, hg_comp, hg_ker⟩, fun g' ⟨hg'_δ, hg'_comp, _⟩ => ?_⟩
  have hg'_P : ∀ x : P, g' (algebraMap P D x) = coeff x := fun x => by
    have h1 : algebraMap P D x =
        primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)
          (algebraMap P completedP x) :=
      ((primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)).commutes x).symm
    rw [h1]
    exact RingHom.congr_fun hg'_comp (algebraMap P completedP x)
  let g'₀ : V.E p →ₐ[P] T :=
    { g'.comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) with
      commutes' := fun x => hg'_P x }
  have hg'₀_δ : DeltaRing.IsDeltaMap p.val g'₀.toRingHom := by
    refine ⟨fun x => ?_⟩
    change g' (algebraMap E (AdicCompletion (primeIdeal p E) E) (DeltaRing.delta p.val x)) = _
    rw [← DeltaRing.delta_adicCompletion_algebraMap (I := primeIdeal p E)
      (Ideal.subset_span (Set.mem_insert _ _)) x]
    exact hg'_δ.map_delta _
  have hg'₀_gen : ∀ s : V.indices, g'₀ (V.generator p s) = u s := fun s => by
    apply hqreg.left
    have hmul := congrArg g'₀ (V.mul_generator p s)
    rw [map_mul, g'₀.commutes, g'₀.commutes] at hmul
    have h1 : coeff (algebraMap S P (qInt p.val)) * g'₀ (V.generator p s) =
        coeff (V.lambda.adams p.val (V.x s)) := hmul
    rw [hqInt_T] at h1
    have h2 := hu s
    change coeff (algebraMap S P (qInt p.val)) * u s = coeff (V.lambda.adams p.val (V.x s)) at h2
    rw [hqInt_T] at h2
    exact h1.trans h2.symm
  have hg'₀_eq : g'₀ = g₀ := hg₀_uniq g'₀ ⟨hg'₀_δ, hg'₀_gen⟩
  let gA : AdicCompletion (primeIdeal p E) E →+* T := g
  let g'A : AdicCompletion (primeIdeal p E) E →+* T := g'
  have hcompE : g'A.comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) =
      gA.comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) := by
    change g'.comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) =
      g.comp (algebraMap E (AdicCompletion (primeIdeal p E) E))
    rw [hg_alg]
    exact congrArg AlgHom.toRingHom hg'₀_eq
  show g'A = gA
  refine adicCompletion_hom_ext (primeIdeal p E) (Submodule.fg_span (Set.toFinite _))
    I hsep_T hcompE ?_
  rw [hcompE]
  have hgA_alg : gA.comp (algebraMap E (AdicCompletion (primeIdeal p E) E)) = g₀.toRingHom := hg_alg
  rw [hgA_alg]
  exact Ideal.map_le_iff_le_comap.mpr hg₀_I

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. A finite, nonempty toric presentation gives
a test pair for the universal property at two. The target is the completed
2-factor itself and its q-PD ideal contains a nonzero equation. -/
theorem prime_envelope_witness :
    ∃ (V : Setup (Polynomial S) S) (s : V.indices), V.indices = {0} ∧ V.x s = Polynomial.X ∧
      let p : Nat.Primes := ⟨2, Nat.prime_two⟩
      let E := CommAlgCat.of (Polynomial S) (V.E p)
      let D := primeCompletion p E
      let K := RingHom.ker (V.primeFactorAug p)
      let ideal := primeIdeal p D
      let a := primeCompletionMap p (A := CommAlgCat.of (Polynomial S) (Polynomial S)) (A' := E)
        (Algebra.ofId (Polynomial S) E)
      letI := V.toAmbient.deltaRing p
      letI := primeCompletionDelta p (CommAlgCat.of (Polynomial S) (Polynomial S))
      letI : DeltaRing p.val E := instDeltaRingESec2 V p
      letI := primeCompletionDelta p E
      let q : D := algebraMap (Polynomial S) D (Polynomial.C Polynomial.X)
      DeltaRing.IsDeltaMap p.val a.toRingHom ∧ IsAdicComplete ideal D ∧
        (⨅ n : ℕ, K ⊔ ideal ^ n) = K ∧ IsRegular (QCrys.qInteger q p.val) ∧
        K ≤ QCrys.frobeniusPreimageIdeal p.val q ∧ (∀ x ∈ K, QCrys.gamma p.val q x ∈ K) ∧
        V.toPresentation.a ≤ K.comap (algebraMap (Polynomial S) D) ∧
        algebraMap (Polynomial S) D (V.x s) ≠ 0 ∧ (V.primeFactorAug p) 1 ≠ 0 := by
  obtain ⟨V, s, hidx, hx, hJ, _⟩ := toric_zero_setup
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let E := CommAlgCat.of (Polynomial S) (V.E p)
  let D := primeCompletion p E
  let K := RingHom.ker (V.primeFactorAug p)
  let ideal := primeIdeal p D
  have hfin : V.indices.Finite := hidx ▸ Set.finite_singleton 0
  obtain ⟨hqreg, haK, hKpre, hKγ, hKclosed⟩ := V.primeFactor_qPD p hfin
  have hcomp : IsAdicComplete ideal D := by
    have h1 : IsAdicComplete (primeIdeal p E) (AdicCompletion (primeIdeal p E) E) :=
      AdicCompletion.isAdicComplete (Submodule.fg_span (Set.toFinite _))
    have h2 : IsAdicComplete
        ((primeIdeal p E).map (algebraMap E (AdicCompletion (primeIdeal p E) E)))
        (AdicCompletion (primeIdeal p E) E) :=
      (IsAdicComplete.map_algebraMap_iff (primeIdeal p E)
        (AdicCompletion (primeIdeal p E) E)).mpr h1
    have hmap : (primeIdeal p E).map (algebraMap E (AdicCompletion (primeIdeal p E) E)) =
        (ideal : Ideal (AdicCompletion (primeIdeal p E) E)) := by
      let f := algebraMap E (AdicCompletion (primeIdeal p E) E)
      show (Ideal.span {(p.val : E), parameter E}).map f =
        Ideal.span {(p.val : AdicCompletion (primeIdeal p E) E), parameter D}
      rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
      rfl
    exact hmap ▸ h2
  have hx_ne : algebraMap (Polynomial S) D (V.x s) ≠ 0 := by
    intro h0
    have hB : algebraMap (Polynomial S) (primeCompletion p V.B) Polynomial.X = 0 := by
      have h1 := congrArg (V.primeFactorEquiv p) h0
      rw [hx, (V.primeFactorEquiv p).commutes, map_zero] at h1
      exact h1
    have hcube : (algebraMap (Polynomial S) (primeCompletion p V.B) Polynomial.X) ^ 3 = 0 := by
      rw [hB, zero_pow (by decide : 3 ≠ 0)]
    exact toric_zero_X_cube_ne_zero_primeCompletion V hJ hcube
  have haug_ne : (V.primeFactorAug p) 1 ≠ 0 := by
    intro h0
    rw [map_one] at h0
    let R₀ := S ⧸ level (algebraMap S S h) 1
    have hev := congrArg (AdicCompletion.evalₐ (Ideal.span {(2 : R₀)}) 1) h0
    rw [map_one, map_zero] at hev
    have hmem : (1 : R₀) ∈ Ideal.span {(2 : R₀)} := by
      have h1 := Ideal.Quotient.eq_zero_iff_mem.mp hev
      rwa [pow_one] at h1
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hsub : (1 : S) - 2 * u ∈ Ideal.span {h} := by
      have h1 : Ideal.Quotient.mk (level (algebraMap S S h) 1) ((1 : S) - 2 * u) = 0 := by
        rw [map_sub, map_one, map_mul, map_ofNat, ← hz, sub_self]
      have h2 := Ideal.Quotient.eq_zero_iff_mem.mp h1
      rwa [level, pow_one] at h2
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hsub
    have hev1 := congrArg (Polynomial.eval (1 : ℤ)) hv
    simp only [h, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, sub_self, zero_mul] at hev1
    omega
  exact ⟨V, s, hidx, hx, V.primeFactor_coeff_isDeltaMap p, hcomp, hKclosed, hqreg, hKpre, hKγ,
    Ideal.map_le_iff_le_comap.mp haK, hx_ne, haug_ne⟩

end Envelope

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The prime acts injectively on the actual PD
special fibre. This supplies the hypothesis of Masullo.pd_reduction. -/
theorem Presentation.prime_regular_C {A : CommAlgCat.{u} P} (V : Presentation P R)
    (X : OrderRing V A) (p : Nat.Primes) :
    Function.Injective ((p.val : V.C) * ·) := by
  have hembed : ∃ f : V.C →+* TensorProduct ℤ ℚ (trunc (CommAlgCat.of P P) 1),
      Function.Injective f := match X with
    | .onD U =>
      let ⟨f, hf, _⟩ := integral_fiber_embedding U
      ⟨f, hf⟩
    | .onB U =>
      let ⟨f, hf, _⟩ := integral_fiber_embedding U
      ⟨f, hf⟩
    | .localD _ poly =>
      let ⟨f, hf, _⟩ := local_integral_fiber_embedding _ poly
      ⟨f, hf⟩
    | .localB _ poly =>
      let ⟨f, hf, _⟩ := local_integral_fiber_embedding _ poly
      ⟨f, hf⟩
  obtain ⟨f, hf⟩ := hembed
  have hu : IsUnit (p.val : TensorProduct ℤ ℚ (trunc (CommAlgCat.of P P) 1)) := by
    rw [← map_natCast (algebraMap ℚ (TensorProduct ℤ ℚ (trunc (CommAlgCat.of P P) 1)))]
    exact (Ne.isUnit (Nat.cast_ne_zero.mpr p.property.ne_zero)).map _
  intro x y hxy
  apply hf
  exact hu.mul_left_cancel (by simpa only [map_mul, map_natCast] using congrArg f hxy)

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. On the factorial completion of this C,
p is regular and every canonical reduction modulo pᵏ is bijective. -/
theorem Setup.factorial_prime_reduction (V : Setup P R) (p : Nat.Primes) :
    let F := pdSystem (R := V.toPresentation.C) V.toPresentation.specialEnvelope.object.dividedPowers
    Function.Injective (F.of (p.val : V.toPresentation.C) * ·) ∧
      ∀ k : ℕ, Function.Bijective (F.reduce ((p.val : V.toPresentation.C) ^ k)) :=
  pd_reduction _ p.val p.property (V.toPresentation.prime_regular_C (OrderRing.onB V) p)

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The canonical reduction equivalence on C
applies the factorial reduction theorem to the prime-regular integral special fibre. -/
@[expose] def Setup.factorialReductionEquiv (V : Setup P R) (p : Nat.Primes) (k : ℕ) :=
  let γ := V.toPresentation.specialEnvelope.object.dividedPowers
  let a := (p.val : V.toPresentation.C) ^ k
  RingEquiv.ofBijective ((pdSystem γ).reduce a)
    ((pd_reduction γ p.val p.property (V.toPresentation.prime_regular_C (OrderRing.onB V) p)).2 k)

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The integral comparison B → 𝒟 factors through D. -/
@[expose] def Setup.toCcD (V : Setup P R) : V.B →ₐ[P] V.ccD :=
  { (OrderRing.onD V).HSystem.of.comp (toCompletion V.B).toRingHom with
    commutes' := fun r => congrArg (OrderRing.onD V).HSystem.of ((toCompletion V.B).commutes r) }

section PrimeCcDHelpers

private theorem ccD_separated_h (V : Setup P R) :
    ∀ z : V.ccD, (∀ n : ℕ, parameter V.ccD ^ n ∣ z) → z = 0 := by
  let e : V.ccD ≃ₐ[P] completed (OrderRing.onB V).HLimit :=
    (CompletionPair.regular V).mixedEquiv.trans (OrderRing.onB V).iteratedEquiv
  intro z hz
  apply e.injective
  rw [map_zero]
  apply adicCompletion_principal_separated (parameter (OrderRing.onB V).HLimit)
  intro n
  obtain ⟨w, hw⟩ := hz n
  refine ⟨e w, ?_⟩
  have he_par : e (parameter V.ccD) =
      algebraMap (OrderRing.onB V).HLimit
        (AdicCompletion (Ideal.span {parameter (OrderRing.onB V).HLimit}) (OrderRing.onB V).HLimit)
        (parameter (OrderRing.onB V).HLimit) := by
    have h1 : e (parameter V.ccD) = parameter (completed (OrderRing.onB V).HLimit) :=
      e.commutes (algebraMap S P h)
    have h2 : parameter (completed (OrderRing.onB V).HLimit) =
        toCompletion (OrderRing.onB V).HLimit (parameter (OrderRing.onB V).HLimit) :=
      ((toCompletion (OrderRing.onB V).HLimit).commutes (algebraMap S P h)).symm
    exact h1.trans h2
  calc e z = e (parameter V.ccD ^ n * w) := congrArg e hw
    _ = e (parameter V.ccD) ^ n * e w := by rw [map_mul, map_pow]
    _ = _ := congrArg (fun t => t ^ n * e w) he_par

private theorem ccD_prime_regular (V : Setup P R) (p : Nat.Primes) :
    Function.Injective ((p.val : V.ccD) * ·) := by
  let F := pdSystem (R := V.toPresentation.C) V.toPresentation.specialEnvelope.object.dividedPowers
  let _ : Algebra P F.limit := (F.of.comp (algebraMap P V.toPresentation.C)).toAlgebra
  let π : V.ccD →+* F.limit :=
    (OrderRing.onD V).specialFiberEquiv.toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {parameter V.ccD}))
  have hker : RingHom.ker π = Ideal.span {parameter V.ccD} := by
    ext x
    rw [RingHom.mem_ker]
    change (OrderRing.onD V).specialFiberEquiv (Ideal.Quotient.mk (Ideal.span {parameter V.ccD}) x) = 0 ↔ _
    exact (map_eq_zero_iff _ (OrderRing.onD V).specialFiberEquiv.injective).trans
      Ideal.Quotient.eq_zero_iff_mem
  refine regular_of_mod_regular (parameter V.ccD) (p.val : V.ccD)
    (OrderRing.onD V).H_limit_regular (ccD_separated_h V) π hker ?_
  have hπp : π (p.val : V.ccD) = F.of (p.val : V.toPresentation.C) := by
    rw [map_natCast, map_natCast]
  rw [hπp]
  exact (V.factorial_prime_reduction p).1

private theorem regular_seq_pow_cancel {A Q : Type*} [CommRing A] [CommRing Q]
    (t q : A) (ht : Function.Injective (t * ·)) (hq : Function.Injective (q * ·))
    (π : A →+* Q) (hker : RingHom.ker π = Ideal.span {t})
    (hmod : Function.Injective (π q * ·)) (a k : ℕ) (w : A)
    (hw : t ^ a * w ∈ level t (a + 1) ⊔ level q k) :
    w ∈ level t 1 ⊔ level q k := by
  have hstep1 : ∀ u : A, t * u ∈ Ideal.span {q} → u ∈ Ideal.span {q} := by
    intro u hu
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hu
    have hπv : π v = 0 := by
      apply hmod
      change π q * π v = π q * 0
      rw [mul_zero, ← map_mul, ← hv, map_mul]
      have hπt : π t = 0 := by
        rw [← RingHom.mem_ker, hker]
        exact Ideal.mem_span_singleton_self _
      rw [hπt, zero_mul]
    have hvmem : v ∈ Ideal.span {t} := by rwa [← hker, RingHom.mem_ker]
    obtain ⟨v₁, rfl⟩ := Ideal.mem_span_singleton.mp hvmem
    refine Ideal.mem_span_singleton.mpr ⟨v₁, ?_⟩
    apply ht
    change t * u = t * (q * v₁)
    rw [hv]; ring
  have hstep_k : ∀ (m : ℕ) (u : A), t * u ∈ level q m → u ∈ level q m := by
    intro m
    induction m with
    | zero =>
      intro u _
      rw [level, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ m ih =>
      intro u hu
      rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu ⊢
      obtain ⟨v, hv⟩ := hu
      have hu1 : u ∈ Ideal.span {q} := hstep1 u (Ideal.mem_span_singleton.mpr
        ⟨q ^ m * v, by rw [hv, pow_succ']; ring⟩)
      obtain ⟨u₁, rfl⟩ := Ideal.mem_span_singleton.mp hu1
      have htu₁ : t * u₁ ∈ level q m := by
        rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        refine ⟨v, ?_⟩
        apply hq
        change q * (t * u₁) = q * (q ^ m * v)
        calc q * (t * u₁) = t * (q * u₁) := by ring
          _ = q ^ (m + 1) * v := hv
          _ = q * (q ^ m * v) := by rw [pow_succ']; ring
      have hu₁ : u₁ ∈ level q m := ih u₁ htu₁
      rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu₁
      obtain ⟨u₂, hu₂⟩ := hu₁
      refine ⟨u₂, ?_⟩
      rw [hu₂, pow_succ']; ring
  have hstep_a : ∀ (m : ℕ) (u : A), t ^ m * u ∈ level q k → u ∈ level q k := by
    intro m
    induction m with
    | zero => intro u hu; simpa only [pow_zero, one_mul] using hu
    | succ m ih =>
      intro u hu
      exact ih u (hstep_k k (t ^ m * u) (by rwa [pow_succ', mul_assoc] at hu))
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hw
  rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  have hdiff : t ^ a * (w - t * r) = y := by
    calc t ^ a * (w - t * r) = t ^ a * w - t ^ (a + 1) * r := by rw [pow_succ]; ring
      _ = y := by rw [← hxy]; ring
  have hsub : w - t * r ∈ level q k := hstep_a a (w - t * r) (hdiff ▸ hy)
  have htr : t * r ∈ level t 1 := by
    rw [level, pow_one, Ideal.mem_span_singleton]
    exact ⟨r, rfl⟩
  have hw_eq : w = t * r + (w - t * r) := by ring
  rw [hw_eq]
  exact Ideal.add_mem _ (Ideal.mem_sup_left htr) (Ideal.mem_sup_right hsub)

private theorem quotientMap_prime_pow_induct {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hA pA : A) (k : ℕ)
    (h1 : Function.Bijective (Ideal.quotientMap (I := level hA 1 ⊔ level pA k)
      (level (f hA) 1 ⊔ level (f pA) k) f (by
        refine sup_le ?_ ?_
        · rw [level, pow_one, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
          exact Ideal.mem_sup_left (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
        · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
          exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _))))
    (hcancel : ∀ (a : ℕ) (w : B),
      f hA ^ a * w ∈ level (f hA) (a + 1) ⊔ level (f pA) k →
        w ∈ level (f hA) 1 ⊔ level (f pA) k) :
    ∀ a : ℕ+,
      Function.Bijective (Ideal.quotientMap (I := level hA a.val ⊔ level pA k)
        (level (f hA) a.val ⊔ level (f pA) k) f (by
          refine sup_le ?_ ?_
          · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
          · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _))) := by
  have hle : ∀ m : ℕ, level hA m ⊔ level pA k ≤ (level (f hA) m ⊔ level (f pA) k).comap f := by
    intro m
    refine sup_le ?_ ?_
    · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
      exact Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
    · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
      exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  have hind : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (I := level hA (n + 1) ⊔ level pA k)
        (level (f hA) (n + 1) ⊔ level (f pA) k) f (hle (n + 1))) := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih =>
      constructor
      · intro z₁ z₂ hz
        obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
        obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
        rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq, ← map_sub] at hz
        rw [Ideal.Quotient.eq]
        set x := x₁ - x₂
        have hstep_le : level (f hA) (n + 2) ⊔ level (f pA) k ≤
            level (f hA) (n + 1) ⊔ level (f pA) k :=
          sup_le_sup_right (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) (level (f pA) k)
        have hfx_prev : f x ∈ level (f hA) (n + 1) ⊔ level (f pA) k := hstep_le hz
        have hx_prev : x ∈ level hA (n + 1) ⊔ level pA k := by
          have h0 : Ideal.quotientMap (I := level hA (n + 1) ⊔ level pA k)
              (level (f hA) (n + 1) ⊔ level (f pA) k) f (hle (n + 1))
              (Ideal.Quotient.mk _ x) = 0 := by
            rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact hfx_prev
          exact Ideal.Quotient.eq_zero_iff_mem.mp (ih.1 (h0.trans (map_zero _).symm))
        obtain ⟨u', hu', v, hv, huv⟩ := Submodule.mem_sup.mp hx_prev
        rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu'
        obtain ⟨u, rfl⟩ := hu'
        have hfu : f hA ^ (n + 1) * f u ∈ level (f hA) (n + 2) ⊔ level (f pA) k := by
          have heq : f hA ^ (n + 1) * f u = f x - f v := by
            rw [← huv, map_add, map_mul, map_pow]; ring
          rw [heq]
          refine Submodule.sub_mem _ hz (Ideal.mem_sup_right ?_)
          rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hv ⊢
          obtain ⟨c, rfl⟩ := hv
          exact ⟨f c, by rw [map_mul, map_pow]⟩
        have hfu1 : f u ∈ level (f hA) 1 ⊔ level (f pA) k := hcancel (n + 1) (f u) hfu
        have hu1 : u ∈ level hA 1 ⊔ level pA k := by
          have h0 : Ideal.quotientMap (I := level hA 1 ⊔ level pA k)
              (level (f hA) 1 ⊔ level (f pA) k) f (hle 1)
              (Ideal.Quotient.mk _ u) = 0 := by
            rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact hfu1
          exact Ideal.Quotient.eq_zero_iff_mem.mp (h1.1 (h0.trans (map_zero _).symm))
        obtain ⟨r', hr', s, hs, hrs⟩ := Submodule.mem_sup.mp hu1
        rw [level, pow_one, Ideal.mem_span_singleton] at hr'
        obtain ⟨r, rfl⟩ := hr'
        have hx_eq : x = hA ^ (n + 2) * r + (hA ^ (n + 1) * s + v) := by
          rw [← huv, ← hrs, pow_succ]; ring
        rw [hx_eq]
        exact Ideal.add_mem _
          (Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact ⟨r, rfl⟩))
          (Ideal.mem_sup_right (Ideal.add_mem _ ((level pA k).mul_mem_left _ hs) hv))
      · intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨z₁, hz₁⟩ := ih.2 (Ideal.Quotient.mk _ y)
        obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz₁
        obtain ⟨b', hb', c, hc, hbc⟩ := Submodule.mem_sup.mp (neg_mem hz₁)
        rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb'
        obtain ⟨b, rfl⟩ := hb'
        obtain ⟨z₂, hz₂⟩ := h1.2 (Ideal.Quotient.mk _ b)
        obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz₂
        obtain ⟨u', hu', v, hv, huv⟩ := Submodule.mem_sup.mp (neg_mem hz₂)
        rw [level, pow_one, Ideal.mem_span_singleton] at hu'
        obtain ⟨u, rfl⟩ := hu'
        refine ⟨Ideal.Quotient.mk _ (x₁ + hA ^ (n + 1) * x₂), ?_⟩
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
        have hdiff : f (x₁ + hA ^ (n + 1) * x₂) - y =
            -(f hA ^ (n + 2) * u + (f hA ^ (n + 1) * v + c)) := by
          have h1' : y - f x₁ = f hA ^ (n + 1) * b + c := by
            have := hbc; rw [neg_sub] at this; exact this.symm
          have h2' : b - f x₂ = f hA * u + v := by
            have := huv; rw [neg_sub] at this; exact this.symm
          rw [map_add, map_mul, map_pow, pow_succ]
          linear_combination -h1' - f hA ^ (n + 1) * h2'
        rw [hdiff]
        exact neg_mem (Ideal.add_mem _
          (Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact ⟨u, rfl⟩))
          (Ideal.mem_sup_right (Ideal.add_mem _ ((level (f pA) k).mul_mem_left _ hv) hc)))
  rintro ⟨val, hpos⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact hind m

end PrimeCcDHelpers

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. Before taking the primewise limit the map
already induces an isomorphism at every positive pair of precisions (hᵃ,pᵏ). -/
theorem Setup.primeCcD_finite (V : Setup P R) (p : Nat.Primes) (a k : ℕ+) :
    let I := level (parameter V.B) a.val ⊔ level (p.val : V.B) k.val
    let I' := level (parameter V.ccD) a.val ⊔ level (p.val : V.ccD) k.val
    ∃ e : (V.B ⧸ I) ≃ₐ[P] (V.ccD ⧸ I'), ∀ b : V.B,
      e (Ideal.Quotient.mk I b) = Ideal.Quotient.mk I' (V.toCcD b) := by
  intro I I'
  let fB : (V.B ⧸ I) →ₐ[P] (V.ccD ⧸ I') :=
    Ideal.quotientMapₐ I' V.toCcD (prime_pow_comap_le p V.toCcD a.val k.val)
  suffices hbij : Function.Bijective fB by
    exact ⟨AlgEquiv.ofBijective fB hbij, fun b => rfl⟩
  let ID : Ideal V.D := level (parameter V.D) a.val ⊔ level (p.val : V.D) k.val
  let f₁ : (V.B ⧸ I) →+* (V.D ⧸ ID) :=
    Ideal.quotientMap ID (toCompletion V.B).toRingHom (prime_pow_comap_le p (toCompletion V.B) a.val k.val)
  let ofH : V.D →ₐ[P] V.ccD :=
    { (OrderRing.onD V).HSystem.of with commutes' := fun _ => rfl }
  let f₂ : (V.D ⧸ ID) →+* (V.ccD ⧸ I') :=
    Ideal.quotientMap I' ofH.toRingHom (prime_pow_comap_le p ofH a.val k.val)
  have hcomp : (fB : (V.B ⧸ I) → (V.ccD ⧸ I')) = f₂ ∘ f₁ := by
    ext z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  rw [hcomp]
  refine Function.Bijective.comp ?_ ?_
  · let F := pdSystem (R := V.toPresentation.C) V.toPresentation.specialEnvelope.object.dividedPowers
    let _ : Algebra P F.limit := (F.of.comp (algebraMap P V.toPresentation.C)).toAlgebra
    let π : V.ccD →+* F.limit :=
      (OrderRing.onD V).specialFiberEquiv.toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {parameter V.ccD}))
    have hkerπ : RingHom.ker π = Ideal.span {parameter V.ccD} := by
      ext x
      rw [RingHom.mem_ker]
      change (OrderRing.onD V).specialFiberEquiv (Ideal.Quotient.mk (Ideal.span {parameter V.ccD}) x) = 0 ↔ _
      exact (map_eq_zero_iff _ (OrderRing.onD V).specialFiberEquiv.injective).trans
        Ideal.Quotient.eq_zero_iff_mem
    have hmodπ : Function.Injective (π (p.val : V.ccD) * ·) := by
      rw [show π (p.val : V.ccD) = F.of (p.val : V.toPresentation.C) by rw [map_natCast, map_natCast]]
      exact (V.factorial_prime_reduction p).1
    have hcancel : ∀ (m : ℕ) (w : V.ccD),
        ofH.toRingHom (parameter V.D) ^ m * w ∈
            level (ofH.toRingHom (parameter V.D)) (m + 1) ⊔ level (ofH.toRingHom (p.val : V.D)) k.val →
          w ∈ level (ofH.toRingHom (parameter V.D)) 1 ⊔ level (ofH.toRingHom (p.val : V.D)) k.val := by
      intro m w hw
      have hpar : ofH.toRingHom (parameter V.D) = parameter V.ccD := ofH.commutes (algebraMap S P h)
      have hp : ofH.toRingHom (p.val : V.D) = (p.val : V.ccD) := map_natCast ofH.toRingHom p.val
      rw [hpar, hp] at hw ⊢
      exact regular_seq_pow_cancel (parameter V.ccD) (p.val : V.ccD)
        (OrderRing.onD V).H_limit_regular (ccD_prime_regular V p) π hkerπ hmodπ m k.val w hw
    have hbase : Function.Bijective (Ideal.quotientMap
        (I := level (parameter V.D) 1 ⊔ level (p.val : V.D) k.val)
        (level (ofH.toRingHom (parameter V.D)) 1 ⊔ level (ofH.toRingHom (p.val : V.D)) k.val)
        ofH.toRingHom (by
          refine sup_le ?_ ?_
          · rw [level, pow_one, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
            exact Ideal.mem_sup_left (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
          · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _))) := by
      obtain ⟨eD, heD⟩ := V.rho_factors
      let eD' : (V.D ⧸ level (parameter V.D) 1) ≃+* V.toPresentation.C := eD.toRingEquiv
      let eC : (V.ccD ⧸ Ideal.span {parameter V.ccD}) ≃+* F.limit :=
        (OrderRing.onD V).specialFiberEquiv.toRingEquiv
      have hlvD : level (p.val : V.D) k.val = Ideal.span {(p.val : V.D) ^ k.val} :=
        Ideal.span_singleton_pow _ _
      let qD : (V.D ⧸ (level (parameter V.D) 1 ⊔ level (p.val : V.D) k.val)) ≃+*
          (V.toPresentation.C ⧸ Ideal.span {(p.val : V.toPresentation.C) ^ k.val}) :=
        (DoubleQuot.quotQuotEquivQuotSup (level (parameter V.D) 1) (level (p.val : V.D) k.val)).symm.trans
          (Ideal.quotientEquiv _ _ eD' (by
            rw [Ideal.map_map, hlvD, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]))
      have hpar : ofH.toRingHom (parameter V.D) = parameter V.ccD := ofH.commutes (algebraMap S P h)
      have hp : ofH.toRingHom (p.val : V.D) = (p.val : V.ccD) := map_natCast ofH.toRingHom p.val
      have hlvC1 : level (parameter V.ccD) 1 = Ideal.span {parameter V.ccD} := pow_one _
      have hlvCp : level (p.val : V.ccD) k.val = Ideal.span {(p.val : V.ccD) ^ k.val} :=
        Ideal.span_singleton_pow _ _
      let eC' : (V.ccD ⧸ level (parameter V.ccD) 1) ≃+* F.limit :=
        (Ideal.quotEquivOfEq hlvC1).trans eC
      let qCcD : (V.ccD ⧸ (level (ofH.toRingHom (parameter V.D)) 1 ⊔ level (ofH.toRingHom (p.val : V.D)) k.val)) ≃+*
          (F.limit ⧸ Ideal.span {F.of ((p.val : V.toPresentation.C) ^ k.val)}) :=
        (Ideal.quotEquivOfEq (by rw [hpar, hp])).trans
          ((DoubleQuot.quotQuotEquivQuotSup (level (parameter V.ccD) 1) (level (p.val : V.ccD) k.val)).symm.trans
            (Ideal.quotientEquiv _ _ eC' (by
              rw [Ideal.map_map, hlvCp, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
                map_pow, map_natCast])))
      let red := F.reduce ((p.val : V.toPresentation.C) ^ k.val)
      have hred_bij : Function.Bijective red := (V.factorial_prime_reduction p).2 k.val
      let e_red := RingEquiv.ofBijective red hred_bij
      have hspec : ∀ d : V.D, eC (Ideal.Quotient.mk _ (ofH d)) = F.of (V.rho d) := by
        intro d
        apply Subtype.ext
        funext n
        exact (OrderRing.onD V).exists_specialFiberEquiv.choose_spec (ofH d) n d rfl
      suffices h_eq : Ideal.quotientMap (I := level (parameter V.D) 1 ⊔ level (p.val : V.D) k.val)
          (level (ofH.toRingHom (parameter V.D)) 1 ⊔ level (ofH.toRingHom (p.val : V.D)) k.val)
          ofH.toRingHom _ = (qD.trans (e_red.trans qCcD.symm)).toRingHom by
        rw [h_eq]
        exact (qD.trans (e_red.trans qCcD.symm)).bijective
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro d
      apply qCcD.injective
      have hl : qCcD (Ideal.Quotient.mk _ (ofH d)) =
          Ideal.Quotient.mk _ (eC (Ideal.Quotient.mk _ (ofH d))) := rfl
      have hr : qCcD ((qD.trans (e_red.trans qCcD.symm)) (Ideal.Quotient.mk _ d)) =
          red (Ideal.Quotient.mk _ (eD (reduction V.D 1 d))) := by
        change qCcD (qCcD.symm (e_red (qD (Ideal.Quotient.mk _ d)))) = _
        rw [RingEquiv.apply_symm_apply]
        rfl
      change qCcD (Ideal.Quotient.mk _ (ofH d)) =
        qCcD ((qD.trans (e_red.trans qCcD.symm)) (Ideal.Quotient.mk _ d))
      rw [hl, hr, hspec d]
      have hrho_d : V.rho d = eD (reduction V.D 1 d) := RingHom.congr_fun heD d
      rw [hrho_d]
      rfl
    have hind := quotientMap_prime_pow_induct ofH.toRingHom (parameter V.D) (p.val : V.D) k.val
      hbase hcancel a
    have hpar : ofH.toRingHom (parameter V.D) = parameter V.ccD := ofH.commutes (algebraMap S P h)
    have hp : ofH.toRingHom (p.val : V.D) = (p.val : V.ccD) := map_natCast ofH.toRingHom p.val
    have hind' : ∀ (a' b' : V.ccD) (ha' : ofH.toRingHom (parameter V.D) = a')
        (hb' : ofH.toRingHom (p.val : V.D) = b')
        (h : level (parameter V.D) a.val ⊔ level (p.val : V.D) k.val ≤
          (level a' a.val ⊔ level b' k.val).comap ofH.toRingHom),
        Function.Bijective (Ideal.quotientMap (level a' a.val ⊔ level b' k.val) ofH.toRingHom h) := by
      rintro _ _ rfl rfl h
      exact hind
    exact hind' (parameter V.ccD) (p.val : V.ccD) hpar hp _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero a.ne_zero
    have hbij_trunc : Function.Bijective (truncMap (toCompletion V.B) a.val) := by
      rw [hm]
      exact completion_trunc V m
    let eT : (V.B ⧸ level (parameter V.B) a.val) ≃+* (V.D ⧸ level (parameter V.D) a.val) :=
      (AlgEquiv.ofBijective _ hbij_trunc).toRingEquiv
    let qB := (DoubleQuot.quotQuotEquivQuotSup (level (parameter V.B) a.val) (level (p.val : V.B) k.val)).symm
    let qD := (DoubleQuot.quotQuotEquivQuotSup (level (parameter V.D) a.val) (level (p.val : V.D) k.val)).symm
    have hlvB : level (p.val : V.B) k.val = Ideal.span {(p.val : V.B) ^ k.val} :=
      Ideal.span_singleton_pow _ _
    have hlvD : level (p.val : V.D) k.val = Ideal.span {(p.val : V.D) ^ k.val} :=
      Ideal.span_singleton_pow _ _
    let eQ := Ideal.quotientEquiv
      ((level (p.val : V.B) k.val).map (Ideal.Quotient.mk (level (parameter V.B) a.val)))
      ((level (p.val : V.D) k.val).map (Ideal.Quotient.mk (level (parameter V.D) a.val)))
      eT (by
        rw [Ideal.map_map, hlvB, Ideal.map_span, Set.image_singleton,
          hlvD, Ideal.map_span, Set.image_singleton]
        change Ideal.span {eT (Ideal.Quotient.mk _ ((p.val : V.B) ^ k.val))} = _
        rw [map_pow, map_natCast, map_pow, map_natCast, map_pow, map_natCast])
    suffices hf₁ : f₁ = (qB.trans (eQ.trans qD.symm)).toRingHom by
      rw [hf₁]
      exact (qB.trans (eQ.trans qD.symm)).bijective
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro b
    apply qD.injective
    have hl : qD (Ideal.Quotient.mk ID (toCompletion V.B b)) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk (level (parameter V.D) a.val) (toCompletion V.B b)) := rfl
    have hr : qD ((qB.trans (eQ.trans qD.symm)) (Ideal.Quotient.mk I b)) =
        Ideal.Quotient.mk _ (eT (Ideal.Quotient.mk (level (parameter V.B) a.val) b)) := by
      change qD (qD.symm (eQ (qB (Ideal.Quotient.mk I b)))) = _
      rw [RingEquiv.apply_symm_apply]
      rfl
    change qD (Ideal.Quotient.mk ID (toCompletion V.B b)) =
      qD ((qB.trans (eQ.trans qD.symm)) (Ideal.Quotient.mk I b))
    rw [hl, hr]
    rfl

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The canonical map B → 𝒟 becomes an isomorphism
after (p,h)-adic completion. -/
theorem Setup.primeCcD_bijective (V : Setup P R) (p : Nat.Primes) :
    Function.Bijective (primeCompletionMap p (A := V.B) (A' := V.ccD) V.toCcD) := by
  refine adicCompletion_map_bijective_of_prime_pow p V.toCcD fun n => ?_
  obtain ⟨e, he⟩ := V.primeCcD_finite p n n
  suffices h : Ideal.quotientMap (level (parameter V.ccD) n.val ⊔ level (p.val : V.ccD) n.val)
      V.toCcD.toRingHom (prime_pow_comap_le p V.toCcD n.val n.val) = e.toRingHom by
    rw [h]
    exact e.bijective
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro b
  exact (he b).symm

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The algebra equivalence from completed B
to completed 𝒟 is induced by the original coefficient map. -/
@[expose] def Setup.primeCcDEquiv (V : Setup P R) (p : Nat.Primes) :=
  AlgEquiv.ofBijective _ (V.primeCcD_bijective p)

section DivCubeHelpers

private theorem isUnit_one_add_adicCompletion {A : Type*} [CommRing A] (t : A) :
    IsUnit (1 + algebraMap A (AdicCompletion (Ideal.span {t}) A) t) := by
  let I : Ideal A := Ideal.span {t}
  let s : ℕ → A := fun n => ∑ i ∈ Finset.range n, (-t) ^ i
  have hgeom : ∀ n : ℕ, (1 + t) * s n = 1 - (-t) ^ n := by
    intro n
    induction n with
    | zero => simp only [s, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
    | succ n ih =>
      simp only [s, Finset.sum_range_succ, mul_add]
      rw [ih, pow_succ]
      ring
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      s m ≡ s n [SMOD I ^ m • (⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hdiff : s m - s n = -∑ i ∈ Finset.Ico m n, (-t) ^ i := by
      simp only [s]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [hdiff]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    have hmi : m ≤ i := (Finset.mem_Ico.mp hi).1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmi
    refine ⟨(-1 : A) ^ (m + k) * t ^ k, ?_⟩
    rw [neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  let cs : AdicCompletion.AdicCauchySequence (Ideal.span {t}) A :=
    AdicCompletion.AdicCauchySequence.mk (Ideal.span {t}) A s (fun n => hcauchy (Nat.le_succ n))
  let inv : AdicCompletion (Ideal.span {t}) A := AdicCompletion.mk (Ideal.span {t}) A cs
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_mul, map_add, map_one, (AdicCompletion.evalₐ (Ideal.span {t}) n).commutes]
  dsimp only [inv]
  rw [AdicCompletion.evalₐ_mk]
  change (Ideal.Quotient.mk (I ^ n) 1 + Ideal.Quotient.mk (I ^ n) t) *
      Ideal.Quotient.mk (I ^ n) (s n) = Ideal.Quotient.mk (I ^ n) 1
  rw [← map_add, ← map_mul, hgeom n, Ideal.Quotient.eq]
  have : 1 - (-t) ^ n - 1 = -((-t) ^ n) := by ring
  rw [this, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨-((-1 : A) ^ n), ?_⟩
  rw [neg_eq_neg_one_mul t, mul_pow]
  ring

private theorem setup_rho_qInt (V : Setup P R) (m : ℕ) :
    V.rho (algebraMap P V.D (algebraMap S P (qInt m))) = (m : V.toPresentation.C) := by
  have hzero : V.rho (parameter V.D) = 0 := by
    rw [← RingHom.mem_ker, setup_rho_ker]
    exact Ideal.mem_span_singleton_self _
  have hq : V.rho (algebraMap P V.D (algebraMap S P Polynomial.X)) = 1 := by
    have hh : algebraMap P V.D (algebraMap S P Polynomial.X) - 1 = parameter V.D := by
      simp only [parameter, h, map_sub, map_one]
    have hsub : V.rho (algebraMap P V.D (algebraMap S P Polynomial.X)) - 1 = 0 := by
      rw [← map_one V.rho, ← map_sub, hh, hzero]
    exact sub_eq_zero.mp hsub
  simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

private theorem setup_mul_generator_D (V : Setup (Polynomial S) S) (p : Nat.Primes) (s : V.indices)
    (hx : V.x s = Polynomial.X)
    (ht : ∀ n : ℕ, n ≠ 0 → V.lambda.adams n Polynomial.X = Polynomial.X ^ n) :
    algebraMap (Polynomial S) V.D (Polynomial.C (qInt p.val)) *
      V.factorToD p (V.generator p s) =
      (algebraMap (Polynomial S) V.D Polynomial.X) ^ p.val := by
  have hmul := congrArg (V.factorToD p) (V.mul_generator p s)
  simp only [map_mul, AlgHom.commutes, hx, ht p.val p.property.ne_zero, map_pow] at hmul
  exact hmul

end DivCubeHelpers

/-- Paper: Complete Example I.1.4.2.3, p. 40. For the toric equation T = 0 in S[T], the first
symbols at 2 and 3 give the unique element of D whose product with [2][3] is T³.
The inverse of q is taken as a unit in D. -/
theorem two_prime_divided_cube (V : Setup (Polynomial S) S) (s : V.indices)
    (hx : V.x s = Polynomial.X) (hJ : V.toPresentation.J = Ideal.span {Polynomial.X})
    (ht : ∀ n : ℕ, n ≠ 0 → V.lambda.adams n Polynomial.X = Polynomial.X ^ n) :
    let coeff := algebraMap (Polynomial S) V.D
    let t := coeff Polynomial.X
    let u₂ := V.factorToD ⟨2, Nat.prime_two⟩ (V.generator ⟨2, Nat.prime_two⟩ s)
    let u₃ := V.factorToD ⟨3, Nat.prime_three⟩ (V.generator ⟨3, Nat.prime_three⟩ s)
    ∃ q : V.Dˣ, (q : V.D) = coeff (Polynomial.C Polynomial.X) ∧
      ∀ y : V.D, coeff (Polynomial.C (qInt 2 * qInt 3)) * y = t ^ 3 ↔
        y = (↑(q⁻¹) : V.D) ^ 2 * (t * u₂ - u₃) := by
  intro coeff t u₂ u₃
  have hq_eq : (coeff (Polynomial.C Polynomial.X) : completed V.B) =
      (1 : completed V.B) + toCompletion V.B (parameter V.B) := by
    have h1 : (Polynomial.C Polynomial.X : Polynomial S) = 1 + Polynomial.C h := by
      simp only [h, map_sub, map_one, add_sub_cancel]
    have h2 : (coeff (Polynomial.C h) : completed V.B) = toCompletion V.B (parameter V.B) :=
      ((toCompletion V.B).commutes (algebraMap S (Polynomial S) h)).symm
    change algebraMap (Polynomial S) (completed V.B) (Polynomial.C Polynomial.X) = _
    rw [h1, map_add, map_one]
    exact congrArg (1 + ·) h2
  have hunit : IsUnit (coeff (Polynomial.C Polynomial.X)) := by
    rw [hq_eq]
    exact isUnit_one_add_adicCompletion (parameter V.B)
  obtain ⟨q, hq⟩ := hunit
  refine ⟨q, hq, fun y => ?_⟩
  have h2 : coeff (Polynomial.C (qInt 2)) * u₂ = t ^ 2 :=
    setup_mul_generator_D V ⟨2, Nat.prime_two⟩ s hx ht
  have h3 : coeff (Polynomial.C (qInt 3)) * u₃ = t ^ 3 :=
    setup_mul_generator_D V ⟨3, Nat.prime_three⟩ s hx ht
  have hden : coeff (Polynomial.C (qInt 3)) - coeff (Polynomial.C (qInt 2)) = (q : V.D) ^ 2 := by
    rw [← map_sub, ← map_sub]
    have hd : qInt 3 - qInt 2 = Polynomial.X ^ 2 := by
      simp only [qInt_eq_sum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, add_sub_cancel_left]
    rw [hd, map_pow, map_pow, hq]
  have hprod : coeff (Polynomial.C (qInt 2 * qInt 3)) * ((↑(q⁻¹) : V.D) ^ 2 * (t * u₂ - u₃)) =
      t ^ 3 := by
    have hstep : coeff (Polynomial.C (qInt 2 * qInt 3)) * (t * u₂ - u₃) = (q : V.D) ^ 2 * t ^ 3 := by
      rw [map_mul, map_mul]
      calc coeff (Polynomial.C (qInt 2)) * coeff (Polynomial.C (qInt 3)) * (t * u₂ - u₃)
          = coeff (Polynomial.C (qInt 3)) * t * (coeff (Polynomial.C (qInt 2)) * u₂) -
              coeff (Polynomial.C (qInt 2)) * (coeff (Polynomial.C (qInt 3)) * u₃) := by ring
        _ = coeff (Polynomial.C (qInt 3)) * t * t ^ 2 - coeff (Polynomial.C (qInt 2)) * t ^ 3 := by
            rw [h2, h3]
        _ = (coeff (Polynomial.C (qInt 3)) - coeff (Polynomial.C (qInt 2))) * t ^ 3 := by ring
        _ = (q : V.D) ^ 2 * t ^ 3 := by rw [hden]
    calc coeff (Polynomial.C (qInt 2 * qInt 3)) * ((↑(q⁻¹) : V.D) ^ 2 * (t * u₂ - u₃))
        = (↑(q⁻¹) : V.D) ^ 2 * (coeff (Polynomial.C (qInt 2 * qInt 3)) * (t * u₂ - u₃)) := by ring
      _ = (↑(q⁻¹) : V.D) ^ 2 * ((q : V.D) ^ 2 * t ^ 3) := by rw [hstep]
      _ = ((↑(q⁻¹) : V.D) * (q : V.D)) ^ 2 * t ^ 3 := by ring
      _ = t ^ 3 := by rw [Units.inv_mul, one_pow, one_mul]
  have hreg_prime : ∀ p : Nat.Primes,
      Function.Injective (coeff (Polynomial.C (qInt p.val)) * ·) := fun p => by
    have hsep : ∀ x : V.D, (∀ n : ℕ, parameter V.D ^ n ∣ x) → x = 0 := by
      have hpar : parameter V.D = toCompletion V.B (parameter V.B) :=
        ((toCompletion V.B).commutes (algebraMap S (Polynomial S) h)).symm
      rw [hpar]
      exact adicCompletion_principal_separated (parameter V.B)
    refine regular_of_mod_regular (parameter V.D) (coeff (Polynomial.C (qInt p.val)))
      (h_regular_D V) hsep V.rho (setup_rho_ker V) ?_
    have hr : V.rho (coeff (Polynomial.C (qInt p.val))) = (p.val : V.toPresentation.C) :=
      setup_rho_qInt V p.val
    rw [hr]
    exact V.toPresentation.prime_regular_C (OrderRing.onD V) p
  have hreg : Function.Injective (coeff (Polynomial.C (qInt 2 * qInt 3)) * ·) := by
    have hmul : (coeff (Polynomial.C (qInt 2 * qInt 3)) * ·) =
        (coeff (Polynomial.C (qInt 2)) * ·) ∘ (coeff (Polynomial.C (qInt 3)) * ·) := by
      ext z
      simp only [map_mul, Function.comp_apply, mul_assoc]
    rw [hmul]
    exact (hreg_prime ⟨2, Nat.prime_two⟩).comp (hreg_prime ⟨3, Nat.prime_three⟩)
  constructor
  · intro hy
    exact hreg (hy.trans hprod.symm)
  · rintro rfl
    exact hprod

/-- Paper: Complete Example I.1.4.2.3, p. 40. The two q-integer denominators differ by q². -/
theorem divided_cube_denominators : qInt 3 - qInt 2 = Polynomial.X ^ 2 := by
  simp only [qInt_eq_sum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, add_sub_cancel_left]

/-- Paper: Complete Example I.1.4.2.3, p. 40. At q = 1 the two first symbols give T³/2 − T³/3
in the integral PD envelope, whose sixfold multiple is T³. -/
theorem divided_cube_at_one (V : Setup (Polynomial S) S) (s : V.indices)
    (hx : V.x s = Polynomial.X) (hJ : V.toPresentation.J = Ideal.span {Polynomial.X})
    (ht : ∀ n : ℕ, n ≠ 0 → V.lambda.adams n Polynomial.X = Polynomial.X ^ n) :
    let t := V.rho (algebraMap (Polynomial S) V.D Polynomial.X)
    let u₂ := V.rho (V.factorToD ⟨2, Nat.prime_two⟩ (V.generator ⟨2, Nat.prime_two⟩ s))
    let u₃ := V.rho (V.factorToD ⟨3, Nat.prime_three⟩ (V.generator ⟨3, Nat.prime_three⟩ s))
    2 * u₂ = t ^ 2 ∧ 3 * u₃ = t ^ 3 ∧ 6 * (t * u₂ - u₃) = t ^ 3 := by
  intro t u₂ u₃
  have h2 : 2 * u₂ = t ^ 2 := by
    have h := congrArg V.rho (setup_mul_generator_D V ⟨2, Nat.prime_two⟩ s hx ht)
    rw [map_mul, map_pow] at h
    have hr : V.rho (algebraMap (Polynomial S) V.D (Polynomial.C (qInt 2))) =
        ((2 : ℕ) : V.toPresentation.C) := setup_rho_qInt V 2
    rw [hr, Nat.cast_ofNat] at h
    exact h
  have h3 : 3 * u₃ = t ^ 3 := by
    have h := congrArg V.rho (setup_mul_generator_D V ⟨3, Nat.prime_three⟩ s hx ht)
    rw [map_mul, map_pow] at h
    have hr : V.rho (algebraMap (Polynomial S) V.D (Polynomial.C (qInt 3))) =
        ((3 : ℕ) : V.toPresentation.C) := setup_rho_qInt V 3
    rw [hr, Nat.cast_ofNat] at h
    exact h
  refine ⟨h2, h3, ?_⟩
  calc 6 * (t * u₂ - u₃) = 3 * t * (2 * u₂) - 2 * (3 * u₃) := by ring
    _ = 3 * t * t ^ 2 - 2 * t ^ 3 := by rw [h2, h3]
    _ = t ^ 3 := by ring

/-- Paper: Complete Example I.1.4.2.3, p. 40. The one-equation toric presentation realizes
the hypotheses with T³ nonzero, also after (2,h)-adic completion. -/
theorem divided_cube_witness :
    ∃ (V : Setup (Polynomial S) S) (s : V.indices), V.indices = {0} ∧
      V.x s = Polynomial.X ∧ V.toPresentation.J = Ideal.span {Polynomial.X} ∧
      (∀ n : ℕ, n ≠ 0 → V.lambda.adams n Polynomial.X = Polynomial.X ^ n) ∧
      (algebraMap (Polynomial S) V.D Polynomial.X) ^ 3 ≠ 0 ∧
      (algebraMap (Polynomial S) (primeCompletion ⟨2, Nat.prime_two⟩ V.B) Polynomial.X) ^ 3 ≠ 0 := by
  obtain ⟨V, s, hidx, hx, hJ, hadams⟩ := toric_zero_setup
  obtain ⟨ψ, hψX⟩ := toric_zero_pdPoly_hom V hJ
  have hrhoX : V.rho (algebraMap (Polynomial S) V.D Polynomial.X) =
      algebraMap (Polynomial S) V.toPresentation.C Polynomial.X := by
    obtain ⟨e, he⟩ := V.rho_factors
    rw [he, RingHom.comp_apply]
    exact e.commutes Polynomial.X
  refine ⟨V, s, hidx, hx, hJ, hadams, ?_, toric_zero_X_cube_ne_zero_primeCompletion V hJ⟩
  intro h0
  have h1 : ψ (V.rho ((algebraMap (Polynomial S) V.D Polynomial.X) ^ 3)) = 0 := by
    rw [h0, map_zero, map_zero]
  rw [map_pow, hrhoX, map_pow, hψX] at h1
  have h6 := pdPoly_X_cube_repr
  rw [h1, map_zero, Finsupp.zero_apply] at h6
  omega

end Masullo.ADII
