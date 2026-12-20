module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Regular.SMul
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrincipalQuotient_Imports

/-! Principal quotient and regularity lemmas for Complete, (III.4.1.3.1), p. 308. -/

public section

noncomputable section

namespace Masullo.ADIII.FormalGroupDerivativeAux

section UnitComparison
open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped Pointwise TensorProduct
attribute [local instance] HasDerivedCategory.standard

section PrincipalQuotient

universe u

variable {S A : Type u} [CommRing S] [CommRing A] (q₀ : S →+* A) (h₀ : S)

private def fibre_extendQuotient :=
  (ModuleCat.extendScalars.{u,u,u} q₀).mapHomologicalComplex (ComplexShape.up ℤ)

private def fibre_restrictQuotient :=
  (ModuleCat.restrictScalars.{u,u,u} q₀).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The unit of extension and restriction of scalars along a coefficient map. -/
@[expose] def fibreAdjUnit :=
  (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q₀).unit

/-- The extension-of-scalars unit along a surjective map with principal kernel is a quotient map with the indicated kernel. -/
theorem fibre_unit_exact (surj : Function.Surjective q₀)
    (ker : RingHom.ker q₀ = Ideal.span {h₀}) (N : ModuleCat.{u} S) :
    Function.Exact (fun x : N ↦ h₀ • x) ((fibreAdjUnit q₀).app N) ∧
      Function.Surjective ((fibreAdjUnit q₀).app N) := by
  let : Algebra S A := q₀.toAlgebra
  let a : S →ₐ[S] A := Algebra.ofId S A
  have ha : Function.Surjective a := surj
  have hker : RingHom.ker a = Ideal.span {h₀} := ker
  let e := Ideal.quotientKerAlgEquivOfSurjective ha
  let E := (e.toLinearEquiv.rTensor N).symm.trans
    (TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a))
  have hj (x : N) : E ((fibreAdjUnit q₀).app N x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a)
      ((e.toLinearEquiv.symm.rTensor N) ((1 : A) ⊗ₜ[S] x)) = _
    rw [LinearEquiv.rTensor_tmul, show e.toLinearEquiv.symm (1 : A) = 1 from map_one e.symm,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hz : (fibreAdjUnit q₀).app N x = 0 ↔ E ((fibreAdjUnit q₀).app N x) = 0 :=
      ⟨fun h ↦ (congrArg E h).trans E.map_zero, fun h ↦ E.injective (h.trans E.map_zero.symm)⟩
    rw [hz, hj, Submodule.Quotient.mk_eq_zero, hker,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (E y)
    exact ⟨x, E.injective ((hj x).trans hx)⟩

private def fibre_quotientUnit (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    K ⟶ (fibre_restrictQuotient q₀).obj ((fibre_extendQuotient q₀).obj K) where
  f i := (fibreAdjUnit q₀).app (K.X i)
  comm' i j _ := ((fibreAdjUnit q₀).naturality (K.d i j)).symm

private theorem fibre_quotient_shortExact (surj : Function.Surjective q₀)
    (ker : RingHom.ker q₀ = Ideal.span {h₀})
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    ∃ w : (h₀ • 𝟙 K) ≫ fibre_quotientUnit q₀ K = 0,
      (ShortComplex.mk (h₀ • 𝟙 K) (fibre_quotientUnit q₀ K) w).ShortExact := by
  have w : (h₀ • 𝟙 K) ≫ fibre_quotientUnit q₀ K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((fibre_unit_exact q₀ h₀ surj ker (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hs⟩ := fibre_unit_exact q₀ h₀ surj ker (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs

-- Compare the multiplication triangles after restriction to the coefficient ring.
private theorem fibre_quasiIso_quotient (surj : Function.Surjective q₀)
    (ker : RingHom.ker q₀ = Ideal.span {h₀})
    {P K : CochainComplex (ModuleCat.{u} S) ℤ} (f : P ⟶ K) [QuasiIso f]
    (hP : ∀ i, IsSMulRegular (P.X i) h₀) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    QuasiIso ((fibre_extendQuotient q₀).map f) := by
  obtain ⟨wP, sP⟩ := fibre_quotient_shortExact q₀ h₀ surj ker P hP
  obtain ⟨wK, sK⟩ := fibre_quotient_shortExact q₀ h₀ surj ker K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (fibre_restrictQuotient q₀).map ((fibre_extendQuotient q₀).map f)
      comm₁₂ := by
        change f ≫ (h₀ • 𝟙 K) = (h₀ • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((fibreAdjUnit q₀).naturality (f.f i)).symm }
  have hf : IsIso (DerivedCategory.Q.map f) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars.{u,u,u} q₀)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hf hf)

-- Compare with a K-flat replacement with flat terms.
/-- Termwise extension of scalars computes derived extension along a principal regular quotient on regular terms. -/
theorem fibre_quotient_comparison_isIso (surj : Function.Surjective q₀)
    (ker : RingHom.ker q₀ = Ideal.span {h₀})
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h₀)
    (hr : IsRegular h₀) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,0} q₀
  obtain ⟨P, f, hP, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) h₀ :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular hr
  have hq := fibre_quasiIso_quotient q₀ h₀ surj ker f hreg hK
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral.{u,0,u} q₀).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) :=
    L.functor.map_isIso (DerivedCategory.Q.map f)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app K) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

-- Linearity of cohomology comes from the short-complex homology functor.
private instance fibre_homologyFunctorLinear (i : ℤ) :
    Functor.Linear S (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℤ) i) where
  map_smul f r := by
    change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} S) (ComplexShape.up ℤ) i).map
        (r • f)) = _
    rw [show (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} S)
      (ComplexShape.up ℤ) i).map (r • f) = r •
        (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} S)
          (ComplexShape.up ℤ) i).map f by rfl]
    apply ShortComplex.homologyMap_smul

private instance fibre_derivedHomologyFunctorLinear (i : ℤ) :
    Functor.Linear S (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i) :=
  let : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{u} S))
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℤ) i)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i) :=
    ⟨DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i⟩
  (Localization.functor_linear_iff (DerivedCategory.Q (C := ModuleCat.{u} S))
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)) S
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℤ) i)
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i)).mp inferInstance

private theorem fibre_homology_quotient_unit (surj : Function.Surjective q₀)
    (ker : RingHom.ker q₀ = Ideal.span {h₀})
    (K : CochainComplex (ModuleCat.{u} S) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) h₀) (hr : IsRegular h₀)
    :
    let L := totalDerivedExtensionScalars.{u,u,0} q₀
    let η := (@derivedExtensionScalarsAdjunction.{u,u,0} S A _ _ q₀ _ _ L.functor L.comparison L.isLeftDerived).unit
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0
    Function.Exact (fun x : H.obj (DerivedCategory.Q.obj K) ↦ h₀ • x)
      (H.map (η.app (DerivedCategory.Q.obj K))) ∧
    (IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 1).obj
      (DerivedCategory.Q.obj K)) h₀ → Function.Surjective (H.map (η.app (DerivedCategory.Q.obj K)))) := by
  let L := totalDerivedExtensionScalars.{u,u,0} q₀
  let U := ModuleCat.restrictScalars.{u} q₀
  let η := (@derivedExtensionScalarsAdjunction.{u,u,0} S A _ _ q₀ _ _ L.functor L.comparison L.isLeftDerived).unit
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0
  let Z := DerivedCategory.Q.obj K
  obtain ⟨w, hs⟩ := fibre_quotient_shortExact q₀ h₀ surj ker K hK
  let tri := DerivedCategory.triangleOfSES hs
  have ht := DerivedCategory.triangleOfSES_distinguished hs
  have hs₁ (i : ℤ) :
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).map tri.mor₁ =
        h₀ • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj Z) := by
    dsimp only [tri, DerivedCategory.triangleOfSES, Pretriangulated.Triangle.mk, ShortComplex.mk]
    rw [Functor.map_smul, DerivedCategory.Q.map_id, Functor.map_smul,
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).map_id]
  have hex : Function.Exact (H.map tri.mor₁) (H.map tri.mor₂) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (DerivedCategory.HomologySequence.exact₂ tri ht 0)
  have hmono (hH : IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 1).obj Z) h₀) : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 1).map tri.mor₁) := by
    rw [hs₁, ModuleCat.mono_iff_injective]
    exact hH
  have hep (hH : IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 1).obj Z) h₀) : Epi (H.map tri.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff tri ht 0 1 (by decide)).mpr
      ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff tri ht 0 1 (by decide)).mp (hmono hH))
  have hi : IsIso (L.comparison.app K) := fibre_quotient_comparison_isIso q₀ h₀ surj ker K hK hr
  let e : tri.obj₃ ≅ U.mapDerivedCategory.obj (L.functor.obj Z) :=
    (U.mapDerivedCategoryFactors.app ((fibre_extendQuotient q₀).obj K)).symm ≪≫
    (U.mapDerivedCategory.mapIso (asIso (L.comparison.app K))).symm
  have he : η.app Z = tri.mor₂ ≫ e.hom := by
    exact @derivedExtensionScalarsAdjunction_unit_app_eq.{u,u,0} S A _ _ q₀ _ _
      L.functor L.comparison L.isLeftDerived K hi
  have he' : H.map (η.app Z) = H.map tri.mor₂ ≫ H.map e.hom := by
    exact (congrArg H.map he).trans (H.map_comp tri.mor₂ e.hom)
  change Function.Exact _ (H.map (η.app Z)) ∧ (_ → Function.Surjective (H.map (η.app Z)))
  rw [he']
  have heBij := ConcreteCategory.bijective_of_isIso (H.map e.hom)
  refine ⟨fun x ↦ ?_, fun hH ↦ heBij.surjective.comp ((ModuleCat.epi_iff_surjective _).mp (hep hH))⟩
  change (H.map e.hom) ((H.map tri.mor₂) x) = 0 ↔ _
  have hzero : (H.map e.hom) ((H.map tri.mor₂) x) = 0 ↔ (H.map tri.mor₂) x = 0 :=
    ⟨fun hh ↦ heBij.injective (hh.trans (map_zero _).symm),
      fun hh ↦ by rw [hh, map_zero]⟩
  have hm : ∀ y : H.obj Z, H.map tri.mor₁ y = h₀ • y := by
    intro y
    exact congrArg (fun f : H.obj Z ⟶ H.obj Z ↦ f y) (hs₁ 0)
  exact hzero.trans ((hex x).trans ⟨fun ⟨y, hy⟩ ↦ ⟨y, (hm y).symm.trans hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, (hm y).trans hy⟩⟩)

private theorem transport_unit {U V W Y : ModuleCat.{u} S} (f : U ⟶ V) (g : W ⟶ Y)
    (a : U ⟶ W) (b : V ⟶ Y) [IsIso a] [IsIso b] (comm : a ≫ g = f ≫ b)
    (hex : Function.Exact (fun x : U ↦ h₀ • x) f) :
    Function.Exact (fun x : W ↦ h₀ • x) g ∧
      (Function.Surjective f → Function.Surjective g) := by
  have ha := ConcreteCategory.bijective_of_isIso a
  have hb := ConcreteCategory.bijective_of_isIso b
  have e (x : U) : g (a x) = b (f x) :=
    congrArg (fun h : U ⟶ Y ↦ h x) comm
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := ha.surjective x
    have hz : b (f x) = 0 ↔ f x = 0 :=
      ⟨fun h ↦ hb.injective (h.trans b.hom.map_zero.symm),
        fun h ↦ (congrArg b.hom h).trans b.hom.map_zero⟩
    rw [e, hz, hex x]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨a y, (map_smul a.hom h₀ y).symm⟩
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := ha.surjective z
      exact ⟨y, ha.injective ((map_smul a.hom h₀ y).trans hz)⟩
  · intro hf y
    obtain ⟨v, rfl⟩ := hb.surjective y
    obtain ⟨u, rfl⟩ := hf v
    exact ⟨a u, e u⟩

/-- The derived extension and restriction of scalars unit. -/
def fibreDerivedUnit :
    𝟭 (DerivedCategory (ModuleCat.{u} S)) ⟶
      (totalDerivedExtensionScalars.{u,u,0} q₀).functor ⋙
        (ModuleCat.restrictScalars.{u} q₀).mapDerivedCategory :=
  let L := totalDerivedExtensionScalars.{u,u,0} q₀
  (@derivedExtensionScalarsAdjunction.{u,u,0} S A _ _ q₀ _ _ L.functor L.comparison
    L.isLeftDerived).unit

/-- The multiplication triangle identifies the kernel on degree-zero cohomology and gives surjectivity when degree-one cohomology is regular. -/
theorem derived_unit_exact (surj : Function.Surjective q₀)
    (ker : RingHom.ker q₀ = Ideal.span {h₀}) (hr : IsRegular h₀)
    (Z : DerivedCategory (ModuleCat.{u} S)) :
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0
    let f := H.map ((fibreDerivedUnit q₀).app Z)
    Function.Exact (fun x : H.obj Z ↦ h₀ • x) f ∧
      (IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 1).obj Z) h₀ →
        Function.Surjective f) := by
  obtain ⟨P, p, _, flat, hp, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u,u} (DerivedCategory.Q.objPreimage Z)
  let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Z
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0
  let H' := DerivedCategory.homologyFunctor (ModuleCat.{u} S) 1
  let L := (totalDerivedExtensionScalars.{u,u,0} q₀).functor ⋙
    (ModuleCat.restrictScalars.{u} q₀).mapDerivedCategory
  let η := fibreDerivedUnit q₀
  have hP (i : ℤ) : IsSMulRegular (P.X i) h₀ :=
    let := flat i
    Module.Flat.isSMulRegular_of_isRegular hr
  obtain ⟨hex, hsur⟩ := fibre_homology_quotient_unit q₀ h₀ surj ker P hP hr
  have hn : H.map e.hom ≫ H.map (η.app Z) =
      H.map (η.app (DerivedCategory.Q.obj P)) ≫ H.map (L.map e.hom) := by
    rw [← H.map_comp, ← H.map_comp]
    exact H.congr_map (η.naturality e.hom)
  obtain ⟨he, hs⟩ := transport_unit h₀ _ _ _ _ hn hex
  exact ⟨he, fun h ↦ hs (hsur (((H'.mapIso e).toLinearEquiv.isSMulRegular_congr h₀).mpr h))⟩

end PrincipalQuotient

end UnitComparison

section QuotientComparison
open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped Pointwise TensorProduct
attribute [local instance] HasDerivedCategory.standard

section PrincipalQuotient

universe u

variable {S : Type u} [CommRing S] (h₀ : S)

local notation "J" => Ideal.span (Singleton.singleton h₀ : Set S)
local notation "q₀" => Ideal.Quotient.mk J

private def extendQuotient :=
  (ModuleCat.extendScalars.{u,u,u} q₀).mapHomologicalComplex (ComplexShape.up ℤ)

private def quotientAdjUnit :=
  (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q₀).unit

private theorem quotient_unit_exact (N : ModuleCat.{u} S) :
    Function.Exact (fun x : N ↦ h₀ • x) ((quotientAdjUnit h₀).app N) ∧
      Function.Surjective ((quotientAdjUnit h₀).app N) :=
  fibre_unit_exact q₀ h₀ Ideal.Quotient.mk_surjective Ideal.mk_ker N

private theorem quotient_comparison_isIso
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h₀)
    (hr : IsRegular h₀) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app K) :=
  fibre_quotient_comparison_isIso q₀ h₀ Ideal.Quotient.mk_surjective Ideal.mk_ker K hK hr

section PrincipalKernel

variable {T M N : Type*} [CommRing T] [AddCommGroup M] [AddCommGroup N]
  [Module T M] [Module T N]

/-- Membership in a power of a principal ideal times a module is divisibility by the corresponding scalar power. -/
theorem mem_principal_pow (h : T) (n : ℕ) (x : M) :
    x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule T M) ↔ ∃ y : M, x = h ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, eq_comm]

private theorem kernel_saturated (h : T) (d : M →ₗ[T] N) (hr : IsSMulRegular N h)
    (x : LinearMap.ker d) (n : ℕ) :
    x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule T (LinearMap.ker d)) ↔
      (x : M) ∈ (Ideal.span {h} ^ n • ⊤ : Submodule T M) := by
  rw [mem_principal_pow, mem_principal_pow]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    have he : h ^ n • d y = h ^ n • (0 : N) := by
      rw [← map_smul, ← hy, smul_zero]
      exact LinearMap.mem_ker.mp x.property
    have hdy : d y = 0 := hr.pow n he
    exact ⟨⟨y, LinearMap.mem_ker.mpr hdy⟩, Subtype.ext hy⟩

private theorem complete_kernel (h : T) (d : M →ₗ[T] N) (hr : IsSMulRegular N h)
    [IsAdicComplete (Ideal.span {h}) M] [IsHausdorff (Ideal.span {h}) N] :
    IsAdicComplete (Ideal.span {h}) (LinearMap.ker d) := by
  let I := Ideal.span {h}
  let K := LinearMap.ker d
  refine { toIsHausdorff := IsHausdorff.of_injective I K.subtype K.injective_subtype
           toIsPrecomplete := ⟨?_⟩ }
  intro x hx
  let y (n : ℕ) : M := (x n : M)
  have hy {m n : ℕ} (hmn : m ≤ n) : y m ≡ y n [SMOD (I ^ m • ⊤ : Submodule T M)] :=
    SModEq.sub_mem.mpr ((kernel_saturated h d hr (x m - x n) m).mp
      (SModEq.sub_mem.mp (hx hmn)))
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I M) @hy
  have hz₀ : d z = 0 := by
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    obtain ⟨a, ha⟩ := (mem_principal_pow h n _).mp (SModEq.sub_mem.mp (hz n).symm)
    have hdy : d (y n) = 0 := LinearMap.mem_ker.mp (x n).property
    apply SModEq.sub_mem.mpr
    apply (mem_principal_pow h n _).mpr
    exact ⟨d a, by rw [← hdy, ← map_sub, ha, map_smul]⟩
  let k : K := ⟨z, LinearMap.mem_ker.mpr hz₀⟩
  exact ⟨k, fun n ↦ SModEq.sub_mem.mpr
    ((kernel_saturated h d hr (x n - k) n).mpr (SModEq.sub_mem.mp (hz n)))⟩

end PrincipalKernel

private theorem shortComplex_complete (C : ShortComplex (ModuleCat.{u} S))
    (hf : C.f = 0) (h : S) (hr : IsSMulRegular C.X₂ h) (hr' : IsSMulRegular C.X₃ h)
    (hc : IsAdicComplete (Ideal.span {h}) C.X₂) (hs : IsHausdorff (Ideal.span {h}) C.X₃) :
    IsAdicComplete (Ideal.span {h}) C.homology ∧ IsSMulRegular C.homology h := by
  let e : ModuleCat.of S (LinearMap.ker C.g.hom) ≅ C.homology :=
    C.moduleCatCyclesIso.symm ≪≫ C.asIsoHomologyπ hf
  have : IsAdicComplete (Ideal.span {h}) (LinearMap.ker C.g.hom) :=
    complete_kernel h C.g.hom hr'
  exact ⟨IsAdicComplete.of_linearEquiv e.toLinearEquiv,
    (e.toLinearEquiv.isSMulRegular_congr h).mp (IsSMulRegular.submodule _ h hr)⟩

section CompletePrincipalImage
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
  (h s : S)

private theorem complete_principal_image [IsAdicComplete (Ideal.span {h}) M]
    (f : M →ₗ[S] N) (hex : Function.Exact (fun a : M ↦ s • a) f)
    (hsur : Function.Surjective f)
    (hs : ∀ n : ℕ, ∀ x : M, s • x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S M) →
      x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S M)) :
    IsAdicComplete (Ideal.span {h}) N := by
  let I := Ideal.span {h}
  have hpre : IsPrecomplete I N := by
    apply (AdicCompletion.of_surjective_iff (I := I) (M := N)).mp
    have hd : Function.Surjective ((I • ⊤ : Submodule S N).mkQ ∘ₗ f) :=
      (Submodule.mkQ_surjective _).comp hsur
    intro y
    obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective_of_mkQ_comp_surjective hd y
    obtain ⟨z, rfl⟩ := AdicCompletion.of_surjective I M x
    exact ⟨f z, (AdicCompletion.map_of I f z).symm⟩
  refine { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := hpre }
  intro y hy
  obtain ⟨z, rfl⟩ := hsur y
  have ha (n : ℕ) : ∃ a : M, z ≡ s • a [SMOD (I ^ n • ⊤ : Submodule S M)] := by
    obtain ⟨w, hw⟩ := (mem_principal_pow h n _).mp (SModEq.zero.mp (hy n))
    obtain ⟨v, rfl⟩ := hsur w
    obtain ⟨a, ea⟩ := (hex (z - h ^ n • v)).mp (by rw [map_sub, map_smul, hw, sub_self])
    refine ⟨a, SModEq.sub_mem.mpr ((mem_principal_pow h n _).mpr ⟨v, ?_⟩)⟩
    have ea₁ : s • a = z - h ^ n • v := ea
    rw [ea₁, sub_sub_cancel]
  choose a ha' using ha
  have hac {m n : ℕ} (hmn : m ≤ n) : a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule S M)] := by
    apply SModEq.sub_mem.mpr
    apply hs
    rw [smul_sub]
    exact SModEq.sub_mem.mp ((ha' m).symm.trans
      (SModEq.mono (Submodule.pow_smul_top_le I M hmn) (ha' n)))
  obtain ⟨w, hw⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I M) @hac
  refine (hex z).mpr ⟨w, ?_⟩
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  exact ((ha' n).trans ((hw n).smul s)).symm

private theorem regular_principal_image (f : M →ₗ[S] N)
    (hex : Function.Exact (fun a : M ↦ s • a) f) (hsur : Function.Surjective f)
    (hr : IsSMulRegular M h)
    (hs : ∀ n : ℕ, ∀ x : M, s • x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S M) →
      x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S M)) :
    IsSMulRegular N h := by
  have hzero (y : N) (hy : h • y = 0) : y = 0 := by
    obtain ⟨x, rfl⟩ := hsur y
    obtain ⟨a, ha⟩ := (hex (h • x)).mp ((map_smul f h x).trans hy)
    obtain ⟨b, hb⟩ := (mem_principal_pow h 1 a).mp (hs 1 a
      ((mem_principal_pow h 1 _).mpr ⟨x, by rw [pow_one]; exact ha⟩))
    rw [pow_one] at hb
    refine (hex x).mpr ⟨b, hr ?_⟩
    exact (smul_comm h s b).trans (hb ▸ ha)
  intro x y he
  exact sub_eq_zero.mp (hzero (x-y) ((smul_sub _ _ _).trans (sub_eq_zero.mpr he)))

private theorem regular_of_adic_regular [IsHausdorff (Ideal.span {h}) M]
    (hs : ∀ n : ℕ, ∀ x : M, s • x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S M) →
      x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S M)) :
    IsSMulRegular M s := by
  intro x y he
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {h})).mpr
  intro n
  apply SModEq.sub_mem.mpr
  apply hs
  rw [smul_sub, sub_eq_zero.mpr he]
  exact Submodule.zero_mem _

end CompletePrincipalImage

private theorem extension_complete (h : S) (N : ModuleCat.{u} S)
    [IsAdicComplete (Ideal.span {h}) N] (hr : IsSMulRegular N h)
    (hs : ∀ n : ℕ, ∀ x : N, h₀ • x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S N) →
      x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S N)) :
    let E := (ModuleCat.extendScalars.{u,u,u} q₀).obj N
    IsAdicComplete (Ideal.span {q₀ h}) E ∧ IsSMulRegular E (q₀ h) := by
  let E := (ModuleCat.extendScalars.{u,u,u} q₀).obj N
  let Y := (ModuleCat.restrictScalars.{u,u,u} q₀).obj E
  let f : N →ₗ[S] Y := ((quotientAdjUnit h₀).app N).hom
  obtain ⟨hex, hsur⟩ := quotient_unit_exact h₀ N
  have hc : IsAdicComplete (Ideal.span {h}) Y := complete_principal_image h h₀ f hex hsur hs
  have : IsScalarTower S (S ⧸ J) Y := ⟨fun r t m ↦ by
    rw [Algebra.smul_def]
    exact mul_smul (q₀ r) t (show E from m)⟩
  exact ⟨(IsAdicComplete.span_algebraMap_iff (S := S ⧸ J) (M := Y) h).mpr hc,
    regular_principal_image h h₀ f hex hsur hr hs⟩

/-- Degree-zero cohomology of a principal quotient complex is complete and regular under the termwise hypotheses. -/
theorem quotientH0_complete (h : S)
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (hf : (K.sc 0).f = 0)
    (hs : IsRegular h₀)
    (hc : ∀ i, IsAdicComplete (Ideal.span {h}) (K.X i))
    (hr : ∀ i, IsSMulRegular (K.X i) h)
    (hd : ∀ i (n : ℕ) (x : K.X i),
      h₀ • x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S (K.X i)) →
      x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S (K.X i)))
    {Z : DerivedCategory (ModuleCat.{u} S)} (eZ : Z ≅ DerivedCategory.Q.obj K) :
    let E := (DerivedCategory.homologyFunctor (ModuleCat.{u} (S ⧸ J)) 0).obj
      ((totalDerivedExtensionScalars.{u,u,0} q₀).functor.obj Z)
    IsAdicComplete (Ideal.span {q₀ h}) E ∧ IsSMulRegular E (q₀ h) := by
  let L := totalDerivedExtensionScalars.{u,u,0} q₀
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (S ⧸ J)) 0
  let F := ModuleCat.extendScalars.{u,u,u} q₀
  let P := (extendQuotient h₀).obj K
  have hK (i : ℤ) : IsSMulRegular (K.X i) h₀ := by
    have := hc i
    exact regular_of_adic_regular h h₀ (hd i)
  have hP (i : ℤ) : IsAdicComplete (Ideal.span {q₀ h}) (P.X i) ∧
      IsSMulRegular (P.X i) (q₀ h) := by
    have := hc i
    exact extension_complete h₀ h (K.X i) (hr i) (hd i)
  have hpf : (P.sc 0).f = 0 :=
    (congrArg F.map hf).trans (F.map_zero _ _)
  obtain ⟨hc₀, hr₀⟩ := hP 0
  obtain ⟨hc₁, hr₁⟩ := hP ((ComplexShape.up ℤ).next 0)
  obtain ⟨hpc, hpr⟩ := shortComplex_complete (P.sc 0) hpf (q₀ h) hr₀ hr₁ hc₀ hc₁.toIsHausdorff
  have : IsIso (L.comparison.app K) := quotient_comparison_isIso h₀ K hK hs
  let e : H.obj (L.functor.obj Z) ≅ (P.sc 0).homology :=
    H.mapIso (L.functor.mapIso eZ) ≪≫ H.mapIso (asIso (L.comparison.app K)) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (S ⧸ J)) 0).app P
  exact ⟨IsAdicComplete.of_linearEquiv e.toLinearEquiv.symm,
    (e.toLinearEquiv.isSMulRegular_congr _).mpr hpr⟩

end PrincipalQuotient
section Saturated

universe u
variable {S : Type u} [CommRing S]

/-- A boundary equation modulo one scalar can be adjusted by a multiple of a second scalar. -/
@[expose] def Adjustable (s h : S) {U V : ModuleCat.{u} S} (f : U ⟶ V) : Prop :=
  ∀ (x : U) (y z : V), f.hom x - h • y = s • z →
    ∃ (a : U) (b : V), f.hom (x - h • a) = s • b

private theorem adjustable_extend (s h : S) (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (ha : Adjustable s h (K.d 0 1)) :
    Adjustable s h ((K.extend ComplexShape.embeddingUpNat).d 0 1) := by
  let e := ComplexShape.embeddingUpNat
  let a := (K.extendXIso e (i := 0) (i' := 0) rfl).toLinearEquiv
  let b := (K.extendXIso e (i := 1) (i' := 1) rfl).toLinearEquiv
  have he (x : (K.extend e).X 0) :
      b (((K.extend e).d 0 1).hom x) = (K.d 0 1).hom (a x) := by
    rw [K.extend_d_eq e (i := 0) (j := 1) (i' := (0 : ℤ)) (j' := (1 : ℤ)) rfl rfl]
    exact b.apply_symm_apply ((K.d 0 1).hom (a x))
  intro x y z hx
  have hd := congrArg b hx
  rw [map_sub, map_smul, map_smul, he] at hd
  obtain ⟨u, v, hu⟩ := ha _ _ _ hd
  refine ⟨a.symm u, b.symm v, b.injective ?_⟩
  rw [he, map_sub, map_smul, a.apply_symm_apply, map_smul, b.apply_symm_apply, hu]

private theorem homology_regular (s : S) (K : ShortComplex (ModuleCat.{u} S))
    (hs : ∀ (x : K.X₁) (y : K.X₂), K.f.hom x = s • y → ∃ a, K.f.hom a = y) :
    IsSMulRegular K.homology s := by
  have ho : IsSMulRegular K.opcycles s := by
    intro x y he
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective K.pOpcycles).mp inferInstance x
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective K.pOpcycles).mp inferInstance y
    have hz : K.pOpcycles.hom (s • (a-b)) = 0 := by
      rw [map_smul, map_sub, smul_sub]
      exact sub_eq_zero.mpr he
    obtain ⟨c, hc⟩ := (K.moduleCat_pOpcycles_eq_zero_iff _).mp hz
    exact (K.moduleCat_pOpcycles_eq_iff a b).mpr (hs c (a-b) hc)
  intro x y hxy
  apply (ModuleCat.mono_iff_injective K.homologyι).mp inferInstance
  apply ho
  exact ((map_smul K.homologyι.hom s x).symm.trans
    (congrArg K.homologyι.hom hxy)).trans (map_smul K.homologyι.hom s y)

variable (s param : S)
local notation "J" => Ideal.span (Singleton.singleton s : Set S)
local notation "q" => Ideal.Quotient.mk J

private theorem quotient_adjustable {U V : ModuleCat.{u} S} (f : U ⟶ V)
    (ha : Adjustable s param f) (hr : IsSMulRegular ((ModuleCat.extendScalars.{u,u,u} q).obj V) (q param))
    (x : (ModuleCat.extendScalars.{u,u,u} q).obj U) (y : (ModuleCat.extendScalars.{u,u,u} q).obj V) (he : ((ModuleCat.extendScalars.{u,u,u} q).map f).hom x = q param • y) :
    ∃ a, ((ModuleCat.extendScalars.{u,u,u} q).map f).hom a = y := by
  let E := ModuleCat.extendScalars.{u,u,u} q
  let R := ModuleCat.restrictScalars.{u} q
  let α : U →ₗ[S] R.obj (E.obj U) := ((quotientAdjUnit s).app U).hom
  let β : V →ₗ[S] R.obj (E.obj V) := ((quotientAdjUnit s).app V).hom
  obtain ⟨a₀, ha'⟩ := (quotient_unit_exact s U).2 x
  obtain ⟨b₀, hb'⟩ := (quotient_unit_exact s V).2 y
  let a : U := a₀
  let b : V := b₀
  have ha₀ : (α a : E.obj U) = x := ha'
  have hb₀ : (β b : E.obj V) = y := hb'
  have comm (a : U) : β (f.hom a) = (E.map f).hom (α a) :=
    congrArg (fun t : U ⟶ R.obj (E.obj V) ↦ t.hom a) ((quotientAdjUnit s).naturality f)
  have hz : β (f.hom a - param • b) = 0 := by
    rw [map_sub, map_smul, sub_eq_zero, comm]
    exact ((congrArg (E.map f).hom ha₀).trans he).trans
      (congrArg (fun v : E.obj V ↦ q param • v) hb₀.symm)
  obtain ⟨c, hc⟩ := ((quotient_unit_exact s V).1 _).mp hz
  obtain ⟨u,v,hu⟩ := ha _ _ _ hc.symm
  have hu' : β (f.hom (a - param • u)) = 0 :=
    ((quotient_unit_exact s V).1 _).mpr ⟨v, hu.symm⟩
  rw [map_sub f.hom, map_smul f.hom, map_sub β, map_smul β, sub_eq_zero,
    comm, comm] at hu'
  refine ⟨α u, hr ?_⟩
  exact hu'.symm.trans ((congrArg (E.map f).hom ha₀).trans he)

/-- Adjustment of the first differential implies regularity on degree-one cohomology after the principal quotient. -/
theorem quotientH1_regular
    (K : CochainComplex (ModuleCat.{u} S) ℕ) (ha : Adjustable s param (K.d 0 1))
    (hs : IsRegular s)
    (hc : ∀ i, IsAdicComplete (Ideal.span {param}) ((K.extend ComplexShape.embeddingUpNat).X i))
    (hr : ∀ i, IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) param)
    (hd : ∀ i (n : ℕ) (x : (K.extend ComplexShape.embeddingUpNat).X i),
      s • x ∈ (Ideal.span {param} ^ n • ⊤ : Submodule S ((K.extend ComplexShape.embeddingUpNat).X i)) →
      x ∈ (Ideal.span {param} ^ n • ⊤ : Submodule S ((K.extend ComplexShape.embeddingUpNat).X i)))
    {Z : DerivedCategory (ModuleCat.{u} S)}
    (eZ : Z ≅ DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) :
    IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} (S ⧸ J)) 1).obj
      ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj Z)) (q param) := by
  let K' := K.extend ComplexShape.embeddingUpNat
  let L := totalDerivedExtensionScalars.{u,u,0} q
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (S ⧸ J)) 1
  let P := (extendQuotient s).obj K'
  have hK (i : ℤ) : IsSMulRegular (K'.X i) s := by
    have := hc i
    exact regular_of_adic_regular param s (hd i)
  have : IsIso (L.comparison.app K') := quotient_comparison_isIso s K' hK hs
  let e : H.obj (L.functor.obj Z) ≅ (P.sc' 0 1 2).homology :=
    H.mapIso (L.functor.mapIso eZ) ≪≫ H.mapIso (asIso (L.comparison.app K')) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (S ⧸ J)) 1).app P ≪≫
      P.homologyIsoSc' 0 1 2 (by simp) (by simp)
  have := hc 1
  have hr' := (extension_complete s param (K'.X 1) (hr 1) (hd 1)).2
  exact (e.toLinearEquiv.isSMulRegular_congr _).mpr (homology_regular _ (P.sc' 0 1 2)
    (quotient_adjustable s param (K'.d 0 1) (adjustable_extend s param K ha) hr'))

end Saturated

end QuotientComparison

end Masullo.ADIII.FormalGroupDerivativeAux
