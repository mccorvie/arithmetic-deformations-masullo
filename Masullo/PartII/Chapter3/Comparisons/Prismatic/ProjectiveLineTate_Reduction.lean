module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Scalars
public import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
import StacksFrontier.Homology.KFlat.Resolution
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-!
# Lifting a generator from a principal reduction

Complete, Theorem II.3.8.1.2, p. 207 (proof, derived Nakayama). Let `R` be noetherian and let
`φ : R → S` be surjective with kernel `(s)`, where `s` lies in the Jacobson radical and is either
zero or regular. If the cohomology of `W ∈ D(R)` is finite and `W ⊗ᴸ_R S` is concentrated in degree
`n`, where it is free of rank one over `S`, then `W` is concentrated in degree `n` and every lift of
a generator is a generator of a free module of rank one (`bijective_lift`).
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open CategoryTheory CategoryTheory.Limits ModuleCat
open Masullo.PartII.Chapter2
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open scoped TensorProduct Pointwise

attribute [local instance] HasDerivedCategory.standard

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

section Abstract

private theorem plk_assoc {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ : C} (a : X₀ ⟶ X₁)
    (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) :
    ((a ≫ b) ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by simp only [Category.assoc]

private theorem plk_paste {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ Y₁ Y₂ : C} (g : X₀ ⟶ X₁)
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₀ ⟶ Y₁) (m : Y₁ ⟶ X₂) (d : Y₁ ⟶ Y₂) (v : Y₂ ⟶ X₃)
    (h : g ≫ a = c ≫ m) (h' : m ≫ b = d ≫ v) : g ≫ a ≫ b = (c ≫ d) ≫ v := by
  rw [reassoc_of% h, h', Category.assoc]

end Abstract

section Kernel

private theorem plk_kernel (hφ : Function.Surjective φ) (s : R)
    (hs : RingHom.ker φ = Ideal.span {s})
    (L : ModuleCat.{u} R) (x : L) :
    (extendRestrictScalarsAdj.{u, u, u} φ).unit.app L x = 0 ↔ x ∈ s • (⊤ : Submodule R L) := by
  let := φ.toAlgebra
  let e : (R ⧸ RingHom.ker φ) ≃ₗ[R] S :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hφ).toLinearEquiv
  let q : (S ⊗[R] L) ≃ₗ[R] L ⧸ (RingHom.ker φ • (⊤ : Submodule R L)) :=
    (TensorProduct.congr e.symm (LinearEquiv.refl R L)).trans
      (TensorProduct.quotTensorEquivQuotSMul L (RingHom.ker φ))
  have he : e.symm 1 = Ideal.Quotient.mk _ 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (map_one φ).symm
  have hq : q ((1 : S) ⊗ₜ[R] x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul L (RingHom.ker φ) (e.symm 1 ⊗ₜ[R] x) = _
    rw [he]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  change ((1 : S) ⊗ₜ[R] x : S ⊗[R] L) = 0 ↔ _
  rw [← q.map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
    Submodule.ideal_span_singleton_smul]

private theorem plk_surjective (hφ : Function.Surjective φ) (L : ModuleCat.{u} R) :
    Function.Surjective ((extendRestrictScalarsAdj.{u, u, u} φ).unit.app L) := by
  let := φ.toAlgebra
  intro z
  change ∃ x : L, ((1 : S) ⊗ₜ[R] x : S ⊗[R] L) = z
  exact TensorProduct.mk_surjective R L S hφ z

end Kernel

section Triangle

/-- The reduction map from `W` to its derived extension of scalars. -/
private def plkUnit (W : DerivedCategory (ModuleCat.{u} R)) :
    W ⟶ (restrictScalars.{u} φ).mapDerivedCategory.obj ((derivedBaseChange φ).obj W) :=
  (totalDerivedExtensionScalars.{u, u, 0} φ).adjunction.unit.app W

/-- On a complex of flat modules the reduction map is surjective with kernel `s`. -/
private theorem plk_model (hφ : Function.Surjective φ) (s : R)
    (hs : RingHom.ker φ = Ideal.span {s}) (W : DerivedCategory (ModuleCat.{u} R)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (_ : ∀ i, Module.Flat R (P.X i))
      (e : DerivedCategory.Q.obj P ≅ W) (T : CochainComplex (ModuleCat.{u} R) ℤ) (ρ : P ⟶ T)
      (c : DerivedCategory.Q.obj T ≅
        (restrictScalars.{u} φ).mapDerivedCategory.obj ((derivedBaseChange φ).obj W)),
      (∀ i, Function.Surjective (ρ.f i)) ∧
      (∀ i (x : P.X i), ρ.f i x = 0 ↔ x ∈ s • (⊤ : Submodule R (P.X i))) ∧
      e.hom ≫ plkUnit φ W = DerivedCategory.Q.map ρ ≫ c.hom := by
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u}
    (DerivedCategory.Q.objPreimage W)
  let e : DerivedCategory.Q.obj P ≅ W :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso W
  let D := totalDerivedExtensionScalars.{u, u, 0} φ
  have hi := D.comparison_isIso_of_kFlat P hP
  let V := (restrictScalars.{u} φ).mapDerivedCategory
  have h₁ := @derivedExtensionScalarsAdjunction_unit_app.{u, u, 0} R S _ _ φ _ _ D.functor
    D.comparison D.isLeftDerived P
  have h₂ := D.adjunction.unit.naturality e.hom
  let a := V.mapIso (@asIso _ _ _ _ (D.comparison.app P) hi)
  let c := ((restrictScalars.{u} φ).mapDerivedCategoryFactors.symm.app _) ≪≫ a.symm ≪≫
    V.mapIso (D.functor.mapIso e)
  have := (extendRestrictScalarsAdj.{u, u, u} φ).left_adjoint_additive
  refine ⟨P, hf, e, _, ((extendRestrictScalarsAdj.{u, u, u} φ).mapHomologicalComplex
    (ComplexShape.up ℤ)).unit.app P, c, fun i => plk_surjective φ hφ (P.X i),
    fun i x => plk_kernel φ hφ s hs (P.X i) x, h₂.trans ?_⟩
  have h₃ := (Iso.eq_comp_inv a).mpr h₁
  refine (congrArg (· ≫ V.map (D.functor.map e.hom)) h₃).trans ?_
  exact plk_assoc _ _ _ _

/-- If `s = 0` the reduction map is an isomorphism. -/
private theorem plk_zero (hφ : Function.Surjective φ) (s : R)
    (hs : RingHom.ker φ = Ideal.span {s}) (h₀ : s = 0) (W : DerivedCategory (ModuleCat.{u} R)) :
    IsIso (plkUnit φ W) := by
  obtain ⟨P, -, e, T, ρ, c, h₁, h₂, h⟩ := plk_model φ hφ s hs W
  have (n : ℤ) : IsIso (ρ.f n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, h₁ n⟩
    have := (h₂ n x).mp hx
    rwa [h₀, zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] at this
  have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
  rw [← isIso_comp_left_iff e.hom, h]
  infer_instance

/-- If `s` is regular, multiplication by `s` and the reduction map fit in a triangle. -/
private theorem plk_triangle (hφ : Function.Surjective φ) (s : R)
    (hs : RingHom.ker φ = Ideal.span {s}) (hr : IsLeftRegular s)
    (W : DerivedCategory (ModuleCat.{u} R)) :
    ∃ δ, Triangle.mk (s • 𝟙 W) (plkUnit φ W) δ ∈
      distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  obtain ⟨P, hf, e, T, ρ, c, h₁, h₂, h⟩ := plk_model φ hφ s hs W
  let E := ShortComplex.mk (s • 𝟙 P) ρ (by
    ext n x
    exact (h₂ n _).mpr ⟨x, trivial, rfl⟩)
  have hE : E.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    have hreg : IsSMulRegular (P.X n) s :=
      Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg)
      ((ModuleCat.epi_iff_surjective _).mpr (h₁ n))
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, _, hy⟩ := (h₂ n x).mp hx
    exact ⟨y, hy⟩
  have ht := DerivedCategory.triangleOfSES_distinguished hE
  have hQ : DerivedCategory.Q.map (s • 𝟙 P) = s • 𝟙 _ := by
    rw [Functor.map_smul, DerivedCategory.Q.map_id]
  refine ⟨c.inv ≫ DerivedCategory.triangleOfSESδ hE ≫ e.hom⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ ht _ (Iso.symm (Triangle.isoMk _ _ e e c ?_ ?_ ?_))⟩
  · change DerivedCategory.Q.map (s • 𝟙 P) ≫ e.hom = e.hom ≫ (s • 𝟙 W)
    rw [hQ, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  · exact h.symm
  · exact (c.hom_inv_id_assoc _).symm

end Triangle

section Cohomology

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The reduction
`Hⁿ(W) → Hⁿ(W ⊗ᴸ_R S)` on cohomology, an `R`-linear map. -/
@[expose] def reductionMap (W : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj W ⟶ (restrictScalars.{u} φ).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).obj ((derivedBaseChange φ).obj W)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      ((totalDerivedExtensionScalars.{u, u, 0} φ).adjunction.unit.app W) ≫
    (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
      (restrictScalars.{u} φ) n).hom.app ((derivedBaseChange φ).obj W)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The reduction on cohomology is natural. -/
theorem reductionMap_naturality {W W' : DerivedCategory (ModuleCat.{u} R)} (g : W ⟶ W') (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map g ≫ reductionMap φ W' n =
      reductionMap φ W n ≫ (restrictScalars.{u} φ).map
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).map
          ((derivedBaseChange φ).map g)) := by
  have h₁ := (totalDerivedExtensionScalars.{u, u, 0} φ).adjunction.unit.naturality g
  have h₂ := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
    (restrictScalars.{u} φ) n).hom.naturality ((derivedBaseChange φ).map g)
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂
  refine plk_paste _ _ _ _ _ _ _ ?_ h₂
  exact ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map_comp _ _).symm.trans
    ((congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map h₁).trans
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map_comp _ _))

/-- The reduction map is semilinear. -/
theorem reductionMap_smul (W : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) (r : R)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj W) :
    (reductionMap φ W n).hom (r • x) = (show (DerivedCategory.homologyFunctor (ModuleCat.{u} S)
      n).obj ((derivedBaseChange φ).obj W) from φ r • (show (DerivedCategory.homologyFunctor
        (ModuleCat.{u} S) n).obj ((derivedBaseChange φ).obj W) from (reductionMap φ W n).hom x)) :=
  (reductionMap φ W n).hom.map_smul r x

private theorem plk_iso_bijective (W : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    Function.Bijective ((StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
      (restrictScalars.{u} φ) n).hom.app ((derivedBaseChange φ).obj W)) :=
  (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

private theorem plk_smul (s : R) (W : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj W) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map (s • 𝟙 W)).hom x = s • x := by
  have := DerivedCategory.homologyFunctor_linear (R := R) (C := ModuleCat.{u} R) n
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

variable {φ}

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). A class with zero reduction is divisible
by the generator of the kernel. -/
theorem exists_smul_of_reductionMap_eq_zero (hφ : Function.Surjective φ) {s : R}
    (hs : RingHom.ker φ = Ideal.span {s}) (W : DerivedCategory (ModuleCat.{u} R))
    (hr : s = 0 ∨ IsLeftRegular s) (n : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj W)
    (hx : (reductionMap φ W n).hom x = 0) : ∃ y, s • y = x := by
  have h₀ : ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map (plkUnit φ W)).hom x = 0 :=
    (plk_iso_bijective φ W n).1 (hx.trans (map_zero _).symm)
  rcases hr with h | h
  · have := plk_zero φ hφ s hs h W
    refine ⟨0, (smul_zero s).trans ?_⟩
    exact ((ConcreteCategory.isIso_iff_bijective ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} R) n).map (plkUnit φ W))).mp inferInstance).1 (h₀.trans (map_zero _).symm).symm
  · obtain ⟨δ, hδ⟩ := plk_triangle φ hφ s hs h W
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (DerivedCategory.HomologySequence.exact₂ _ hδ n) x h₀
    exact ⟨y, (plk_smul s W n y).symm.trans hy⟩

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The reduction is surjective on the
cohomology in degree `n` if the cohomology in the next degree vanishes. -/
theorem reductionMap_surjective (hφ : Function.Surjective φ) {s : R}
    (hs : RingHom.ker φ = Ideal.span {s}) (W : DerivedCategory (ModuleCat.{u} R))
    (hr : s = 0 ∨ IsLeftRegular s) (n : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (n + 1)).obj W)) :
    Function.Surjective (reductionMap φ W n) := by
  refine (plk_iso_bijective φ W n).2.comp ?_
  rcases hr with h | h
  · have := plk_zero φ hφ s hs h W
    exact ((ConcreteCategory.isIso_iff_bijective ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} R) n).map (plkUnit φ W))).mp inferInstance).2
  · obtain ⟨δ, hδ⟩ := plk_triangle φ hφ s hs h W
    intro z
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (DerivedCategory.HomologySequence.exact₃ _ hδ n (n + 1) rfl) z
      (congrArg (fun g => g.hom z) (h₁.eq_of_tgt _ 0))
    exact ⟨y, hy⟩

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). If the kernel is generated by a regular
element and the previous cohomology of the reduction vanishes, this element acts injectively. -/
theorem smul_eq_zero_of_reduction (hφ : Function.Surjective φ) {s : R}
    (hs : RingHom.ker φ = Ideal.span {s}) (W : DerivedCategory (ModuleCat.{u} R))
    (hr : IsLeftRegular s) (n : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).obj
      ((derivedBaseChange φ).obj W)))
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (n + 1)).obj W) (hx : s • x = 0) :
    x = 0 := by
  obtain ⟨δ, hδ⟩ := plk_triangle φ hφ s hs hr W
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (DerivedCategory.HomologySequence.exact₁ _ hδ n (n + 1) rfl) x
    ((plk_smul s W (n + 1) x).trans hx)
  have h₂ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
      ((restrictScalars.{u} φ).mapDerivedCategory.obj ((derivedBaseChange φ).obj W))) :=
    ((restrictScalars.{u} φ).map_isZero h₁).of_iso
      ((StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
        (restrictScalars.{u} φ) n).app _)
  have hz : DerivedCategory.HomologySequence.δ
      (Triangle.mk (s • 𝟙 W) (plkUnit φ W) δ) n (n + 1) rfl = 0 := h₂.eq_of_src _ _
  exact hy.symm.trans (congrArg (fun g => g.hom y) hz)

end Cohomology

section Nakayama

variable {φ}

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof, Nakayama). Finite cohomology vanishes in
every degree in which the cohomology of the reduction vanishes. -/
theorem isZero_of_reduction (hφ : Function.Surjective φ) {s : R}
    (hs : RingHom.ker φ = Ideal.span {s}) (W : DerivedCategory (ModuleCat.{u} R))
    (hr : s = 0 ∨ IsLeftRegular s) (hj : s ∈ Ring.jacobson R)
    (n : ℤ) (hf : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj W))
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).obj
      ((derivedBaseChange φ).obj W))) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj W) := by
  have h₀ := (restrictScalars.{u} φ).map_isZero h
  have ht : (⊤ : Submodule R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj W)) =
      ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {s}) _ hf.fg_top ?_
      ((Ideal.span_singleton_le_iff_mem _).mpr hj)
    intro x _
    obtain ⟨y, hy⟩ := exists_smul_of_reductionMap_eq_zero hφ hs W hr n x
      (congrArg (fun g => g.hom x) (h₀.eq_of_tgt (reductionMap φ W n) 0))
    exact hy ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) trivial
  have := (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top ht.symm)
  exact ModuleCat.isZero_of_subsingleton _

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof, derived Nakayama). Suppose the cohomology
of `W` is finite and the reduction of `W` has no cohomology in the degrees `n - 1` and `n + 1`. A
class in degree `n` whose reduction generates a free module of rank one over `S` generates a free
module of rank one over `R`. -/
theorem bijective_lift [IsNoetherianRing R] (hφ : Function.Surjective φ) {s : R}
    (hs : RingHom.ker φ = Ideal.span {s}) (W : DerivedCategory (ModuleCat.{u} R))
    (hr : s = 0 ∨ IsLeftRegular s)
    (hj : s ∈ Ring.jacobson R) (n : ℤ)
    (hf : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (n + 1)).obj W))
    (h₀ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).obj
      ((derivedBaseChange φ).obj W)))
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (n + 1)).obj W)
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u} S) (n + 1)).obj
      ((derivedBaseChange φ).obj W)) (hxy : (reductionMap φ W (n + 1)).hom x = y)
    (hy : Function.Bijective fun c : S => c • y) : Function.Bijective fun r : R => r • x := by
  have hI : Ideal.span {s} ≤ Ring.jacobson R :=
    (Ideal.span_singleton_le_iff_mem _).mpr hj
  have hred (r : R) : (reductionMap φ W (n + 1)).hom (r • x) = φ r • y :=
    (reductionMap_smul φ W (n + 1) r x).trans (congrArg (φ r • ·) hxy)
  constructor
  · refine (injective_iff_map_eq_zero (LinearMap.toSpanSingleton R _ x)).mpr fun r hrx => ?_
    let a := LinearMap.ker (LinearMap.toSpanSingleton R _ x)
    have ha : a = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {s}) a
        (IsNoetherian.noetherian a) (fun t ht => ?_) hI
      have ht' : t • x = 0 := ht
      have h₂ : φ t = 0 := hy.1 (by
        refine (hred t).symm.trans ?_
        rw [ht', map_zero]
        exact (zero_smul S y).symm)
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (hs ▸ (RingHom.mem_ker.mpr h₂))
      rcases hr with rfl | hr
      · rw [zero_mul]
        exact zero_mem _
      · refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) ?_
        exact smul_eq_zero_of_reduction hφ hs W hr n h₀ (q • x) ((mul_smul s q x).symm.trans ht')
    exact (Submodule.mem_bot R).mp (ha ▸ hrx)
  · have ht : (⊤ : Submodule R
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (n + 1)).obj W)) ≤
          Submodule.span R {x} := by
      refine Submodule.le_of_le_smul_of_le_jacobson hf.fg_top hI fun z _ => ?_
      obtain ⟨c, hc⟩ := hy.2 ((reductionMap φ W (n + 1)).hom z)
      obtain ⟨r, rfl⟩ := hφ c
      obtain ⟨w, hw⟩ := exists_smul_of_reductionMap_eq_zero hφ hs W hr (n + 1) (z - r • x) (by
        refine (map_sub _ _ _).trans (sub_eq_zero.mpr ?_)
        exact hc.symm.trans (hred r).symm)
      refine Submodule.mem_sup.mpr ⟨r • x,
        Submodule.smul_mem _ r (Submodule.mem_span_singleton_self x), s • w,
        Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) trivial, ?_⟩
      rw [hw, add_sub_cancel]
    intro z
    exact Submodule.mem_span_singleton.mp (ht (x := z) trivial)

end Nakayama

end Masullo.ADIV.ProjectiveLineTate
