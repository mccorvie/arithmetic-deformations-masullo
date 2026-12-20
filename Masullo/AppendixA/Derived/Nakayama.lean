module

public import Masullo.AppendixA.Preparations.AffineLine
public import Masullo.AppendixA.CorrectedPowers.RecursiveLaws
public import Masullo.AppendixA.Derived.CompletionModel
public import StacksFrontier.Homology.DerivedComplete
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.TermFunctorExactness
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Masullo.AppendixA.Derived.Nakayama_Imports

/-! Complete, Appendix A.

ADI v1, §2 (pp. 4–9). This module collects §§2.1–2.3 and finishes
§2.4 with derived Nakayama and the sixth cyclotomic polynomial. -/

public section
noncomputable section
namespace Masullo.ADI
open Masullo.ADII CategoryTheory CategoryTheory.Limits CochainComplex
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ

universe u
namespace Derived
variable (K : CochainComplex (ModuleCat.{u} S) ℤ)

/-! The comparison map in Definition 2.4.1 uses the cone tower in Sec2f. -/

section

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

private theorem hIdeal_base_eq : hIdeal S = Ideal.span {h} := by
  simp only [hIdeal, Algebra.algebraMap_self_apply]

private theorem principalDifference_eq (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    CompletionSequences.complexDifference S (PrincipalTorsionTower.principalComplexSystem S h K) =
      oneMinusShift K := by
  apply Pi.hom_ext
  intro m
  rw [CompletionSequences.complexDifference, Pi.lift_comp_π,
    Functor.ofOpSequence_map_homOfLE_succ]
  exact (oneMinusShift_π K m).symm

private theorem isIso_cocone_lift_congr {K P : CochainComplex (ModuleCat.{u} S) ℤ}
    (f g : P ⟶ P) (e : f = g) (a b : K ⟶ P) (hab : a = b)
    (hf : a ≫ f = 0) (hg : b ≫ g = 0) :
    IsIso (DerivedCategory.Q.map (mappingCocone.lift f a 0
      (by rw [hf, HomComplex.Cochain.ofHom_zero, HomComplex.δ_zero, add_zero]))) ↔
    IsIso (DerivedCategory.Q.map (mappingCocone.lift g b 0
      (by rw [hg, HomComplex.Cochain.ofHom_zero, HomComplex.δ_zero, add_zero]))) := by
  subst g
  subst b
  rfl

/-- Paper: Complete Definition A.2.4.1 and Lemma A.2.4.2, p. 465. The explicit completeness
condition of Definition A.2.4.1 (the Milnor/cone-tower comparison `K → R lim K ⊗ᴸ S/hᵐ` being an
isomorphism) holds exactly when the image of `K` in the derived category is derived `h`-complete
in the sense of Stacks. The Stacks comparison identifies the two completion units in the
derived category. -/
theorem complete_iff_derivedComplete (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    Complete K ↔ IsDerivedComplete (hIdeal S) (DerivedCategory.Q.obj K) := by
  let family : Fin 1 → S := fun _ ↦ h
  let tensor := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct (ULift.{u} S)
  let P : ObjectProperty (DerivedCategory (ModuleCat.{u} S)) :=
    fun X ↦ IsDerivedComplete (Ideal.span {h}) X
  have hex : ∃ L : _ ⥤ P.FullSubcategory, Nonempty (L ⊣ P.ι) := by
    obtain ⟨L, hL, _⟩ := AdicKoszulAdjunction.koszulPowerDerivedLimit_isLeftAdjoint S family tensor
    have hf : Set.range family = {h} := Set.range_const
    have hex' := show ∃ F, Nonempty (F ⊣ _) from ⟨L, hL⟩
    rw [hf] at hex'
    exact hex'
  obtain ⟨L, ⟨adj⟩⟩ := hex
  obtain ⟨sequences, _, _⟩ :=
    CompletionSequences.derivedCompletion_principal_homology S h L adj
  have hunit := sequences.comparison.unit_iso K
  have haug : CompletionSequences.principalComplexUnit S h K = augment K := by
    apply Pi.hom_ext
    intro m
    exact (CompletionSequences.principalComplexUnit_π S h K m).trans (augment_π K m).symm
  have heq : IsIso (DerivedCategory.Q.map (CompletionSequences.principalCompletionUnit S h K)) ↔
      Complete K :=
    isIso_cocone_lift_congr _ _ (principalDifference_eq K) _ _ haug
      (CompletionSequences.principalComplexUnit_difference S h K) (augment_comp K)
  rw [hIdeal_base_eq, ← heq, ← hunit, isIso_comp_right_iff,
    adj.isIso_unit_app_iff_mem_essImage]
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact DerivedCompleteRecurrence.isDerivedComplete_of_iso e X.property
  · intro hK
    exact ⟨⟨_, hK⟩, ⟨Iso.refl _⟩⟩

end

section

open scoped TensorProduct Pointwise
local notation "φ" => Polynomial.evalRingHom (1 : ℤ)

/-- The extension-of-scalars unit at evaluation at one is the quotient by multiplication by h. -/
private theorem specialization_unit (M : ModuleCat.{u} S) :
    let j := (ModuleCat.extendRestrictScalarsAdj.{u,0,0} φ).unit.app M
    Function.Exact (fun x : M ↦ h • x) j.hom ∧ Function.Surjective j.hom := by
  let : Algebra S ℤ := RingHom.toAlgebra φ
  let j := (ModuleCat.extendRestrictScalarsAdj.{u,0,0} φ).unit.app M
  let a : S →ₐ[S] ℤ := Algebra.ofId S ℤ
  have ha : Function.Surjective a := fun z ↦ ⟨Polynomial.C z, by exact Polynomial.eval_C⟩
  have hker : RingHom.ker a = Ideal.span {h} := by
    change RingHom.ker φ = _
    rw [Polynomial.ker_evalRingHom, h, map_one]
  let e := Ideal.quotientKerAlgEquivOfSurjective ha
  let E := (e.toLinearEquiv.rTensor M).symm.trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker a))
  have hj (x : M) : E (j.hom x) = Submodule.Quotient.mk x := by
    rw [show j.hom x = (1 : ℤ) ⊗ₜ[S] x from ModuleCat.extendRestrictScalarsAdj_unit_app_apply φ M x]
    change TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker a)
      ((e.toLinearEquiv.symm.rTensor M) ((1 : ℤ) ⊗ₜ[S] x)) = _
    rw [LinearEquiv.rTensor_tmul, show e.toLinearEquiv.symm (1 : ℤ) = 1 from map_one e.symm,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hz : j.hom x = 0 ↔ E (j.hom x) = 0 :=
      ⟨fun h0 ↦ (congrArg E h0).trans E.map_zero, fun h0 ↦ E.injective (h0.trans E.map_zero.symm)⟩
    change j.hom x = 0 ↔ ∃ z : M, h • z = x
    rw [hz, hj, Submodule.Quotient.mk_eq_zero, hker,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Submodule.mem_top, hz⟩⟩
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (E y)
    exact ⟨x, E.injective ((hj x).trans hx)⟩

/-- On a flat resolution, the specialization is the third term of a short exact sequence. -/
private theorem smul_iso_of_specialization_zero (K : CochainComplex (ModuleCat.{u} S) ℤ)
    (hz : IsZero ((DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,u} φ).functor.obj
      (DerivedCategory.Q.obj K))) : IsIso (h • 𝟙 (DerivedCategory.Q.obj K)) := by
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,u} φ
  obtain ⟨P, p, hp, hflat, hq, _⟩ := KFlat.exists_kFlat_resolution.{0,u} K
  let e := @asIso _ _ _ _ (DerivedCategory.Q.map p)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} S) p).mpr hq)
  have hP := hz.of_iso (D.functor.mapIso e)
  let E := (ModuleCat.extendScalars.{0,0,u} φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := ModuleCat.restrictScalars.{u} φ
  let C := (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj (E.obj P)
  let j : P ⟶ C :=
    { f i := (ModuleCat.extendRestrictScalarsAdj.{u,0,0} φ).unit.app (P.X i)
      comm' := fun i k _ ↦ ((ModuleCat.extendRestrictScalarsAdj.{u,0,0} φ).unit.naturality
        (P.d i k)).symm }
  have hex (i : ℤ) : Function.Exact ((h • 𝟙 P).f i).hom (j.f i).hom := by
    exact (specialization_unit (P.X i)).1
  have hj : (h • 𝟙 P) ≫ j = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    exact (hex i).linearMap_comp_eq_zero
  let L := ShortComplex.mk (h • 𝟙 P) j hj
  have hs : L.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (hex i)
    · rw [ModuleCat.mono_iff_injective]
      let := hflat i
      have hn : h ≠ 0 := sub_ne_zero.mpr (Polynomial.X_ne_C (1 : ℤ))
      exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := P.X i)
        (mem_nonZeroDivisors_of_ne_zero hn)
    · exact (ModuleCat.epi_iff_surjective _).mpr (specialization_unit (P.X i)).2
  have hcomp : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hp
  have hEP : IsZero (DerivedCategory.Q.obj (E.obj P)) := hP.of_iso (asIso (D.comparison.app P)).symm
  have hC : IsZero (DerivedCategory.Q.obj C) :=
    (R.mapDerivedCategory.map_isZero hEP).of_iso (R.mapDerivedCategoryFactors.app _).symm
  have hPmul : IsIso (DerivedCategory.Q.map (h • 𝟙 P)) :=
    ((DerivedCategory.triangleOfSES hs).isZero₃_iff_isIso₁
      (DerivedCategory.triangleOfSES_distinguished hs)).mp hC
  have hp' : IsIso (h • 𝟙 (DerivedCategory.Q.obj P)) := by
    rw [← DerivedCategory.Q.map_id, ← Functor.Linear.map_smul]
    exact hPmul
  have hh : h • 𝟙 (DerivedCategory.Q.obj K) =
      e.inv ≫ (h • 𝟙 (DerivedCategory.Q.obj P)) ≫ e.hom := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  rw [hh]
  infer_instance

end

/-- Paper: Complete Lemma A.2.4.2, p. 465. Between derived h-complete complexes, derived
specialization q ↦ 1 detects quasi-isomorphisms. -/
theorem nakayama {K D : CochainComplex (ModuleCat.{u} S) ℤ} (f : K ⟶ D)
    (_hK : Complete K) (_hD : Complete D)
    (_hf : IsIso (((DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,u}
      (Polynomial.evalRingHom (1 : ℤ))).functor).map (DerivedCategory.Q.map f))) :
    QuasiIso f := by
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} S)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  let F := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,u}
    (Polynomial.evalRingHom (1 : ℤ))).functor
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{u} S)) :=
    DerivedCategory.mappingCone_triangle_distinguished f
  have hred : IsZero (F.obj T.obj₃) :=
    (F.mapTriangle.obj T).isZero₃_of_isIso₁ (F.map_distinguished T hT) _hf
  have hh : h ∈ hIdeal S := hIdeal_base_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hk := (complete_iff_derivedComplete K).mp _hK h hh
  have hd := (complete_iff_derivedComplete D).mp _hD h hh
  have hcomplete : IsDerivedCompleteAt T.obj₃ h :=
    isDerivedCompleteAt_of_distTriang (Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ hT))
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hk)
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hd)
  have : IsIso (h • 𝟙 T.obj₃) := smul_iso_of_specialization_zero (mappingCone f) hred
  have hbij : Function.Bijective (fun g : T.obj₃ ⟶ T.obj₃ ↦ (h • 𝟙 T.obj₃) ≫ g) :=
    ⟨fun _ _ e ↦ (cancel_epi _).mp e,
      fun g ↦ ⟨inv (h • 𝟙 T.obj₃) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  have hz : IsZero T.obj₃ := (IsZero.iff_id_eq_zero _).mpr
    (DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hcomplete hbij (𝟙 _))
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (T.isZero₃_iff_isIso₁ hT).mp hz

/-- Paper: Complete Lemma A.2.4.2, p. 465. Complete, h-torsion-free terms give a derived complete complex. -/
theorem complete_of_terms (_hc : ∀ i, IsAdicComplete (hIdeal S) (K.X i))
    (_hr : ∀ i, IsSMulRegular (K.X i) h) : Complete K := by
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} S)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  apply (complete_iff_derivedComplete K).mpr
  let I := hIdeal S
  let P : ObjectProperty (ModuleCat.{u} S) := fun M ↦ IsDerivedCompleteModule I M
  have hSerre := AdicWeakSerre.derivedCompleteModules_isWeakSerreClass_and_homology_iff.{0, u} S I
  let : P.IsWeakSerreClass := hSerre.1
  have hterms (i : ℤ) : P (K.X i) :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective S I (K.X i)).1 (_hc i)
  apply (hSerre.2 _).mp
  intro i
  apply P.prop_of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).app K).symm
  exact P.prop_of_isColimit_cokernelCofork (K.homologyIsCokernel _ i rfl) (hterms _)
    (P.prop_of_isLimit_kernelFork (K.cyclesIsKernel i _ rfl) (hterms i) (hterms _))

section

private theorem hIdeal_base_ker :
    hIdeal S = RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) := by
  rw [hIdeal_base_eq, Polynomial.ker_evalRingHom, h, map_one]

private theorem hIdeal_base_fg : (hIdeal S).FG := by
  rw [hIdeal_base_eq]
  exact Submodule.fg_span_singleton h

private theorem stage_inr_ne_zero {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (hK : ¬ IsZero (K.X 0)) (m : ℕ) :
    mappingCone.inr (h ^ (m + 1) • 𝟙 K) ≠ 0 := by
  intro hz
  apply hK
  rw [IsZero.iff_id_eq_zero]
  have e := mappingCone.inr_f_snd_v (h ^ (m + 1) • 𝟙 K) 0
  rw [hz, HomologicalComplex.zero_f, zero_comp] at e
  exact e.symm

private theorem stage_zero_homology_ne_zero
    {M N : ModuleCat.{0} S} (ρ : M ⟶ N) (hne : ρ ≠ 0) (hρ : (h • 𝟙 M) ≫ ρ = 0) :
    let F := CochainComplex.singleFunctor (ModuleCat.{0} S) 0
    ¬ IsZero ((stage (F.obj M) 0).homology 0) := by
  dsimp only
  let F := CochainComplex.singleFunctor (ModuleCat.{0} S) 0
  let a : F.obj M ⟶ F.obj M := h ^ (0 + 1) • 𝟙 (F.obj M)
  have hw : a ≫ F.map ρ = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst i
      have hρ' : h • ρ = 0 := by
        simpa only [Linear.smul_comp, Category.id_comp] using hρ
      simp only [a, zero_add, pow_one, Linear.smul_comp, Category.id_comp,
        HomologicalComplex.smul_f_apply, HomologicalComplex.zero_f]
      change h • ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map ρ).f 0 = 0
      rw [HomologicalComplex.single_map_f_self, ← Linear.comp_smul, ← Linear.smul_comp,
        hρ', zero_comp, comp_zero]
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 M i hi).eq_of_src _ _
  let g := mappingCone.desc a 0 (F.map ρ) (by simp only [hw, HomComplex.Cochain.ofHom_zero,
    HomComplex.δ_zero])
  intro hz
  have hinr : mappingCone.inr a ≫ g = F.map ρ := mappingCone.inr_desc _ _ _ _
  have hh := congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ 0) hinr
  have hi0 : HomologicalComplex.homologyMap (mappingCone.inr a) 0 = 0 := hz.eq_of_tgt _ _
  rw [HomologicalComplex.homologyMap_comp, hi0, zero_comp] at hh
  apply hne
  have hn := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    (ComplexShape.up ℤ) 0 ρ
  rw [← hh, zero_comp] at hn
  rw [← cancel_epi (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom,
    comp_zero]
  exact hn.symm

private theorem stage_inr_step (K : CochainComplex (ModuleCat.{0} S) ℤ) (m : ℕ) :
    (show K ⟶ stage K (m + 1) from mappingCone.inr (h ^ (m + 1 + 1) • 𝟙 K)) ≫ step K m =
      mappingCone.inr (h ^ (m + 1) • 𝟙 K) := by
  exact (mappingCone.triangleMap _ _ _ _ (step_square K m)).comm₂.trans (Category.id_comp _)

private theorem stage_maps_ne_zero {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (hK : ¬ IsZero (K.X 0)) :
    step K 0 ≠ 0 ∧ oneMinusShift K ≠ 0 ∧ augment K ≠ 0 ∧ completionMap K ≠ 0 := by
  have hInr := stage_inr_ne_zero hK 0
  have hAug : augment K ≠ 0 := by
    intro hz
    have hp : augment K ≫ Pi.π (stage K) 0 = 0 := by rw [hz, zero_comp]
    exact hInr ((augment_π K 0).symm.trans hp)
  refine ⟨?_, ?_, hAug, ?_⟩
  · intro hz
    have hs := stage_inr_step K 0
    rw [hz, comp_zero] at hs
    exact hInr hs.symm
  · intro hz
    let j : K ⟶ ∏ᶜ stage K := Pi.lift fun
      | 0 => mappingCone.inr (h ^ (0 + 1) • 𝟙 K)
      | _ + 1 => 0
    have hp : j ≫ (oneMinusShift K ≫ Pi.π (stage K) 0) = 0 := by
      rw [hz, zero_comp, comp_zero]
    have hj : j ≫ Pi.π (stage K) 1 = 0 := Pi.lift_comp_π _ 1
    rw [oneMinusShift_π, Preadditive.comp_sub, ← Category.assoc, hj, zero_comp, sub_zero] at hp
    exact hInr ((Pi.lift_comp_π _ 0).symm.trans hp)
  · intro hz
    have hf : completionMap K ≫ mappingCocone.fst (oneMinusShift K) = augment K :=
      mappingCocone.lift_fst _ _ _ _
    rw [hz, zero_comp] at hf
    exact hAug hf.symm

private theorem completed_base_terms (i : ℤ) :
    let H := AdicCompletion (hIdeal S) S
    let K := (CochainComplex.singleFunctor (ModuleCat.{0} S) 0).obj (ModuleCat.of S H)
    IsAdicComplete (hIdeal S) (K.X i) ∧ IsSMulRegular (K.X i) h := by
  let H := AdicCompletion (hIdeal S) S
  let M := ModuleCat.of S H
  change IsAdicComplete (hIdeal S) (((CochainComplex.singleFunctor
    (ModuleCat.{0} S) 0).obj M).X i) ∧ IsSMulRegular (((CochainComplex.singleFunctor
    (ModuleCat.{0} S) 0).obj M).X i) h
  by_cases hi : i = 0
  · subst i
    rw [HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 M]
    change IsAdicComplete (hIdeal S) H ∧ IsSMulRegular H h
    exact ⟨AdicCompletion.isAdicComplete hIdeal_base_fg, by
      have hr : IsSMulRegular S h := IsSMulRegular.of_ne_zero
        (sub_ne_zero.mpr (Polynomial.X_ne_C (1 : ℤ)))
      have hreg (I : Ideal S) (e : I = Ideal.span {h}) :
          IsSMulRegular (AdicCompletion I S) h := by
        subst I
        exact hr.adicCompletion
      exact hreg _ hIdeal_base_eq⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
    exact ⟨inferInstance, fun _ _ _ ↦ Subsingleton.elim _ _⟩

end

/-- Paper: Complete Example A.2.4.3, p. 465. The completed base in degree zero is a nonzero
joint witness for the hypotheses of the termwise criterion and derived Nakayama. -/
theorem completed_base_witness :
    let H := AdicCompletion (hIdeal S) S
    let K := (CochainComplex.singleFunctor (ModuleCat.{0} S) 0).obj (ModuleCat.of S H)
    (∀ i, IsAdicComplete (hIdeal S) (K.X i) ∧ IsSMulRegular (K.X i) h) ∧
      Complete K ∧ ¬ IsZero (K.homology 0) ∧ ¬ IsZero ((stage K 0).homology 0) ∧
      step K 0 ≠ 0 ∧ oneMinusShift K ≠ 0 ∧ augment K ≠ 0 ∧ completionMap K ≠ 0 ∧
      IsIso (((DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
        (Polynomial.evalRingHom (1 : ℤ))).functor).map (DerivedCategory.Q.map (𝟙 K))) := by
  dsimp only
  let H := AdicCompletion (hIdeal S) S
  let M := ModuleCat.of S H
  let F := CochainComplex.singleFunctor (ModuleCat.{0} S) 0
  let K := F.obj M
  let ρ := ModuleCat.ofHom (AdicCompletion.evalOneₐ (hIdeal S)).toLinearMap
  have hproper : hIdeal S ≠ ⊤ := hIdeal_base_ker ▸ RingHom.ker_ne_top _
  let : Nontrivial (S ⧸ hIdeal S) := Ideal.Quotient.nontrivial_iff.mpr hproper
  let : Nontrivial H := (AdicCompletion.evalOneₐ_surjective (hIdeal S)).nontrivial
  have hM : ¬ IsZero M := fun z ↦
    zero_ne_one ((ModuleCat.isZero_iff_subsingleton.mp z).elim (0 : H) 1)
  have h0 : K.X 0 = M := HomologicalComplex.single_obj_X_self _ 0 M
  have hK0 : ¬ IsZero (K.X 0) := h0 ▸ hM
  have hρ : (h • 𝟙 M) ≫ ρ = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hh : (Ideal.Quotient.mk (hIdeal S)) h = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hIdeal_base_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    change (AdicCompletion.evalOneₐ (hIdeal S)) (h • x) = 0
    rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, hh, zero_mul]
  have hρne : ρ ≠ 0 := by
    intro hz
    have hz' := congrArg (fun φ : M ⟶ ModuleCat.of S (S ⧸ hIdeal S) ↦ φ.hom (1 : H)) hz
    exact one_ne_zero (by simpa only [ρ, ModuleCat.hom_ofHom, AlgHom.toLinearMap_apply,
      map_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hz')
  obtain ⟨hstep, hdifference, haugment, hmap⟩ := stage_maps_ne_zero hK0
  refine ⟨completed_base_terms,
    complete_of_terms K (fun i ↦ (completed_base_terms i).1) (fun i ↦ (completed_base_terms i).2),
    fun hz ↦ hM (hz.of_iso (HomologicalComplex.singleObjHomologySelfIso _ 0 M).symm),
    stage_zero_homology_ne_zero ρ hρne hρ, hstep, hdifference, haugment, hmap, ?_⟩
  let G := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
    (Polynomial.evalRingHom (1 : ℤ))).functor
  change IsIso (G.map (DerivedCategory.Q.map (𝟙 K)))
  rw [DerivedCategory.Q.map_id, G.map_id]
  infer_instance

/-- Paper: Complete Example A.2.4.3, p. 465. The polynomial base S concentrated in degree zero
fails derived h-completeness. -/
theorem not_complete_base :
    ¬ Complete ((CochainComplex.singleFunctor (ModuleCat S) 0).obj (ModuleCat.of S S)) := by
  intro hc
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} S)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  have hd : IsDerivedCompleteModule (hIdeal S) (ModuleCat.of S S) :=
    (complete_iff_derivedComplete _).mp hc
  have hproper : hIdeal S ≠ ⊤ := hIdeal_base_ker ▸ RingHom.ker_ne_top _
  have hsep := IsHausdorff.of_isDomain (hIdeal S) hproper
  have : IsAdicComplete (hIdeal S) S :=
    (isAdicComplete_iff_isDerivedCompleteModule_and_iInf_pow_smul_top_eq_bot S _ hIdeal_base_fg S).mpr
      ⟨hd, hsep.iInf_pow_smul⟩
  have hh : h ∈ hIdeal S := hIdeal_base_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hu := (Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson (hIdeal S) hh)) (-1)
  have hzero := hu.map (Polynomial.evalRingHom (2 : ℤ))
  norm_num [h, Polynomial.coe_evalRingHom] at hzero

end Derived

/-- Paper: Complete Example A.2.4.3, p. 465. The sixth cyclotomic polynomial in the parameter h. -/
theorem cyclotomic_six_eq : Polynomial.cyclotomic 6 ℤ = 1 + h + h ^ 2 := by
  rw [Polynomial.cyclotomic_six, h]
  ring

/-- Paper: Complete Example A.2.4.3, p. 465. At each positive precision the geometric sum
inverts Φ₆(q), with Φ₆(q)=1+h+h². -/
theorem cyclotomic_six_inverse (s : ℕ) (_hs : 0 < s) :
    let π := Ideal.Quotient.mk (hIdeal S ^ s)
    π (Polynomial.cyclotomic 6 ℤ) * π (∑ j ∈ Finset.range s, (-h - h ^ 2) ^ j) = 1 := by
  dsimp only
  have hmem : (-h - h ^ 2) ∈ hIdeal S := by
    have hh : h ∈ hIdeal S := Ideal.subset_span (Set.mem_singleton _)
    exact (hIdeal S).sub_mem ((hIdeal S).neg_mem hh) (Ideal.pow_mem_of_mem _ hh 2 (by decide))
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hmem s)
  rw [← map_mul, cyclotomic_six_eq, show 1 + h + h ^ 2 = 1 - (-h - h ^ 2) by ring,
    mul_neg_geom_sum, map_sub, map_one, hz, sub_zero]

/-- Paper: Complete Example A.2.4.3, p. 465. Multiplication by Φ₆(q) is invertible on the completion. -/
theorem cyclotomic_six_completed :
    IsUnit (algebraMap S (AdicCompletion (hIdeal S) S) (Polynomial.cyclotomic 6 ℤ)) := by
  let a : ℕ → S := fun n ↦ ∑ j ∈ Finset.range n, (-h - h ^ 2) ^ j
  have ha (n : ℕ) : a n ≡ a (n + 1) [SMOD ((hIdeal S) ^ n • (⊤ : Submodule S S))] := by
    have hh : h ∈ hIdeal S := Ideal.subset_span (Set.mem_singleton _)
    have hmem : (-h - h ^ 2) ∈ hIdeal S :=
      (hIdeal S).sub_mem ((hIdeal S).neg_mem hh) (Ideal.pow_mem_of_mem _ hh 2 (by decide))
    apply SModEq.symm
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    rw [Submodule.restrictScalars_mem]
    simpa only [a, Finset.sum_range_succ, add_sub_cancel_left] using Ideal.pow_mem_pow hmem n
  refine isUnit_iff_exists_inv.mpr ⟨AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ a ha), ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_mul, map_one, AdicCompletion.evalₐ_mk]
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of]
  cases n with
  | zero =>
    let := Ideal.Quotient.subsingleton_iff.mpr (show hIdeal S ^ 0 = ⊤ by simp)
    exact Subsingleton.elim _ _
  | succ n => exact cyclotomic_six_inverse (n + 1) (Nat.succ_pos n)

/-- Paper: Complete Example A.2.4.3, p. 465. At precision one the multiplier is one. -/
theorem cyclotomic_six_special : (Polynomial.cyclotomic 6 ℤ).eval 1 = 1 := by
  rw [cyclotomic_six_eq, h]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_pow, sub_self, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- Paper: Complete Example A.2.4.3, p. 465. The multiplier is a nonunit on the original base. -/
theorem cyclotomic_six_nonunit : ¬ IsUnit (Polynomial.cyclotomic 6 ℤ) := by
  intro hu
  have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [Polynomial.natDegree_cyclotomic] at hd
  exact (Nat.totient_pos.mpr (by decide : 0 < 6)).ne' hd

/-- Paper: Complete Example A.2.4.3, p. 465. The cokernel on S is the ring generated by a
primitive sixth root in characteristic zero, with q mapping to that root. -/
theorem cyclotomic_six_cokernel {K : Type*} [Field K] [CharZero K]
    (ζ : K) (_hζ : IsPrimitiveRoot ζ 6) :
    ∃ e : (S ⧸ Ideal.span {Polynomial.cyclotomic 6 ℤ}) ≃ₐ[ℤ] Algebra.adjoin ℤ ({ζ} : Set K),
      (e (Ideal.Quotient.mk _ Polynomial.X) : K) = ζ := by
  have hmin := Polynomial.cyclotomic_eq_minpoly _hζ (by decide : 0 < 6)
  have hint : IsIntegral ℤ ζ :=
    ⟨Polynomial.cyclotomic 6 ℤ, Polynomial.cyclotomic.monic _ _, by
      rw [hmin]
      exact minpoly.aeval ℤ ζ⟩
  rw [hmin]
  exact ⟨minpoly.equivAdjoin hint, AdjoinRoot.Minpoly.coe_toAdjoin_mk_X⟩

end Masullo.ADI
