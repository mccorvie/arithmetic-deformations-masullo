module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonGlobal
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FunctorialDecalageEtale

/-!
# The integral special fibre of the global Taylor comparison

Complete, Theorem I.3.2.1.4, pp. 84–85, last sentence. We compare the
underlying complexes in D(ℤ). The shift in `ThreeValues.et_iso_etaleSections`
comes from the nonnegative indexing of the small étale site construction.
We retain it through base change and undo it on the complex of presheaves.

The order-one case of `etaleHyper_deRham_iso_baseChange` has coefficients
in ℚ(ζ₁). We apply it separately to the same reduced diagram after extending
scalars on the charts. The integral calculation uses ℋ/(q − 1) ≃ ℤ.

The completed models and the site comparison use
`Globalisation.affine_reduction_descent` via `affine_unit_reduction`.
For the comparison on affine opens, `UncompletedCrystalline.etale_deRham`
uses `etale_deRham_natural`, `deRhamCohomology_etale` and `isIso_etaleForms_unit`.
-/

public section
noncomputable section

namespace Masullo.Complete.CrystallineSite.TaylorGlobal

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation Masullo.Complete.UncompletedCrystalline
  Masullo.ADII.Hab.FunctorialDecalage Masullo.ADII.Scholze
  Masullo.ADII.Scholze.SpecialComparison.GaussManin
  HomologicalComplex CochainComplex.DerivedExtensionScalars
open TaylorNerve (aug aug_quotient)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ιD" => DerivedCategory.Plus.ι
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "red" => (ModuleCat.extendScalars aug : ModH ⥤ ModZ)
local notation "ZDiag" => (SmoothZ ⥤ CochainComplex ModZ ℤ)

section BaseChange

private theorem aug_split : aug.comp (algebraMap ℤ Habiro) = RingHom.id ℤ :=
  Subsingleton.elim _ _

/-- The shifted Habiro diagram computes its derived fibre termwise.
The quotient sequence is exact since multiplication by h is injective in
each degree, including after the shift and extension by zero. -/
private theorem shifted_comparison (A : SmoothZ) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} aug).comparison.app
      ((habiroCohomologyShifted.obj A).extend emb)) := by
  let K := (habiroCohomologyShifted.obj A).extend emb
  have reg (i : ℤ) : IsSMulRegular (K.X i) H := by
    let e := (eval ModH upZ i).mapIso (habiroCohomologyShiftedIso.app A) ≪≫
      CochainComplex.shiftFunctorObjXIso (habiroCohomologyComplex.obj A) (-1) i (i + -1) rfl
    exact (e.toLinearEquiv.isSMulRegular_congr H).mpr (habiroCohomologyComplex_h_regular A _)
  apply (GlobalFibre.comparison_iff_desc H (algebraMap ℤ Habiro) aug aug_split
    aug_quotient.2 (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h) K).mpr
  apply CochainComplex.mappingCone.quasiIso_descShortComplex
  apply shortExact_of_degreewise_shortExact
  intro i
  let M := K.X i
  obtain ⟨e, he⟩ := Projectivity.scalar_quotient aug aug_quotient.1 M
  have hex (x : M) : (ModuleCat.extendRestrictScalarsAdj aug).unit.app M x = 0 ↔
      x ∈ Set.range (fun z : M => H • z) := by
    rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, aug_quotient.2,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  refine ModuleCat.shortComplex_shortExact _ hex (reg i) (fun y => ?_)
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
  exact ⟨x, e.injective ((he x).trans hx)⟩

private theorem smooth_underlying (R : CommRingCat.{0}) (a : Algebra ℤ R)
    (ha : @Algebra.Smooth ℤ _ R _ a) : smoothRings R := by
  unfold smoothRings
  convert ha using 1
  exact Subsingleton.elim _ _

/-- On the same affine étale charts, use the split principal quotient
ℋ → ℤ to move reduction inside derived sections. -/
private theorem shifted_base_change (Y : SmSch) :
    Nonempty (fibreAtOne.obj (Descent.etaleSections Y habiroCohomologyShifted) ≅
      (diagramSections Y ℤ).obj (habiroCohomologyShifted ⋙ (red).mapHomologicalComplex upN)) := by
  let p := specZIsTerminal.from Y.obj
  have : Smooth p := Y.property
  let underlyingRing : (smoothAlgebras ℤ).FullSubcategory ⥤ SmoothZ :=
    { obj A := ⟨CommRingCat.of A.obj, smooth_underlying (CommRingCat.of A.obj)
        (inferInstanceAs (Algebra ℤ A.obj)) A.property⟩
      map f := ObjectProperty.homMk (CommRingCat.ofHom f.hom.hom.toRingHom) }
  have compare {k : Type} [CommRing k] (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ) :
      Nonempty ((diagramSections Y k).obj F ≅ GlobalFibre.chartSections p (underlyingRing ⋙ F)) := by
    obtain ⟨I, i, hi, hI, e⟩ := GlobalFibre.chartSections_resolution p (underlyingRing ⋙ F)
    rw [e]
    exact ⟨@sectionsResolutionIso _ _ _ _ _ _ _ (GlobalFibre.sectionsFunctor Y.obj k)
      _ _ I i hi hI⟩
  obtain ⟨a⟩ := compare habiroCohomologyShifted
  obtain ⟨b⟩ := compare (habiroCohomologyShifted ⋙ (red).mapHomologicalComplex upN)
  obtain ⟨c⟩ := GlobalFibre.chartSections_baseChange H (algebraMap ℤ Habiro) aug p
    (underlyingRing ⋙ habiroCohomologyShifted) aug_split aug_quotient.2
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h)
    RelativeSheafBridge.flat_habiro (fun _ => shifted_comparison _)
  exact ⟨fibreAtOne.mapIso ((sectionsCoordinates Y habiroCohomologyShifted).symm ≪≫ a) ≪≫
    c ≪≫ b.symm⟩

end BaseChange

section Zigzag

/-- Both coefficient calculations use the same six strict natural maps of
Proposition I.1.7.2.1. Apply a construction that takes them to isomorphisms. -/
private theorem descend_completed {C : Type*} [Category* C] (T : ZDiag → C)
    (ht : ∀ {F G : ZDiag} (u : F ⟶ G), (∀ A, QuasiIso (u.app A)) → Nonempty (T F ≅ T G)) :
    Nonempty (T habiroCompletedReduced ≅ T forms) := by
  have h := habiroCompletedZigzag_quasiIso
  obtain ⟨a⟩ := ht habiroReducedToCompleted (fun A => (h A).1)
  obtain ⟨b⟩ := ht (Functor.whiskerRight habiroToRestricted (Ext ModZ)) (fun A => (h A).2.1)
  obtain ⟨c⟩ := ht (Functor.whiskerRight normalizedToRestricted (Ext ModZ)) (fun A => (h A).2.2.1)
  obtain ⟨d⟩ := ht (Functor.whiskerRight normalizedToReduced (Ext ModZ)) (fun A => (h A).2.2.2.1)
  obtain ⟨e⟩ := ht (Functor.whiskerRight classicalFromCech (Ext ModZ)) (fun A => (h A).2.2.2.2.1)
  obtain ⟨f⟩ := ht (Functor.whiskerRight classicalFromForms (Ext ModZ)) (fun A => (h A).2.2.2.2.2)
  exact ⟨a.symm ≪≫ b ≪≫ c.symm ≪≫ d ≪≫ e ≪≫ f.symm⟩

private theorem extend_scalars_iso {R k : Type} [CommRing R] [CommRing k]
    (u : ModuleCat.{0} R ⥤ ModuleCat.{0} k)
    [u.Additive] (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) :
    Nonempty ((F ⋙ Ext (ModuleCat.{0} R)) ⋙ u.mapHomologicalComplex upZ ≅
      (F ⋙ u.mapHomologicalComplex upN) ⋙ Ext (ModuleCat.{0} k)) :=
  ⟨NatIso.ofComponents (fun A => (mapHomologicalComplexExtendIso u (F.obj A) emb).symm)
    (fun f => mapHomologicalComplexExtendIso_inv_naturality u _ (F.map f) emb)⟩

local notation "RatExt" => ModuleCat.extendScalars (algebraMap ℤ (CyclotomicField 1 ℚ))

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c7.
The reduced strict affine diagram, after extension of coefficients to
ℚ(ζ₁) on each chart, computes étale de Rham hypercohomology of the base
change. The last isomorphism uses Theorem I.3.1.3.1 at order one. -/
theorem global_modH_deRham_etale_baseChange (Y : SmSch) :
    Nonempty (etaleHyper Y (habiroCompletedReduced ⋙ (RatExt).mapHomologicalComplex upZ) ≅
      deRhamHyperBaseChange Y 1) := by
  have hf : (algebraMap ℤ (CyclotomicField 1 ℚ)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits (RatExt) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : (RatExt).Additive := Functor.additive_of_preserves_binary_products _
  let T (F : ZDiag) := etaleHyper Y (F ⋙ (RatExt).mapHomologicalComplex upZ)
  have ht {F G : ZDiag} (u : F ⟶ G) (hu : ∀ A, QuasiIso (u.app A)) : Nonempty (T F ≅ T G) :=
    ⟨hyperMapIso Y (Functor.whiskerRight u ((RatExt).mapHomologicalComplex upZ))
      (fun A => quasiIso_map_of_preservesHomology (u.app A) (RatExt))⟩
  obtain ⟨e⟩ := descend_completed T ht
  obtain ⟨a⟩ := extend_scalars_iso (RatExt) deRham
  exact ⟨e ≪≫ (etaleHyperFunctor Y (CyclotomicField 1 ℚ)).mapIso a ≪≫
    etaleHyper_deRham_iso_baseChange Y 1⟩

end Zigzag

section Shift

attribute [local instance] Functor.commShiftRightDerivedFunctorPlus

/-- Transport a shifted comparison of complexes of presheaves through
exact sheafification and bounded below derived global sections. -/
private theorem shifted_sections {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives D]
    (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (G : D ⥤ E) [G.Additive] (P Q : CochainComplex C ℕ)
    (e : DerivedCategory.Q.obj ((P.extend emb)⟦(1 : ℤ)⟧) ≅ DerivedCategory.Q.obj (Q.extend emb)) :
    let F := L.mapHomologicalComplex upN ⋙ bounded D ⋙ DerivedCategory.Plus.Q ⋙
      G.rightDerivedFunctorPlus ⋙ ιD
    Nonempty ((F.obj P)⟦(1 : ℤ)⟧ ≅ F.obj Q) := by
  let A := L.mapHomologicalComplex upN ⋙ bounded D ⋙ DerivedCategory.Plus.Q
  let R := G.rightDerivedFunctorPlus ⋙ ιD
  let u (K : CochainComplex C ℕ) :
      (ιD).obj (A.obj K) ≅ DerivedCategory.Q.obj ((L.mapHomologicalComplex upZ).obj (K.extend emb)) :=
    (DerivedCategory.Plus.QCompιIso D).app _ ≪≫
      DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso L K emb)
  let v : (ιD).obj ((A.obj P)⟦(1 : ℤ)⟧) ≅ (ιD).obj (A.obj Q) :=
    ((ιD).commShiftIso (1 : ℤ)).app (A.obj P) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (u P) ≪≫
      ((L.mapHomologicalComplex upZ ⋙ DerivedCategory.Q).commShiftIso (1 : ℤ)).symm.app _ ≪≫
      L.mapDerivedCategoryFactors.symm.app _ ≪≫ L.mapDerivedCategory.mapIso e ≪≫
      L.mapDerivedCategoryFactors.app _ ≪≫ (u Q).symm
  exact ⟨(R.commShiftIso (1 : ℤ)).symm.app (A.obj P) ≪≫ R.mapIso ((ιD).preimageIso v)⟩

open RelativeSheafBridge (presheafComplex extendFlip)

local notation "B" => (habiroCohomologyShifted ⋙ Functor.mapHomologicalComplex (red) upN)

variable (Y : SmSch)

/-- Undo the shift in the nonnegative model, then compare the resulting
presheaf complex with ordinary forms before taking derived sections. -/
private theorem integral_zigzag :
    Nonempty (DerivedCategory.Q.obj (((Descent.chartComplex Y (B)).extend emb)⟦(1 : ℤ)⟧) ≅
      DerivedCategory.Q.obj ((Descent.chartComplex Y deRham).extend emb)) := by
  let U := Descent.chartRings Y
  let L := presheafComplex (J := Y.obj.AffineEtaleᵒᵖ) (V := ModZ) upZ
  let T (F : ZDiag) := DerivedCategory.Q.obj (L.obj (U ⋙ F))
  have ht {F G : ZDiag} (u : F ⟶ G) (hu : ∀ A, QuasiIso (u.app A)) : Nonempty (T F ≅ T G) := by
    have : QuasiIso (L.map (Functor.whiskerLeft U u)) :=
      (quasiIso_iff_evaluation _).mpr (fun V => hu (U.obj V))
    exact ⟨asIso (DerivedCategory.Q.map (L.map (Functor.whiskerLeft U u)))⟩
  obtain ⟨e⟩ := descend_completed T ht
  obtain ⟨j⟩ := extend_scalars_iso (red) habiroCohomologyShifted
  let E := (red).mapHomologicalComplex upZ
  let F := habiroCohomologyShifted ⋙ Ext ModH
  let recovery : ((B) ⋙ Ext ModZ) ⋙ shiftFunctor _ (1 : ℤ) ≅ habiroCompletedReduced :=
    Functor.isoWhiskerRight j.symm _ ≪≫
      Functor.isoWhiskerLeft F (E.commShiftIso (1 : ℤ)).symm ≪≫
      Functor.isoWhiskerRight habiroCohomologyShiftedRecovery E
  let a := (shiftFunctor _ (1 : ℤ)).mapIso (extendFlip (U ⋙ (B))).symm ≪≫
    L.mapIso (Functor.isoWhiskerLeft U recovery)
  exact ⟨DerivedCategory.Q.mapIso a ≪≫ e ≪≫ DerivedCategory.Q.mapIso (extendFlip (U ⋙ deRham))⟩

private theorem unshift_reduction :
    Nonempty (((diagramSections Y ℤ).obj (B))⟦(1 : ℤ)⟧ ≅ (diagramSections Y ℤ).obj deRham) := by
  obtain ⟨e⟩ := integral_zigzag Y
  exact shifted_sections (GlobalFibre.sheafify Y.obj ℤ) (GlobalFibre.sectionsFunctor Y.obj ℤ)
    (Descent.chartComplex Y (B)) (Descent.chartComplex Y deRham) e

end Shift

section Integral

variable (M : PairedSite.HabiroModel) (Y : SmSch)

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c7.
The integral fibre of the uncompleted étale value is the small étale
hypercohomology of Ω• over ℤ. This comparison uses the strict affine
zigzag and does not require the natural comparison on points. -/
theorem etale_modH_deRham :
    Nonempty (fibreAtOne.obj (M.sections Y) ≅ etaleHyper Y forms) := by
  obtain ⟨T, hT⟩ := exists_threeValues_over M Y
  obtain ⟨a⟩ := T.et_iso_etaleSections
  rw [hT] at a
  obtain ⟨b⟩ := shifted_base_change Y
  obtain ⟨c⟩ := unshift_reduction Y
  let : fibreAtOne.CommShift ℤ := (totalDerivedExtensionScalars.{0,0,0} aug).commShift
  exact ⟨fibreAtOne.mapIso a ≪≫ (fibreAtOne.commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso b ≪≫ c ≪≫ hyperExtend Y deRham⟩

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c7.
The unit of derived Taylor completion induces an isomorphism on the
fibre at one, by the first power in the reduction property. -/
theorem fibreAtOne_taylorCompletionUnit_isIso (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    IsIso (fibreAtOne.map (taylorCompletionUnit.app K)) := by
  have h := (isTaylorCompletion_obj K).unit_reduction 1
  rw [pow_one] at h
  exact isIso_fibreAtOne_map _ (by simpa only [taylorCompletionUnit_app] using h)

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c7.
The derived inverse limit on the right of (I.3.2.1.5) reduces to
integral étale de Rham hypercohomology. -/
theorem taylor_modH_deRham :
    Nonempty (fibreAtOne.obj (taylorCompletionFunctor.obj (M.sections Y)) ≅
      etaleHyper Y forms) := by
  obtain ⟨d⟩ := etale_modH_deRham M Y
  exact ⟨(@asIso _ _ _ _ _ (fibreAtOne_taylorCompletionUnit_isIso (M.sections Y))).symm ≪≫ d⟩

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c7.
The complex of sections of the completed étale resolution reduces to
étale de Rham hypercohomology. The source uses the defining expression
for `(etaleOmega M Y).sections` so this calculation is independent of
the proof of descent in the model's `isLocal` field. -/
theorem completed_etale_modH_deRham :
    Nonempty (fibreAtOne.obj (globalSections ((M.model Y).val ⋙ taylorCompletionComplex)) ≅
      etaleHyper Y forms) := by
  obtain ⟨d⟩ := taylor_modH_deRham M Y
  let a := @asIso _ _ _ _ _ (completionToSections_isIso (M.model Y))
  exact ⟨(fibreAtOne.mapIso a).symm ≪≫ d⟩

end Integral

section Comparison

variable (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel) (Y : SmSch)

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c7.
Reduction modulo h identifies the étale and Zariski sections of qΩ,
the derived Taylor completion of the étale value and the cohomology
of the completed q-crystalline site with ordinary de Rham hypercohomology
of Y/ℤ. The isomorphisms intertwine both arrows of (I.3.2.1.5), restriction
to affine opens and the completion unit. On each affine open the composite
through étale de Rham hypercohomology is the comparison of (I.3.1.1.2). -/
theorem global_modH_deRham (R : IntegralModel (zariski Y) (zariskiForms Y)) :
    ∃ (d : fibreAtOne.obj (M.sections Y) ≅ etaleHyper Y forms)
      (b : etaleHyper Y forms ≅ R.sections)
      (e : fibreAtOne.obj (etaleOmega M Y).sections ≅ R.sections)
      (z : fibreAtOne.obj (zariskiOmega M Y).sections ≅ R.sections)
      (t : fibreAtOne.obj (taylorCompletionFunctor.obj (M.sections Y)) ≅ R.sections)
      (s : fibreAtOne.obj ((ιD).obj (completedSiteCohomology Y)) ≅ R.sections),
      fibreAtOne.map (etaleCompletion M Y) ≫ e.hom = t.hom ∧
      fibreAtOne.map (sectionsRestrict (openChart Y) (etaleOmega M Y).val) ≫ z.hom = e.hom ∧
      fibreAtOne.map (siteToOmega N M Y) ≫ e.hom = s.hom ∧
      fibreAtOne.map (taylorCompletionUnit.app (M.sections Y)) ≫ t.hom = (d ≪≫ b).hom ∧
      ∀ U : AffOpens Y, (d ≪≫ b).hom ≫ R.restrict U =
        restrictToForms (M.model Y) ((openChart Y).obj U) ≫
          DerivedCategory.Q.map (R.unit.app (op U)) := by
  obtain ⟨d⟩ := etale_modH_deRham M Y
  obtain ⟨r, hr⟩ := etale_deRham (M.model Y) R
  let b := d.symm ≪≫ r
  have h : d ≪≫ b = r := Iso.self_symm_id_assoc d r
  let η := @asIso _ _ _ _ _ (fibreAtOne_taylorCompletionUnit_isIso (M.sections Y))
  let t := η.symm ≪≫ r
  let a := fibreAtOne.mapIso (@asIso _ _ _ _ _ (etaleCompletion_isIso M Y))
  let e := a.symm ≪≫ t
  let u := fibreAtOne.mapIso (@asIso _ _ _ _ _ (omegaRestrict_isIso M Y))
  let v := fibreAtOne.mapIso (@asIso _ _ _ _ _ (siteToOmega_isIso N M Y))
  refine ⟨d, b, e, u.symm ≪≫ e, t, v ≪≫ e, a.hom_inv_id_assoc _, u.hom_inv_id_assoc _,
    rfl, ?_, ?_⟩
  · rw [h]
    exact η.hom_inv_id_assoc _
  · rw [h]
    exact hr

end Comparison

/-- The special fibre of the identity over ℤ[q] gives a joint witness.
All four global fibres are nonzero, as is the Zariski de Rham target. -/
theorem global_modH_deRham_witness :
    ∃ (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel) (Y : SmSch)
      (R : IntegralModel (zariski Y) (zariskiForms Y)),
      ¬ IsZero R.sections ∧
      ¬ IsZero (fibreAtOne.obj (etaleOmega M Y).sections) ∧
      ¬ IsZero (fibreAtOne.obj (zariskiOmega M Y).sections) ∧
      ¬ IsZero (fibreAtOne.obj (taylorCompletionFunctor.obj (M.sections Y))) ∧
      ¬ IsZero (fibreAtOne.obj ((ιD).obj (completedSiteCohomology Y))) ∧
      IsIso (fibreAtOne.map (siteToOmega N M Y)) := by
  obtain ⟨N⟩ := PairedSite.nonempty_naturalComparison
  obtain ⟨M⟩ := PairedSite.nonempty_habiroModel
  obtain ⟨X, _, _, hn⟩ := Descent.global_point_witness
  let Y := Descent.schemeFiber.obj X
  obtain ⟨R⟩ := exists_zariskiForms_model Y
  obtain ⟨_, b, e, z, t, s, _⟩ := global_modH_deRham N M Y R
  let w := (sectionsCoordinates Y deRham).symm ≪≫ hyperExtend Y deRham ≪≫ b
  have h : ¬ IsZero R.sections := fun hz => hn (hz.of_iso w)
  have := siteToOmega_isIso N M Y
  exact ⟨N, M, Y, R, h, fun hz => h (hz.of_iso e.symm), fun hz => h (hz.of_iso z.symm),
    fun hz => h (hz.of_iso t.symm), fun hz => h (hz.of_iso s.symm),
    fibreAtOne.map_isIso (siteToOmega N M Y)⟩

end Masullo.Complete.CrystallineSite.TaylorGlobal
