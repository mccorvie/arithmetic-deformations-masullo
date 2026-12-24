module

public import Masullo.PartIII.Chapter4.DeformedDeRham_Reduction
public import Masullo.PartIII.Chapter4.DeformedDeRham_Descent
public import Masullo.PartIII.Chapter4.CompletedDeformation_Descent
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Exchange
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite

/-! Complete III.4.2.4.2, pp. 322–323. Passage from affine étale chart comparisons
to comparisons on sections of the small site. -/

public section
noncomputable section
namespace Masullo.ADIII.DeformedDeRhamCharts

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry CochainComplex Pretriangulated
open DeformedDeRhamReduction DeformationDescent DeformationPresentations
attribute [local instance] HasDerivedCategory.standard
local notation "Z" => ComplexShape.embeddingUpNat
local notation "Q" => DerivedCategory.Q

section Basis
variable {A : Type 1} [CommRing A] (Y : Scheme.{0})

/-- Sections at the identity of the small étale site. -/
@[expose] def sections :
    Sheaf Y.smallEtaleTopology (ModuleCat.{1} A) ⥤ ModuleCat.{1} A :=
  sheafToPresheaf Y.smallEtaleTopology _ ⋙ (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 Y)))

instance instSectionsAdditive : (sections (A := A) Y).Additive := ⟨by intros; rfl⟩

private def basis :
    Sheaf Y.smallEtaleTopology (ModuleCat.{1} A) ⥤ (Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{1} A) :=
  sheafToPresheaf Y.smallEtaleTopology _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y).op

private instance basisAdditive : (basis (A := A) Y).Additive := ⟨by intros; rfl⟩

private theorem basis_injective (I : Sheaf Y.smallEtaleTopology (ModuleCat.{1} A))
    (hi : Injective I) : Injective ((basis Y).obj I) := by
  let T := Scheme.AffineEtale.Spec Y
  let J := Scheme.AffineEtale.topology Y
  let E := T.sheafPushforwardContinuous (ModuleCat.{1} A) J Y.smallEtaleTopology
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} A) := hasLimitsOfSizeShrink.{0, 0, 1, 1} _
  have : E.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense.{0} T J _ _
  exact (sheafificationAdjunction J _).map_injective _ (E.injective_obj_of_injective hi)

private def wholeTerminal : IsTerminal (Scheme.Etale.mk (𝟙 Y)) := by
  let hom (U : Y.Etale) : U ⟶ Scheme.Etale.mk (𝟙 Y) :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial
  refine IsTerminal.ofUniqueHom hom ?_
  intro U f
  apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
  exact (Category.comp_id f.left).symm.trans f.w

private local instance smallLimits : HasLimitsOfSize.{0,0} (ModuleCat.{1} A) :=
  hasLimitsOfSizeShrink.{0,0,1,1} _
private local instance chartLimits : HasLimitsOfShape Y.AffineEtaleᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

private def sectionsIso : sections (A := A) Y ≅ basis Y ⋙ lim :=
  (DeformationDerivedLimits.denseSections_comparison (A := ModuleCat.{1} A)
    Y.smallEtaleTopology (Scheme.AffineEtale.Spec Y) (wholeTerminal Y)).some

end Basis

section Lift
variable {H : Type} [Field H] [NumberField H] {B : Type} [CommRing B]

local notation "AlgB" => ObjectProperty.FullSubcategory (smoothBAlgebras H)

-- As in RamifiedCrystallineSite.Basic, the lift preserves even the limits used
-- for sheaves on the large site. Injectivity can be tested on a small model.
private theorem liftCompose (Y : Scheme.{0}) :
    Y.smallEtaleTopology.HasSheafCompose (moduleCatLift B) := by
  have : PreservesLimitsOfSize.{0,1} (moduleCatLift B ⋙ forget _) := by
    change PreservesLimitsOfSize.{0,1} (forget (ModuleCat.{0} B) ⋙ CategoryTheory.uliftFunctor.{1})
    infer_instance
  have : ReflectsLimitsOfSize.{0,1} (forget (ModuleCat.{1} (ULift.{1} B))) := reflectsLimits_of_reflectsIsomorphisms
  have : PreservesLimitsOfSize.{0,1} (moduleCatLift B) :=
    preservesLimits_of_reflects_of_preserves (moduleCatLift B) (forget _)
  exact hasSheafCompose_of_preservesLimitsOfSize _

attribute [local instance] liftCompose

private instance liftAdditive (Y : Scheme.{0}) :
    (sheafCompose Y.smallEtaleTopology (moduleCatLift B)).Additive := ⟨by intros; rfl⟩

private theorem lift_injective (Y : Scheme.{0})
    (I : Sheaf Y.smallEtaleTopology (ModuleCat.{0} B)) (hi : Injective I) :
    Injective ((sheafCompose Y.smallEtaleTopology (moduleCatLift B)).obj I) := by
  let E := Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} B)
  let K := Scheme.AffineEtale.topology Y
  let R := (E.inverse.obj I).obj
  have hR : Injective R :=
    (sheafificationAdjunction K _).map_injective _ (E.inverse.injective_obj_of_injective hi)
  let U := moduleCatLift B
  let e := equivSmallModel.{0} Y.AffineEtaleᵒᵖ
  let W := e.congrLeft (E := (ModuleCat.{1} (ULift.{1} B)))
  have h : Injective (e.inverse ⋙ R) :=
    (e.congrLeft (E := ModuleCat.{0} B)).functor.injective_obj_of_injective hR
  have : (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := B)).toRingHom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (ULift.ringEquiv (R := B))
  have : U.PreservesInjectiveObjects := inferInstanceAs ((ModuleCat.uliftFunctor.{1,0} B ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := B)).toRingHom).PreservesInjectiveObjects)
  have : PreservesLimitsOfSize.{0,0} U := inferInstanceAs (PreservesLimitsOfSize.{0,0}
    (ModuleCat.uliftFunctor.{1,0} B ⋙ ModuleCat.restrictScalars (ULift.ringEquiv (R := B)).toRingHom))
  let T := (Functor.whiskeringRight (SmallModel.{0} Y.AffineEtaleᵒᵖ) _ _).obj U
  have : T.PreservesInjectiveObjects := Masullo.ADIV.CoefficientReduction.whisker_injectives U
  have hW : Injective (W.functor.obj (R ⋙ U)) := T.injective_obj_of_injective h
  have hB : Injective (R ⋙ U) := Injective.of_iso (W.unitIso.app _).symm
    (W.inverse.injective_obj_of_injective hW)
  let F := (Scheme.AffineEtale.Spec Y).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} B)) K Y.smallEtaleTopology
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ULift.{1} B)) := hasLimitsOfSizeShrink.{0, 0, 1, 1} _
  have : F.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ _
  have ha : Injective (F.obj ((sheafCompose Y.smallEtaleTopology (moduleCatLift B)).obj I)) :=
    Functor.injective_of_map_injective (sheafToPresheaf K _) hB
  exact Injective.of_iso (F.asEquivalence.unitIso.app _).symm
    (F.asEquivalence.inverse.injective_obj_of_injective ha)

private def extendEvaluation {D : Type 1} [Category.{0} D]
    (K : CochainComplex (D ⥤ ModuleCat.{0} B) ℕ) :
    (K.extend Z).asFunctor ≅ K.asFunctor ⋙ (Z).extendFunctor _ :=
  NatIso.ofComponents (fun i ↦
    (HomologicalComplex.mapHomologicalComplexExtendIso ((evaluation _ _).obj i) K Z).symm)
    (fun f ↦ HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor
      _ K ((evaluation _ _).map f) Z)

private theorem lifted_comparison (X : (smoothBSchemes H).FullSubcategory)
    (F : AlgB ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (C : X.obj.left.AffineEtaleᵒᵖ ⥤ AlgB) (e : affineAlgebras X ≅ C)
    (I : CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
    (w : chartComplex C F ⟶ ((affineRestriction X B).mapHomologicalComplex (.up ℕ)).obj I)
    (hw : QuasiIso w) :
    let L := (moduleCatLift B).mapHomologicalComplex (.up ℤ)
    let J := ((sheafCompose X.obj.left.smallEtaleTopology (moduleCatLift B)).mapHomologicalComplex
      (.up ℤ)).obj (I.extend Z)
    ∃ a : affineAlgebras X ⋙ F ⋙ (Z).extendFunctor _ ⋙ L ⟶ affineSections X.obj.left J,
      ∀ U, QuasiIso (a.app U) := by
  intro L J
  let R := affineRestriction X B
  let i : affineAlgebras X ⋙ F ⋙ (Z).extendFunctor _ ≅ ((chartComplex C F).extend Z).asFunctor :=
    Functor.isoWhiskerRight e (F ⋙ (Z).extendFunctor _) ≪≫ (extendEvaluation (chartComplex C F)).symm
  let f := HomologicalComplex.extendMap w Z ≫
    (HomologicalComplex.mapHomologicalComplexExtendIso R I Z).hom
  have hf : QuasiIso f := quasiIso_comp _ _
    (hφ := (HomologicalComplex.quasiIso_extendMap_iff w Z).mpr hw)
  let a := HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f
  refine ⟨Functor.whiskerRight (i.hom ≫ a) L, fun U ↦ ?_⟩
  have ha : QuasiIso (a.app U) := (HomologicalComplex.quasiIso_iff_evaluation f).mp hf U
  have := quasiIso_comp (i.hom.app U) (a.app U) (hφ' := ha)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    (i.hom.app U ≫ a.app U) (moduleCatLift B)

/-- Paper: Complete Proposition III.4.2.2.2, pp. 314–315. Lift the natural affine
resolution, including its evaluation at the whole scheme. -/
theorem lifted_resolution (X : (smoothBSchemes H).FullSubcategory)
    (F : AlgB ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (hF : ∀ R (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))),
      QuasiIso (hypercoverAugmentation F R U)) :
    ∃ (I : CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} B))) ℤ)
      (a : affineAlgebras X ⋙ F ⋙ (Z).extendFunctor _ ⋙
        (moduleCatLift B).mapHomologicalComplex (.up ℤ) ⟶ affineSections X.obj.left I),
      (∀ U, QuasiIso (a.app U)) ∧ I.IsStrictlyGE 0 ∧ (∀ n, Injective (I.X n)) ∧
      Nonempty ((moduleCatLift B).mapDerivedCategory.obj (etaleHypercohomology X F) ≅
        (Q).obj (((sections X.obj.left).mapHomologicalComplex (.up ℤ)).obj I)) := by
  obtain ⟨C, I, w, ho, hm, hw, hi, he⟩ := etaleHypercohomology_resolution_spec X F hF
  obtain ⟨e⟩ := affineAlgebrasIso X C ho hm
  obtain ⟨a, ha⟩ := lifted_comparison X F C e I w hw
  let Y := X.obj.left
  let U := sheafCompose Y.smallEtaleTopology (moduleCatLift B)
  let J := (U.mapHomologicalComplex (.up ℤ)).obj (I.extend Z)
  refine ⟨J, a, ha, ?_, fun n ↦ lift_injective Y _ (inferInstanceAs
    (Injective ((I.extend Z).X n))), ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    exact fun i h ↦ U.map_isZero (CochainComplex.isZero_of_isStrictlyGE (I.extend Z) 0 i h)
  · let Γ := etaleSections X B
    let L := (moduleCatLift B).mapHomologicalComplex (.up ℤ)
    let v := HomologicalComplex.mapHomologicalComplexExtendIso Γ I Z
    exact ⟨(moduleCatLift B).mapDerivedCategory.mapIso (eqToIso he) ≪≫
      (moduleCatLift B).mapDerivedCategoryFactors.app _ ≪≫ (Q).mapIso (L.mapIso v)⟩

end Lift

section Triangles
variable {A : Type 1} [CommRing A]
variable {C : Type*} [Category* C] [Abelian C] [Linear A C]

private theorem scalar_transport {D : Type*} [Category* D] [Preadditive D] [Linear A D]
    (t : A) {X Y : D} (e : X ≅ Y) (h : IsIso (t • 𝟙 X)) : IsIso (t • 𝟙 Y) := by
  rw [← isIso_comp_left_iff e.hom,
    show e.hom ≫ (t • 𝟙 Y) = (t • 𝟙 X) ≫ e.hom by
      rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]]
  infer_instance

-- Interchange the two cone directions as in Appendix A, SmoothApproximation.
private theorem scalar_cone (t : A) {X Y : CochainComplex (ModuleCat.{1} A) ℤ}
    (f : X ⟶ Y) (hf : QuasiIso ((parameterCone t).map f)) :
    IsIso (t • 𝟙 ((Q).obj (mappingCone f))) := by
  have w : (t • 𝟙 X) ≫ f = f ≫ (t • 𝟙 Y) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have h : mappingCone.map f f (t • 𝟙 X) (t • 𝟙 Y) w.symm = t • 𝟙 (mappingCone f) := by
    ext n : 1
    simp [mappingCone.ext_from_iff _ (n+1) n rfl, mappingCone.map, Linear.comp_smul, Linear.smul_comp]
  let e := Masullo.ADIV.PrimeComparison.FiniteFixed.exchangeIso _ _ _ _ w
  have hz : IsZero ((Q).obj (mappingCone ((parameterCone t).map f))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished _)).mpr
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf)
  rw [← DerivedCategory.Q.map_id, ← Functor.Linear.map_smul, ← h]
  exact (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished _)).mp
    (hz.of_iso ((Q).mapIso e).symm)

private theorem cone_transport (t : A) {X Y X' Y' : CochainComplex C ℤ}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (a : (Q).obj X ≅ (Q).obj X') (b : (Q).obj Y ≅ (Q).obj Y')
    (hw : (Q).map f ≫ b.hom = a.hom ≫ (Q).map f')
    (h : IsIso (t • 𝟙 ((Q).obj (mappingCone f)))) :
    IsIso (t • 𝟙 ((Q).obj (mappingCone f'))) :=
  scalar_transport t (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished f') a b hw)) h

private theorem iso_smul_of_qi (t : A) {K : CochainComplex C ℤ} (h : QuasiIso (t • 𝟙 K)) :
    IsIso (t • 𝟙 ((Q).obj K)) := by
  rw [← DerivedCategory.Q.map_id, ← Functor.Linear.map_smul]
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h

private theorem qi_of_iso_smul (t : A) {K : CochainComplex C ℤ}
    (h : IsIso (t • 𝟙 ((Q).obj K))) : QuasiIso (t • 𝟙 K) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.Linear.map_smul,
    DerivedCategory.Q.map_id]
  exact h

-- Represent a roof by a chain map into a K-injective complex.
private theorem represent {I J : CochainComplex C ℤ} [J.IsKInjective]
    (f : (Q).obj I ⟶ (Q).obj J) : ∃ u : I ⟶ J, (Q).map u = f := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj I) J).surjective
      ((DerivedCategory.quotientCompQhIso C).hom.app I ≫ f ≫
        (DerivedCategory.quotientCompQhIso C).inv.app J)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app I)]
  simp only [← DerivedCategory.quotientCompQhIso_hom_naturality,
    hg, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end Triangles

section Limits
variable {A : Type 1} [CommRing A] {D : Type 1} [Category.{0} D]
local notation "ModA" => (ModuleCat A : Type 2)
local notation "PSh" => (Dᵒᵖ ⥤ ModA)

private theorem cone_objectwise (t : A) {K L : CochainComplex PSh ℤ} (f : K ⟶ L)
    (hf : ∀ i, QuasiIso ((parameterCone t).map
      ((((evaluation _ _).obj i).mapHomologicalComplex (.up ℤ)).map f))) :
    IsIso (t • 𝟙 ((Q).obj (mappingCone f))) := by
  apply iso_smul_of_qi
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  let E := (evaluation Dᵒᵖ ModA).obj i
  let e := mappingCone.mapHomologicalComplexIso f E
  exact qi_of_iso_smul t (scalar_transport t ((Q).mapIso e).symm
    (scalar_cone t _ (hf i)))

private theorem compare_injective (t : A) {K I J : CochainComplex PSh ℤ}
    (a : K ⟶ I) (b : K ⟶ J) (ha : QuasiIso a)
    (hb : IsIso (t • 𝟙 ((Q).obj (mappingCone b)))) [I.IsKInjective] [J.IsKInjective] :
    ∃ f : I ⟶ J, HomologicalComplex.homotopyEquivalences PSh (.up ℤ)
      (t • 𝟙 (mappingCone f)) := by
  obtain ⟨f, hf⟩ := represent (inv ((Q).map a) ≫ (Q).map b)
  have hs : IsIso (t • 𝟙 ((Q).obj (mappingCone f))) :=
    cone_transport t b f (asIso ((Q).map a)) (Iso.refl _) (by
      rw [hf, asIso_hom, Iso.refl_hom, Category.comp_id, IsIso.hom_inv_id_assoc]) hb
  have : (mappingCone f).IsKInjective :=
    (isKInjective_two_out_of_three_of_distTriang (K := I) (L := J) (M := mappingCone f)
      _ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished f)).2.2 inferInstance inferInstance
  exact ⟨f, (IsKInjective.quasiIso_iff _).mp (qi_of_iso_smul t hs)⟩

private theorem limit_scalar [HasLimitsOfShape Dᵒᵖ ModA] (t : A)
    (K : CochainComplex PSh ℤ) :
    let L := (lim : PSh ⥤ ModA).mapHomologicalComplex (.up ℤ)
    L.map (t • 𝟙 K) = t • 𝟙 (L.obj K) := by
  intro L
  apply HomologicalComplex.hom_ext
  intro i
  apply limit.hom_ext
  intro j
  change lim.map (t • 𝟙 (K.X i)) ≫ limit.π _ j = (t • 𝟙 (limit (K.X i))) ≫ _
  rw [lim_map, limMap_π, NatTrans.app_smul, NatTrans.id_app,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

private local instance limAdditive [HasLimitsOfShape Dᵒᵖ ModA] : (lim : PSh ⥤ ModA).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem compare_limit [HasLimitsOfShape Dᵒᵖ ModA] (t : A)
    {I J : CochainComplex PSh ℤ} [I.IsKInjective] [J.IsKInjective]
    (K : Dᵒᵖ ⥤ CochainComplex ModA ℤ) (a : K ⟶ I.asFunctor) (b : K ⟶ J.asFunctor)
    (ha : ∀ i, QuasiIso (a.app i)) (hb : ∀ i, QuasiIso ((parameterCone t).map (b.app i))) :
    let L := (lim : PSh ⥤ ModA).mapHomologicalComplex (.up ℤ)
    ∃ f : L.obj I ⟶ L.obj J, IsIso (t • 𝟙 ((Q).obj (mappingCone f))) := by
  intro L
  let K' := DeformedDeRhamDescent.assemble (D := D) K
  let a' : K' ⟶ I := mapFromNatTrans a
  let b' : K' ⟶ J := mapFromNatTrans b
  obtain ⟨f, hf⟩ := compare_injective t a' b'
    ((HomologicalComplex.quasiIso_iff_evaluation _).mpr (fun i ↦ by
      dsimp only [a']
      rw [mapFromNatTrans_eval (K := K') (L := I) a i]
      exact ha i)) (cone_objectwise t b' (fun i ↦ by
      dsimp only [b']
      rw [mapFromNatTrans_eval (K := K') (L := J) b i]
      exact hb i))
  let T := (lim : PSh ⥤ ModA)
  have : T.Additive := Functor.additive_of_preserves_binary_products T
  have hs : QuasiIso (L.map (t • 𝟙 (mappingCone f))) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (T.homotopyEquivalences_mapHomologicalComplex_map _ hf)
  rw [limit_scalar] at hs
  exact ⟨L.map f, scalar_transport t ((Q).mapIso (mappingCone.mapHomologicalComplexIso f T))
    (iso_smul_of_qi t hs)⟩

end Limits

section Comparison
variable {A : Type 1} [CommRing A] (Y : Scheme.{0})
local notation "ModA" => (ModuleCat A : Type 2)

private theorem basis_injective_complex
    (I : CochainComplex (Sheaf Y.smallEtaleTopology ModA) ℤ)
    (hi : I.IsStrictlyGE 0) (hinj : ∀ n, Injective (I.X n)) :
    IsKInjective (((basis Y).mapHomologicalComplex (.up ℤ)).obj I) := by
  let L := basis (A := A) Y
  let K := (L.mapHomologicalComplex (.up ℤ)).obj I
  have : CochainComplex.IsStrictlyGE K 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i h ↦ L.map_isZero (I.isZero_of_isStrictlyGE 0 i h)
  have : ∀ n, Injective (K.X n) := fun n ↦ basis_injective Y _ (hinj n)
  exact isKInjective_of_injective K 0

private theorem comparison_triangle (t : A) {X X' : DerivedCategory ModA}
    {K L : CochainComplex ModA ℤ} (e : X ≅ (Q).obj K) (e' : X' ≅ (Q).obj L)
    (f : K ⟶ L) (h : IsIso (t • 𝟙 ((Q).obj (mappingCone f)))) :
    ∃ (N : DerivedCategory ModA) (u : X ⟶ X') (v : X' ⟶ N) (δ : N ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk u v δ ∈ distTriang _ ∧ IsIso (t • 𝟙 N) := by
  let u := e.hom ≫ (Q).map f ≫ e'.inv
  obtain ⟨N, v, δ, hd⟩ := distinguished_cocone_triangle u
  let d := isoTriangleOfIso₁₂ _ _ hd (DerivedCategory.mappingCone_triangle_distinguished f)
    e e' (by change u ≫ e'.hom = _; simp only [u, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl)
  exact ⟨N, u, v, δ, hd, scalar_transport t (Triangle.π₃.mapIso d).symm h⟩

attribute [local instance] smallLimits chartLimits limAdditive

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. A roof on the affine étale
basis with left leg a quasi-isomorphism and right leg an equivalence modulo
the parameter induces a map on derived sections with parameter-invertible cone. -/
theorem compare_sections (t : A)
    (I J : CochainComplex (Sheaf Y.smallEtaleTopology ModA) ℤ)
    (hi : I.IsStrictlyGE 0) (hinj : ∀ n, Injective (I.X n))
    (hj : J.IsStrictlyGE 0) (hjnj : ∀ n, Injective (J.X n))
    (K : Y.AffineEtaleᵒᵖ ⥤ CochainComplex ModA ℤ)
    (a : K ⟶ affineSections Y I) (b : K ⟶ affineSections Y J)
    (ha : ∀ i, QuasiIso (a.app i)) (hb : ∀ i, QuasiIso ((parameterCone t).map (b.app i)))
    {X X' : DerivedCategory ModA}
    (e : X ≅ (Q).obj (((sections Y).mapHomologicalComplex (.up ℤ)).obj I))
    (e' : X' ≅ (Q).obj (((sections Y).mapHomologicalComplex (.up ℤ)).obj J)) :
    ∃ (N : DerivedCategory ModA) (u : X ⟶ X') (v : X' ⟶ N) (δ : N ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk u v δ ∈ distTriang _ ∧ IsIso (t • 𝟙 N) := by
  let R := (basis (A := A) Y).mapHomologicalComplex (.up ℤ)
  have : IsKInjective (R.obj I) := basis_injective_complex Y I hi hinj
  have : IsKInjective (R.obj J) := basis_injective_complex Y J hj hjnj
  obtain ⟨f, hf⟩ := compare_limit t (I := R.obj I) (J := R.obj J) K a b ha hb
  let d := NatIso.mapHomologicalComplex (sectionsIso (A := A) Y) (.up ℤ)
  exact comparison_triangle t (e ≪≫ (Q).mapIso (d.app I)) (e' ≪≫ (Q).mapIso (d.app J)) f hf

end Comparison
section Sheafification
variable {A : Type 1} [CommRing A] (Y : Scheme.{0})
local notation "ModA" => (ModuleCat A : Type 2)
local notation "J" => Scheme.AffineEtale.topology Y

attribute [local instance] smallLimits

private def equivBasis : Sheaf Y.smallEtaleTopology ModA ≌ Sheaf J ModA := by
  let T := Scheme.AffineEtale.Spec Y
  let E := T.sheafPushforwardContinuous ModA J Y.smallEtaleTopology
  have : E.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense.{0} T J _ _
  exact E.asEquivalence

private def realize : (Y.AffineEtaleᵒᵖ ⥤ ModA) ⥤ Sheaf Y.smallEtaleTopology ModA :=
  presheafToSheaf J ModA ⋙ (equivBasis Y).inverse

private instance realizeAdditive : (realize (A := A) Y).Additive := by
  have : PreservesFiniteLimits (realize (A := A) Y) := by unfold realize; infer_instance
  exact Functor.additive_of_preserves_binary_products _

/-- Sheafification on the affine basis, transported to the whole small site. -/
def chartSheaf (F : Y.AffineEtaleᵒᵖ ⥤ CochainComplex ModA ℤ) :=
  ((realize Y).mapHomologicalComplex (.up ℤ)).obj (DeformedDeRhamDescent.assemble F)

/-- An objectwise quasi-isomorphism to sections identifies the sheafification.
This only needs the counit of the dense-subsite adjunction. -/
theorem chartSheaf_iso (F : Y.AffineEtaleᵒᵖ ⥤ CochainComplex ModA ℤ)
    (I : CochainComplex (Sheaf Y.smallEtaleTopology ModA) ℤ)
    (a : F ⟶ affineSections Y I) (ha : ∀ U, QuasiIso (a.app U)) :
    Nonempty ((Q).obj I ≅ (Q).obj (chartSheaf Y F)) := by
  let L := realize (A := A) Y
  let R := basis (A := A) Y
  let adj : L ⊣ R := (sheafificationAdjunction J _).comp (equivBasis Y).symm.toAdjunction
  have : R.Full := inferInstanceAs ((equivBasis Y).functor ⋙ sheafToPresheaf J ModA).Full
  have : R.Faithful := inferInstanceAs ((equivBasis Y).functor ⋙ sheafToPresheaf J ModA).Faithful
  let d : R ⋙ L ≅ 𝟭 _ := asIso adj.counit
  let e := Functor.mapHomologicalComplexCompIso d (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ (.up ℤ)
  let K := DeformedDeRhamDescent.assemble F
  let P := (R.mapHomologicalComplex (.up ℤ)).obj I
  let f : K ⟶ P := mapFromNatTrans a
  have hf : QuasiIso f := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun i ↦ by
    dsimp only [f]
    rw [mapFromNatTrans_eval (K := K) (L := P) a i]
    exact ha i
  have : PreservesFiniteLimits L := by dsimp only [L, realize]; infer_instance
  have : PreservesFiniteColimits L := by dsimp only [L, realize]; infer_instance
  have := HomologicalComplex.quasiIso_map_of_preservesHomology f L
  exact ⟨((Q).mapIso (e.app I)).symm ≪≫ (asIso ((Q).map ((L.mapHomologicalComplex (.up ℤ)).map f))).symm⟩

end Sheafification

/-- Two realizations of the same inverse system as a derived limit are isomorphic. -/
theorem limit_unique {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    (F : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ ↦ F.obj (op n)] {X Y : D}
    (hx : IsDerivedLimit F X) (hy : IsDerivedLimit F Y) : Nonempty (X ≅ Y) := by
  obtain ⟨u, a, h⟩ := hx
  obtain ⟨v, b, k⟩ := hy
  let e := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ h) (rot_of_distTriang _ k)
    (Iso.refl _) (Iso.refl _) (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
  exact ⟨(CategoryTheory.shiftFunctor D (1 : ℤ)).preimageIso (Triangle.π₃.mapIso e)⟩

section AffineRestriction

open DeformedDeRhamDescent

variable {A : Type 1} [CommRing A] {D E : Type 1} [Category.{0} D] [Category.{0} E]
local notation "ModA" => (ModuleCat A : Type 2)
local notation "PSh" => (Dᵒᵖ ⥤ ModA)
local notation "W" => (Functor.whiskeringLeft Eᵒᵖ Dᵒᵖ ModA)

private theorem cone_zero {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ}
    (f : K ⟶ K) {P : DerivedCategory C}
    (h : ∀ g : P ⟶ (Q).obj K, g = 0) (h' : ∀ g : P⟦(-1 : ℤ)⟧ ⟶ (Q).obj K, g = 0)
    (g : P ⟶ (Q).obj (mappingCone f)) : g = 0 := by
  have hv (v : P ⟶ ((Q).obj K)⟦(1 : ℤ)⟧) : v = 0 := by
    apply (CategoryTheory.shiftFunctor (DerivedCategory C) (-1 : ℤ)).map_injective
    let e := (shiftFunctorCompIsoId (DerivedCategory C) (1 : ℤ) (-1) (by decide)).app ((Q).obj K)
    rw [Functor.map_zero, ← cancel_mono e.hom, h' (_ ≫ e.hom), zero_comp]
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _
    (rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished f)) g (hv _)
  rw [ha, h a, zero_comp]

private theorem scalar_cone_iso (t : A) {K L : CochainComplex PSh ℤ} (f : K ⟶ L)
    (h : IsIso (t • 𝟙 ((Q).obj (mappingCone f)))) :
    Nonempty ((Q).obj (mappingCone (t • 𝟙 K)) ≅ (Q).obj (mappingCone (t • 𝟙 L))) := by
  have w : (t • 𝟙 K) ≫ f = f ≫ (t • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let u := mappingCone.map (t • 𝟙 K) (t • 𝟙 L) f f w
  have e : mappingCone.map f f (t • 𝟙 K) (t • 𝟙 L) w.symm = t • 𝟙 (mappingCone f) := by
    ext n : 1
    simp [mappingCone.ext_from_iff _ (n+1) n rfl, mappingCone.map, Linear.comp_smul, Linear.smul_comp]
  let d := Masullo.ADIV.PrimeComparison.FiniteFixed.exchangeIso _ _ _ _ w
  have hi : IsIso ((Q).map u) := by
    apply (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished u)).mp
    refine IsZero.of_iso ?_ ((Q).mapIso d)
    rw [e]
    exact (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished _)).mpr
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (qi_of_iso_smul t h))
  exact ⟨asIso ((Q).map u)⟩

private theorem span_iso (t : A) {K L : Dᵒᵖ ⥤ CochainComplex ModA ℤ} (u : K ⟶ L)
    (hu : ∀ i, QuasiIso ((parameterCone t).map (u.app i))) :
    Nonempty ((Q).obj (mappingCone (t • 𝟙 (assemble K))) ≅
      (Q).obj (mappingCone (t • 𝟙 (assemble L)))) := by
  let f : assemble K ⟶ assemble L := mapFromNatTrans u
  refine scalar_cone_iso t f (cone_objectwise t f (fun i ↦ ?_))
  dsimp only [f]
  rw [mapFromNatTrans_eval (K := assemble K) (L := assemble L) u i]
  exact hu i

private theorem restriction_iso (V : Eᵒᵖ ⥤ Dᵒᵖ) (t : A) (F : Dᵒᵖ ⥤ CochainComplex ModA ℤ) :
    Nonempty (((W).obj V).mapDerivedCategory.obj ((Q).obj (mappingCone (t • 𝟙 (assemble F)))) ≅
      (Q).obj (mappingCone (t • 𝟙 (assemble (V ⋙ F))))) := by
  let G := (W).obj V
  let f := t • 𝟙 (assemble F)
  have h : (G.mapHomologicalComplex (.up ℤ)).map f =
      t • 𝟙 (assemble (V ⋙ F)) := by
    ext n : 1
    rfl
  exact ⟨G.mapDerivedCategoryFactors.app _ ≪≫
    (Q).mapIso (mappingCone.mapHomologicalComplexIso f G) ≪≫
    (Q).mapIso (eqToIso (by rw [h]; rfl))⟩

private theorem detect_zero (V : Eᵒᵖ ⥤ Dᵒᵖ) [V.Full] [V.Faithful]
    (t : A) (F : Dᵒᵖ ⥤ CochainComplex ModA ℤ) (hF : ∀ i, (F.obj i).IsStrictlyGE 0)
    (h : ∀ P : DerivedCategory PSh, IsZero (((W).obj V).mapDerivedCategory.obj P) →
      ∀ g : P ⟶ (Q).obj (assemble F), g = 0)
    {P : DerivedCategory PSh} (g : P ⟶ (Q).obj (mappingCone (t • 𝟙 (assemble F))))
    (hg : ((W).obj V).mapDerivedCategory.map g = 0) : g = 0 := by
  let G := (W).obj V
  have : HasLimitsOfSize.{0,1} ModA := hasLimitsOfSizeShrink.{0,1,1,1} _
  have : HasLimitsOfSize.{0,0} ModA := hasLimitsOfSizeShrink.{0,0,1,1} _
  have : EnoughInjectives (Eᵒᵖ ⥤ ModA) := Masullo.ADIV.CoefficientReduction.enoughDiagrams
  let d := V.ranAdjunction ModA
  let U := V.ran (H := ModA)
  have : U.Full := d.fullyFaithfulROfIsIsoCounit.full
  have : U.Faithful := d.fullyFaithfulROfIsIsoCounit.faithful
  have : U.Additive := Functor.additive_of_preserves_binary_products U
  have : (assemble F).IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ Functor.isZero _ fun X ↦ (F.obj X).isZero_of_isStrictlyGE 0 i hi
  have := isStrictlyGE_mappingCone (t • 𝟙 (assemble F)) 0 0 (-1)
  refine zero_of_local G U d _ (-1) ?_ g hg
  intro B hb
  have hs : IsZero (G.mapDerivedCategory.obj (B⟦(-1 : ℤ)⟧)) :=
    ((CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_isZero hb).of_iso
      ((G.mapDerivedCategory.commShiftIso (-1 : ℤ)).app B)
  exact cone_zero _ (h _ hb) (h _ hs)

/-- The scalar cone is local if the underlying presheaf is determined by
derived restriction to a full subcategory and its reduction agrees there
with that of a local complex. The two tests concern the unreduced objects. -/
theorem reduction_local_of_span (V : Eᵒᵖ ⥤ Dᵒᵖ) [V.Full] [V.Faithful]
    (J : GrothendieckTopology D) (t : A) (F : Dᵒᵖ ⥤ CochainComplex ModA ℤ)
    (hF : ∀ i, (F.obj i).IsStrictlyGE 0)
    (h : ∀ P : DerivedCategory PSh, IsZero (((W).obj V).mapDerivedCategory.obj P) →
      ∀ g : P ⟶ (Q).obj (assemble F), g = 0)
    {K B : Eᵒᵖ ⥤ CochainComplex ModA ℤ} (a : K ⟶ B) (b : K ⟶ V ⋙ F)
    (ha : ∀ i, QuasiIso (a.app i)) (hb : ∀ i, QuasiIso ((parameterCone t).map (b.app i)))
    (hB : let L := presheafToSheaf J ModA
          letI : L.Additive := Functor.additive_of_preserves_binary_products L
          ∀ P : DerivedCategory PSh, IsZero (L.mapDerivedCategory.obj P) →
            ∀ g : ((W).obj V).mapDerivedCategory.obj P ⟶ (Q).obj (assemble B), g = 0) :
    ReductionLocal J t F := by
  intro P hp g
  let L := presheafToSheaf J ModA
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let G := ((W).obj V).mapDerivedCategory
  have hs : IsZero (L.mapDerivedCategory.obj (P⟦(-1 : ℤ)⟧)) :=
    ((CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_isZero hp).of_iso
      ((L.mapDerivedCategory.commShiftIso (-1 : ℤ)).app P)
  have hv (v : (G.obj P)⟦(-1 : ℤ)⟧ ⟶ (Q).obj (assemble B)) : v = 0 := by
    rw [← cancel_epi ((G.commShiftIso (-1 : ℤ)).hom.app P), comp_zero]
    exact hB _ hs _
  obtain ⟨e⟩ := restriction_iso V t F
  obtain ⟨u⟩ := span_iso t a (fun i ↦
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (cone_inverts t _ (ha i)))
  obtain ⟨v⟩ := span_iso t b hb
  refine detect_zero V t F hF h g ?_
  rw [← cancel_mono (e ≪≫ v.symm ≪≫ u).hom, zero_comp]
  exact cone_zero _ (hB P hp) hv _

end AffineRestriction

end Masullo.ADIII.DeformedDeRhamCharts
