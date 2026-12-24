module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Fibre
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointSections
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_Imports

/-! # De Rham cohomology over `ℤ` (Complete §I.3.1.1, pp. 73–74)

For a smooth scheme `X` over `ℤ` the object `RΓ_dR(X/ℤ)` of Theorem I.3.1.1.1 is the hypercohomology of
`Ω^•_{X/ℤ}`.

* `IntegralModel J F` is the analogue over `ℤ` of `Globalisation.HyperModel`. The sections of a model
  of the complexes of forms on the affine opens of `X`, for the Zariski topology, are `RΓ_dR(X/ℤ)`.
* `deRhamCohomology` is the functor `X ↦ RΓ_dR(X/ℤ)` on smooth schemes, in the strictly functorial
  model of `PointSections` on the category of smooth `ℤ`-algebras.
* `deRhamCohomology_zariski` and `deRhamCohomology_etale` identify the two, compatibly with the
  restriction to every affine chart.
-/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Cxℤ" => (CochainComplex (ModuleCat ℤ) ℤ : Type 1)
local notation "Dℤ" => (DerivedCategory (ModuleCat ℤ) : Type 1)

/-! ### Models of hypercohomology over `ℤ` -/

section Models

variable {C : Type*} [Category* C]

/-- Paper: Complete §I.3.1.1, pp. 73–74. A model of the hypersheaf associated to a diagram `F` of
complexes of `ℤ`-modules for the topology `J`: a bounded below complex of injective `J`-sheaves with a
map from `F` inducing isomorphisms on the associated sheaves of cohomology. It is the analogue over
`ℤ` of `Globalisation.HyperModel`. -/
structure IntegralModel (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Cxℤ) where
  val : Cᵒᵖ ⥤ Cxℤ
  isSheaf : ∀ n : ℤ, Presheaf.IsSheaf J (val ⋙ HomologicalComplex.eval _ _ n)
  injective : ∀ n : ℤ,
    Injective (⟨val ⋙ HomologicalComplex.eval _ _ n, isSheaf n⟩ : Sheaf J (ModuleCat.{0} ℤ))
  bounded : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((val.obj U).X n)
  unit : F ⟶ val
  isLocal : ∀ n : ℤ, J.W (A := ModuleCat.{0} ℤ)
    (Functor.whiskerRight unit (HomologicalComplex.homologyFunctor _ _ n))

section IntegralResolution

-- Transpose a diagram of complexes to sheafify and resolve it degreewise.
-- The comparison with local quasi-isomorphisms follows the argument for
-- Habiro modules in Globalisation.ThreeValues.
local notation "ModZ" => (ModuleCat ℤ : Type 1)

private def diagramComplex {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cxℤ) :
    CochainComplex (Cᵒᵖ ⥤ ModZ) ℤ where
  X n := F ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModZ (ComplexShape.up ℤ) i j)
  shape i j h := NatTrans.ext (funext fun U => (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)

private def diagramComplexMap {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cxℤ} (f : F ⟶ G) :
    diagramComplex F ⟶ diagramComplex G where
  f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

private def diagramHomologyIso {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cxℤ) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModZ (ComplexShape.up ℤ) n) ≅
      (diagramComplex F).homology n :=
  NatIso.ofComponents
    (fun U => ((diagramComplex F).sc n).mapHomologyIso ((evaluation _ ModZ).obj U))
    (fun {X Y} f => by
      let short := (diagramComplex F).sc n
      let t := (evaluation _ ModZ).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModZ).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModZ).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem localQuasiIso_iff {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModZ] {F G : Cᵒᵖ ⥤ Cxℤ} (f : F ⟶ G) :
    (∀ n : ℤ, J.W (A := ModZ)
      (Functor.whiskerRight f (HomologicalComplex.homologyFunctor _ _ n))) ↔ QuasiIso
      (((presheafToSheaf J ModZ).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (diagramComplexMap f)) := by
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModZ
  let H := HomologicalComplex.homologyFunctor ModZ (ComplexShape.up ℤ) n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModZ) (ComplexShape.up ℤ) n
  let φ := sc.map (diagramComplexMap f)
  have hn : (Functor.whiskerRight f H) ≫ (diagramHomologyIso G n).hom =
      (diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModZ).obj U)
  have h : a.map (Functor.whiskerRight f H) ≫ a.map (diagramHomologyIso G n).hom =
      a.map (diagramHomologyIso F n).hom ≫ a.map (ShortComplex.homologyMap φ) := by
    rw [← a.map_comp, ← a.map_comp, hn]
  have h' := ShortComplex.mapHomologyIso_hom_naturality φ a
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  let x := a.map (Functor.whiskerRight f H)
  let y := a.map (ShortComplex.homologyMap φ)
  let eF := a.map (diagramHomologyIso F n).hom
  let eG := a.map (diagramHomologyIso G n).hom
  let bF := (((diagramComplex F).sc n).mapHomologyIso a).hom
  let bG := (((diagramComplex G).sc n).mapHomologyIso a).hom
  let z := ShortComplex.homologyMap (a.mapShortComplex.map φ)
  have hxy : x ≫ eG = eF ≫ y := h
  have hzy : z ≫ bG = bF ≫ y := h'
  exact (isIso_comp_right_iff x eG).symm.trans
    (((congrArg IsIso hxy).to_iff.trans (isIso_comp_left_iff eF y)).trans
      ((isIso_comp_left_iff bF y).symm.trans
        ((congrArg IsIso hzy).symm.to_iff.trans (isIso_comp_right_iff z bG))))

private def integralAdjunction {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModZ] :=
  (sheafificationAdjunction J ModZ).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

private theorem isIso_integralCounit {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModZ] (K : CochainComplex (Sheaf J ModZ) ℤ) :
    IsIso ((integralAdjunction J).counit.app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  change IsIso ((sheafificationAdjunction J ModZ).counit.app (K.X n))
  infer_instance

end IntegralResolution

/-- Every bounded below diagram of complexes on an essentially small category has a model of its
associated hypersheaf. -/
theorem exists_integralModel [Category.{0} C] [EssentiallySmall.{0} C]
    (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Cxℤ)
    (hF : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((F.obj U).X n)) : Nonempty (IntegralModel J F) := by
  let : HasSheafify J (ModuleCat.{0} ℤ) :=
    hasSheafifyEssentiallySmallSite.{0} J _
  let : IsGrothendieckAbelian.{0} (Sheaf J (ModuleCat.{0} ℤ)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{0} J _
  let P := diagramComplex F
  let L := (presheafToSheaf J (ModuleCat.{0} ℤ)).mapHomologicalComplex (.up ℤ)
  let R := (sheafToPresheaf J (ModuleCat.{0} ℤ)).mapHomologicalComplex (.up ℤ)
  let A : L ⊣ R := integralAdjunction J
  obtain ⟨m, hm⟩ := hF
  have hzero (n : ℤ) (hn : n < m) : IsZero (P.X n) :=
    Functor.isZero (P.X n) (hm n hn)
  have hbound : CochainComplex.IsStrictlyGE (L.obj P) m :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (presheafToSheaf J (ModuleCat.{0} ℤ)).map_isZero (hzero n hn)
  obtain ⟨I, i, hi, hI, hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (L.obj P) m
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := Cᵒᵖ) (V := ModuleCat.{0} ℤ) (c := ComplexShape.up ℤ)
  let V := B.obj (R.obj I)
  let f := A.homEquiv P I i
  let u : F ⟶ V := B.map f
  refine ⟨⟨V, fun n => (I.X n).property, hI, ⟨m, fun n hn U => ?_⟩, u,
    (localQuasiIso_iff J u).mpr ?_⟩⟩
  · exact ((evaluation _ (ModuleCat.{0} ℤ)).obj U).map_isZero
      ((sheafToPresheaf J (ModuleCat.{0} ℤ)).map_isZero (I.isZero_of_isStrictlyGE m n hn))
  · have hc := isIso_integralCounit J I
    have he : L.map f ≫ A.counit.app I = i :=
      (A.homEquiv_counit P I f).symm.trans ((A.homEquiv P I).symm_apply_apply _)
    change QuasiIso (L.map f)
    rw [← quasiIso_iff_comp_right _ (A.counit.app I), he]
    exact hi

variable {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Cxℤ} (M : IntegralModel J F)

/-- The derived global sections of the hypersheaf associated to `F`, computed with a model. -/
@[expose] def IntegralModel.sections [HasLimitsOfShape Cᵒᵖ Cxℤ] : Dℤ :=
  DerivedCategory.Q.obj (limit M.val)

/-- Restriction of derived global sections to an object of the site. -/
@[expose] def IntegralModel.restrict [HasLimitsOfShape Cᵒᵖ Cxℤ] (U : C) :
    M.sections ⟶ DerivedCategory.Q.obj (M.val.obj (op U)) :=
  DerivedCategory.Q.map (limit.π M.val (op U))

/-- The restriction maps of derived sections are compatible with the arrows of the site. -/
theorem IntegralModel.restrict_map [HasLimitsOfShape Cᵒᵖ Cxℤ] {U V : C} (f : U ⟶ V) :
    M.restrict V ≫ DerivedCategory.Q.map (M.val.map f.op) = M.restrict U :=
  (DerivedCategory.Q.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Q.map (limit.w M.val f.op))

end Models

/-! ### Forms on the affine charts and their Zariski and étale hypercohomology -/

variable (Y : SmSch)

/-- Paper: Complete §I.3.1.1, p. 73. The complexes `Ω^•_{A_U/ℤ}` on the affine étale charts `U` of
`X`. -/
@[expose] def etaleForms : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cxℤ := Descent.chartRings Y ⋙ forms

/-- Paper: Complete §I.3.1.1, p. 73. The complexes `Ω^•_{Γ(U)/ℤ}` on the affine opens `U` of `X`. -/
@[expose] def zariskiForms : (AffOpens Y)ᵒᵖ ⥤ Cxℤ := (openChart Y).op ⋙ etaleForms Y

/-- Limits of complexes over the affine étale charts exist, since these charts form an essentially
small category. -/
instance instHasLimitsAffineEtaleIntegral : HasLimitsOfShape (Y.obj.AffineEtale)ᵒᵖ Cxℤ :=
  haveI : HasLimitsOfSize.{0, 0} Cxℤ := ⟨fun _ _ => inferInstance⟩
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

section FormsBound

private theorem forms_isZero (A : SmoothZ) (n : ℤ) (hn : n < 0) :
    IsZero ((forms.obj A).X n) :=
  CochainComplex.isZero_of_isStrictlyGE ((deRham.obj A).extend ComplexShape.embeddingUpNat) 0 n hn

end FormsBound

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. Models of `RΓ(X_Zar, Ω^•_{X/ℤ})` exist. The object
`RΓ_dR(X/ℤ)` of the theorem is `M.sections` for a model `M` of `zariskiForms X`. -/
theorem exists_zariskiForms_model : Nonempty (IntegralModel (zariski Y) (zariskiForms Y)) := by
  exact @exists_integralModel _ (inferInstance : Category.{0} (AffOpens Y)) _ _ _ _
    ⟨0, fun n hn U => forms_isZero ((Descent.chartRings Y).obj ((openChart Y).op.obj U)) n hn⟩

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. Models of `RΓ(X_ét, Ω^•_{X/ℤ})` exist. -/
theorem exists_etaleForms_model :
    Nonempty (IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y)) := by
  exact @exists_integralModel _ (inferInstance : Category.{0} Y.obj.AffineEtale) _ _ _ _
    ⟨0, fun n hn U => forms_isZero ((Descent.chartRings Y).obj U) n hn⟩

variable {Y}

section ModelResolution

local notation "ModZ" => (ModuleCat ℤ : Type 1)
variable {C : Type*} [Category* C] {J : GrothendieckTopology C} [HasSheafify J ModZ]
  {F : Cᵒᵖ ⥤ Cxℤ} (M : IntegralModel J F)

private def modelComplex : CochainComplex (Sheaf J ModZ) ℤ where
  X n := ⟨(diagramComplex M.val).X n, M.isSheaf n⟩
  d i j := ⟨(diagramComplex M.val).d i j⟩
  shape i j hij := Sheaf.hom_ext ((diagramComplex M.val).shape i j hij)
  d_comp_d' i j k _ _ := Sheaf.hom_ext ((diagramComplex M.val).d_comp_d i j k)

private theorem modelComplex_plus : CochainComplex.plus _ (modelComplex M) := by
  obtain ⟨m, hm⟩ := M.bounded
  refine ⟨m, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact Sheaf.hom_ext (NatTrans.ext (funext fun U => (hm n hn U).eq_of_src _ _))

private def modelResolution :
    ((presheafToSheaf J ModZ).mapHomologicalComplex (.up ℤ)).obj (diagramComplex F) ⟶
      modelComplex M :=
  ((integralAdjunction J).homEquiv (diagramComplex F) (modelComplex M)).symm
    (diagramComplexMap M.unit)

private theorem modelResolution_quasiIso : QuasiIso (modelResolution M) := by
  let A := integralAdjunction J
  have := isIso_integralCounit J (modelComplex M)
  have he : modelResolution M = _ :=
    A.homEquiv_counit (diagramComplex F) (modelComplex M) (diagramComplexMap M.unit)
  rw [he, quasiIso_iff_comp_right]
  exact (localQuasiIso_iff J M.unit).mp M.isLocal

private theorem modelResolution_fac :
    (integralAdjunction J).unit.app (diagramComplex F) ≫
      ((sheafToPresheaf J ModZ).mapHomologicalComplex (.up ℤ)).map (modelResolution M) =
        diagramComplexMap M.unit :=
  ((integralAdjunction J).homEquiv_unit _ (modelComplex M) (modelResolution M)).symm.trans
    (((integralAdjunction J).homEquiv (diagramComplex F) (modelComplex M)).apply_symm_apply _)

private theorem modelComplex_isKInjective : (modelComplex M).IsKInjective := by
  obtain ⟨m, hm⟩ := modelComplex_plus M
  have (n : ℤ) : Injective ((modelComplex M).X n) := M.injective n
  exact CochainComplex.isKInjective_of_injective _ m

-- Comparison of resolutions, keeping the homotopy under the original diagram.
private theorem compareModels (N : IntegralModel J F) :
    ∃ e : HomotopyEquiv (diagramComplex M.val) (diagramComplex N.val),
      Nonempty (Homotopy (diagramComplexMap M.unit ≫ e.hom) (diagramComplexMap N.unit)) := by
  have := modelComplex_isKInjective M
  have := modelComplex_isKInjective N
  have := modelResolution_quasiIso M
  have := modelResolution_quasiIso N
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (modelResolution M) (modelResolution N)).1
  have hf : QuasiIso f := by
    rw [← quasiIso_iff_comp_left (modelResolution M),
      ← DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J ModZ),
      DerivedCategory.Q_map_eq_of_homotopy (Sheaf J ModZ) h]
    infer_instance
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  let R := sheafToPresheaf J ModZ
  let R₀ := R.mapHomologicalComplex (.up ℤ)
  let u := (integralAdjunction J).unit.app (diagramComplex F)
  have hh := (R.mapHomotopy h).compLeft u
  change Homotopy (u ≫ R₀.map (modelResolution M ≫ e.hom)) (u ≫ R₀.map (modelResolution N)) at hh
  have hM : u ≫ R₀.map (modelResolution M) = diagramComplexMap M.unit := modelResolution_fac M
  have hN : u ≫ R₀.map (modelResolution N) = diagramComplexMap N.unit := modelResolution_fac N
  rw [R₀.map_comp, ← Category.assoc, hM, hN] at hh
  exact ⟨R.mapHomotopyEquiv e, ⟨hh⟩⟩

end ModelResolution

section IntegralSections

open HomologicalComplex
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat

private def limitComplexIso {C : Type*} [Category* C]
    [HasLimitsOfShape Cᵒᵖ Cxℤ] [HasLimitsOfShape Cᵒᵖ ModZ] (F : Cᵒᵖ ⥤ Cxℤ) :
    limit F ≅ ((lim : (Cᵒᵖ ⥤ ModZ) ⥤ ModZ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (diagramComplex F) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => preservesLimitIso (HomologicalComplex.eval _ _ n) F) (by
      intro i j _
      apply limit.hom_ext
      intro U
      let ei := HomologicalComplex.eval ModZ (ComplexShape.up ℤ) i
      let ej := HomologicalComplex.eval ModZ (ComplexShape.up ℤ) j
      let d := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModZ (ComplexShape.up ℤ) i j)
      change ((preservesLimitIso ei F).hom ≫ lim.map d) ≫ limit.π (F ⋙ ej) U =
        ((limit F).d i j ≫ (preservesLimitIso ej F).hom) ≫ limit.π (F ⋙ ej) U
      rw [Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc,
        Category.assoc, preservesLimitIso_hom_π]
      exact (limit.π F U).comm i j)

-- Keep the map of diagrams, so that the isomorphism on limits also commutes
-- with each projection. The homotopy under the unit survives evaluation.
private theorem compareModelMaps {C : Type*} [Category* C] [HasLimitsOfShape Cᵒᵖ Cxℤ]
    [HasLimitsOfShape Cᵒᵖ ModZ] {J : GrothendieckTopology C} [HasSheafify J ModZ]
    {F : Cᵒᵖ ⥤ Cxℤ} (M N : IntegralModel J F) :
    ∃ f : M.val ⟶ N.val, IsIso (DerivedCategory.Q.map (limMap f)) ∧ ∀ U,
      DerivedCategory.Q.map (M.unit.app U) ≫ DerivedCategory.Q.map (f.app U) =
        DerivedCategory.Q.map (N.unit.app U) := by
  obtain ⟨e, ⟨h⟩⟩ := compareModels M N
  let f : M.val ⟶ N.val := HomologicalComplex.complexOfFunctorsToFunctorToComplex.map e.hom
  let L : (Cᵒᵖ ⥤ ModZ) ⥤ ModZ := lim
  let : L.Additive := Functor.additive_of_preserves_binary_products L
  let t := L.mapHomotopyEquiv e
  refine ⟨f, (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ?_, fun U => ?_⟩
  · have hn : limMap f ≫ (limitComplexIso N.val).hom = (limitComplexIso M.val).hom ≫ t.hom := by
      apply HomologicalComplex.hom_ext
      intro n
      exact (preservesLimitNatIso (HomologicalComplex.eval ModZ _ n)).hom.naturality f
    apply (quasiIso_iff_comp_right (limMap f) (limitComplexIso N.val).hom).mp
    rw [hn]
    exact (quasiIso_iff_comp_left (limitComplexIso M.val).hom t.hom).mpr t.quasiIso_hom
  · rw [← DerivedCategory.Q.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy ModZ (((evaluation _ ModZ).obj U).mapHomotopy h)

private theorem isIso_limitPre_dense {C E A : Type*} [Category* C] [Category* E]
    [Category* A] (J : GrothendieckTopology E) (u : C ⥤ E)
    [u.IsCoverDense J] [u.IsLocallyFull J] (F : Eᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf J F) [HasLimit F] [HasLimit (u.op ⋙ F)] :
    IsIso (limit.pre F u.op) := by
  apply isIso_of_yoneda_map_bijective
  intro X
  let e := (limit.isLimit F).homEquiv (W := X)
  let e' := (limit.isLimit (u.op ⋙ F)).homEquiv (W := X)
  have h := u.whiskerLeft_obj_map_bijective_of_isCoverDense (K := J)
    ((Functor.const _).obj X) F hF
  have hh : (fun f => e' (f ≫ limit.pre F u.op)) =
      (fun f => Functor.whiskerLeft u.op (e f)) := by
    funext f
    apply NatTrans.ext
    funext U
    exact Category.assoc _ _ _ |>.trans (congrArg (f ≫ ·) (limit.pre_π F u.op U))
  have hcomp : Function.Bijective (e' ∘ fun f => f ≫ limit.pre F u.op) := by
    rw [Function.comp_def, hh]
    exact h.comp e.bijective
  exact (Function.Bijective.of_comp_iff' e'.bijective _).1 hcomp

private theorem affineEtaleModuleLimits (Y : SmSch) :
    HasLimitsOfShape (Y.obj.AffineEtale)ᵒᵖ ModZ :=
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

attribute [local instance] affineEtaleModuleLimits

private def diagramExtendIso {C : Type*} [Category* C]
    (P : CochainComplex (Cᵒᵖ ⥤ ModZ) ℕ) :
    (P.extend emb).asFunctor ≅ P.asFunctor ⋙ ComplexShape.embeddingUpNat.extendFunctor ModZ :=
  NatIso.ofComponents
    (fun U => (mapHomologicalComplexExtendIso ((evaluation _ ModZ).obj U) P emb).symm)
    (fun f => mapHomologicalComplexExtendIso_inv_naturality_functor
      ((evaluation _ ModZ).obj _) P ((evaluation _ ModZ).map f) emb)

private def chartΓ (Y : SmSch) :
    let Yid : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
    Descent.restrictCharts Y ℤ ⋙ lim ≅
      sheafToPresheaf Y.obj.smallEtaleTopology ModZ ⋙ (evaluation _ _).obj (op Yid) := by
  dsimp only
  let u := Scheme.AffineEtale.Spec Y.obj
  let J := Y.obj.smallEtaleTopology
  let top : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
  let ht : IsTerminal top := IsTerminal.ofUnique (h := fun W =>
    ⟨⟨MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial⟩, fun f => by
      apply MorphismProperty.Comma.Hom.ext'
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)⟩)
  let hπ (F : Sheaf J ModZ) := isIso_π_of_isInitial ht.op F.obj
  let hpre (F : Sheaf J ModZ) := isIso_limitPre_dense J u F.obj F.property
  refine NatIso.ofComponents (fun F =>
    (@asIso _ _ _ _ (limit.pre F.obj u.op) (hpre F)).symm ≪≫
      @asIso _ _ _ _ (limit.π F.obj (op top)) (hπ F)) ?_
  intro F G f
  have hnat : limMap (Functor.whiskerLeft u.op f.hom) ≫ inv (limit.pre G.obj u.op) =
      inv (limit.pre F.obj u.op) ≫ limMap f.hom := by
    let := hpre F
    let := hpre G
    apply (cancel_mono (limit.pre G.obj u.op)).1
    apply limit.hom_ext
    intro V
    simp only [Category.assoc, limit.pre_π]
    rw [limit.inv_pre_π, limMap_π, limMap_π, limit.inv_pre_π_assoc]
    rfl
  change limMap (Functor.whiskerLeft u.op f.hom) ≫
      (inv (limit.pre G.obj u.op) ≫ limit.π G.obj (op top)) =
    (inv (limit.pre F.obj u.op) ≫ limit.π F.obj (op top)) ≫ f.hom.app (op top)
  rw [← Category.assoc, hnat, Category.assoc, limMap_π, Category.assoc]

-- Turn the small-site injective resolution into a model on the affine basis.
private theorem modelOfChartResolution
    (I : CochainComplex (Sheaf Y.obj.smallEtaleTopology ModZ) ℕ)
    (f : Descent.chartComplex Y deRham ⟶
      ((Descent.restrictCharts Y ℤ).mapHomologicalComplex (.up ℕ)).obj I)
    (hi : ∀ n, Injective (I.X n))
    (hf : QuasiIso (((presheafToSheaf (Scheme.AffineEtale.topology Y.obj) ModZ).mapHomologicalComplex
      (.up ℕ)).map f)) :
    ∃ M : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y),
      M.val = (((Descent.restrictCharts Y ℤ).mapHomologicalComplex upZ).obj
        (I.extend emb)).asFunctor := by
  let J := Scheme.AffineEtale.topology Y.obj
  let A := Descent.restrictCharts Y ℤ
  let L := presheafToSheaf J ModZ
  let P := Descent.chartComplex Y deRham
  let V := (A.mapHomologicalComplex upZ).obj (I.extend emb)
  let f₀ := extendMap f emb ≫ (mapHomologicalComplexExtendIso A I emb).hom
  have hf₀ : QuasiIso ((L.mapHomologicalComplex upZ).map f₀) := by
    dsimp only [f₀]
    rw [Functor.map_comp, quasiIso_iff_comp_right]
    exact (quasiIso_mapHomologicalComplex_map_extendMap_iff L emb f).mpr hf
  let e : (P.extend emb).asFunctor ≅ etaleForms Y := diagramExtendIso P
  let u := e.inv ≫ complexOfFunctorsToFunctorToComplex.map f₀
  let E := Scheme.AffineEtale.sheafEquiv Y.obj ModZ
  refine ⟨⟨V.asFunctor, (fun n => (E.inverse.obj ((I.extend emb).X n)).property),
    (fun n => E.inverse.injective_obj_of_injective
      (inferInstance : Injective ((I.extend emb).X n))), ?_, u,
    (localQuasiIso_iff J u).mpr ?_⟩, rfl⟩
  · exact ⟨0, fun n hn U => ((evaluation _ ModZ).obj U).map_isZero
      (A.map_isZero (CochainComplex.isZero_of_isStrictlyGE (I.extend emb) 0 n hn))⟩
  · have : IsIso (diagramComplexMap e.inv) :=
      @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n =>
        (Functor.isoWhiskerRight e.symm (HomologicalComplex.eval _ _ n)).isIso_hom)
    let p := (L.mapHomologicalComplex upZ).map (diagramComplexMap e.inv)
    have : IsIso p := (L.mapHomologicalComplex upZ).map_isIso (diagramComplexMap e.inv)
    have hq : QuasiIso (p ≫ (L.mapHomologicalComplex upZ).map f₀) :=
      (quasiIso_iff_comp_left p _).mpr hf₀
    exact ((L.mapHomologicalComplex upZ).map_comp (diagramComplexMap e.inv) f₀).symm ▸ hq

private theorem chartSections (M : IntegralModel (Scheme.AffineEtale.topology Y.obj)
    (etaleForms Y)) : Nonempty (M.sections ≅ Descent.etaleSections Y deRham) := by
  obtain ⟨I, f, hi, hf, ⟨he⟩⟩ := Descent.exists_chart_resolution Y deRham
  obtain ⟨N, hN⟩ := modelOfChartResolution I f hi hf
  obtain ⟨g, hg, _⟩ := compareModelMaps M N
  let e : M.sections ≅ N.sections := @asIso _ _ _ _ (DerivedCategory.Q.map (limMap g)) hg
  let A := Descent.restrictCharts Y ℤ
  let : A.Additive := by
    change (sheafToPresheaf Y.obj.smallEtaleTopology ModZ ⋙
      (Functor.whiskeringLeft _ _ ModZ).obj (Scheme.AffineEtale.Spec Y.obj).op).Additive
    infer_instance
  let Γ := sheafToPresheaf Y.obj.smallEtaleTopology ModZ ⋙
    (evaluation _ _).obj (op (MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance))
  let eΓ : A ⋙ lim ≅ Γ := chartΓ Y
  have hn : Nonempty (limit N.val ≅ (Γ.mapHomologicalComplex upZ).obj (I.extend emb)) := by
    rw [hN]
    exact ⟨limitComplexIso _ ≪≫
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (A ⋙ (lim : (Y.obj.AffineEtaleᵒᵖ ⥤ ModZ) ⥤ ModZ))) upZ).app (I.extend emb)).symm ≪≫
      (NatIso.mapHomologicalComplex eΓ upZ).app (I.extend emb)⟩
  exact ⟨e ≪≫ DerivedCategory.Q.mapIso hn.some ≪≫
    DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso Γ I emb).symm ≪≫ he.symm⟩

end IntegralSections

section AcyclicTerms

local notation "ModZ" => (ModuleCat ℤ : Type 1)
variable {C : Type*} [Category* C] {J : GrothendieckTopology C} [HasSheafify J ModZ]
  {F : Cᵒᵖ ⥤ Cxℤ}
local notation "sectionsAt" U:arg => (sheafToPresheaf J ModZ ⋙ Functor.obj (evaluation _ ModZ) U)

-- An extension by zero of a complex of sheaves is already a sheaf in every degree.
private theorem isIso_termsToSheaf (S : ℕ → Sheaf J ModZ)
    (e : ∀ q : ℕ, (diagramComplex F).X q ≅ (S q).obj)
    (hz : ∀ n : ℤ, n < 0 → IsZero ((diagramComplex F).X n)) :
    IsIso ((integralAdjunction J).unit.app (diagramComplex F)) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  cases n with
  | ofNat q =>
    exact isIso_toSheafify _ ((Presheaf.isSheaf_of_iso_iff (e q)).mpr (S q).property)
  | negSucc q =>
    have h := hz (.negSucc q) (Int.negSucc_lt_zero q)
    exact h.isIso ((sheafToPresheaf J ModZ).map_isZero
      ((presheafToSheaf J ModZ).map_isZero h)) _

variable [EnoughInjectives (Sheaf J ModZ)]
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Both the sheafified source and its injective resolution are acyclic for sections on U.
private theorem resolutionAt_quasiIso (M : IntegralModel J F) (U : Cᵒᵖ)
    (S : ℕ → Sheaf J ModZ) (e : ∀ q : ℕ, (diagramComplex F).X q ≅ (S q).obj)
    (hz : ∀ n : ℤ, n < 0 → IsZero ((diagramComplex F).X n))
    (ha : ∀ q p : ℕ, 0 < p → IsZero (((sectionsAt U).rightDerived p).obj (S q))) :
    QuasiIso (((sectionsAt U).mapHomologicalComplex (.up ℤ)).map (modelResolution M)) := by
  let G := sectionsAt U
  have := modelResolution_quasiIso M
  refine G.quasiIso_mapHomologicalComplex_of_rightAcyclic (modelResolution M)
    ⟨0, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (presheafToSheaf J ModZ).map_isZero (hz n hn)⟩ (modelComplex_plus M) ?_ ?_
  · intro n
    cases n with
    | ofNat q =>
      let i := (presheafToSheaf J ModZ).mapIso (e q) ≪≫
        asIso ((sheafificationAdjunction J ModZ).counit.app (S q))
      refine (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat G _).mpr fun p hp => ?_
      exact (ha q p hp).of_iso ((G.rightDerived p).mapIso i)
    | negSucc q =>
      have := ((presheafToSheaf J ModZ).map_isZero
        (hz (.negSucc q) (Int.negSucc_lt_zero q))).injective
      exact G.rightAcyclic_of_injective
        ((presheafToSheaf J ModZ).obj ((diagramComplex F).X (.negSucc q)))
  · intro n
    have : Injective ((modelComplex M).X n) := M.injective n
    exact G.rightAcyclic_of_injective _

-- Keep the specified unit of the model when evaluating the resolution.
private theorem isIso_unit_of_acyclic (M : IntegralModel J F) (U : Cᵒᵖ)
    (S : ℕ → Sheaf J ModZ) (e : ∀ q : ℕ, (diagramComplex F).X q ≅ (S q).obj)
    (hz : ∀ n : ℤ, n < 0 → IsZero ((diagramComplex F).X n))
    (ha : ∀ q p : ℕ, 0 < p → IsZero (((sectionsAt U).rightDerived p).obj (S q))) :
    IsIso (DerivedCategory.Q.map (M.unit.app U)) := by
  let η := (integralAdjunction J).unit.app (diagramComplex F)
  let E := ((evaluation Cᵒᵖ ModZ).obj U).mapHomologicalComplex (.up ℤ)
  have : IsIso η := isIso_termsToSheaf S e hz
  let R := (sheafToPresheaf J ModZ).mapHomologicalComplex (.up ℤ)
  have he : E.map (diagramComplexMap M.unit) = E.map η ≫ E.map (R.map (modelResolution M)) :=
    (congrArg E.map (modelResolution_fac M).symm).trans (E.map_comp η _)
  have hq : QuasiIso (E.map (diagramComplexMap M.unit)) := by
    rw [he]
    exact (quasiIso_iff_comp_left (E.map η) (E.map (R.map (modelResolution M)))).mpr
      (resolutionAt_quasiIso M U S e hz ha)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq

end AcyclicTerms

section ZariskiAcyclic

open Descent HomologicalComplex
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "upN" => ComplexShape.up ℕ

-- The restriction of an injective étale sheaf to the Zariski basis is injective.
-- Compare with the affine-open restriction in Globalisation.ThreeValues.
private def affineOpens (Y : SmSch) : AffOpens Y ⥤ Y.obj.Opens where
  obj U := U.1
  map f := homOfLE (leOfHom f)

private def affineOpensFullyFaithful (Y : SmSch) : (affineOpens Y).FullyFaithful where
  preimage f := homOfLE (leOfHom f)

private theorem affineOpensCoverDense (Y : SmSch) :
    (affineOpens Y).IsCoverDense (Opens.grothendieckTopology Y.obj) where
  is_cover U x hx := by
    obtain ⟨V, hV, hxV, hVU⟩ := affine_isOpenBasis Y x U hx
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, Category.id_comp _⟩, hxV⟩

private def openChartComparison (Y : SmSch) :
    openChart Y ⋙ Scheme.AffineEtale.Spec Y.obj ≅ affineOpens Y ⋙ opensToEtale Y.obj :=
  NatIso.ofComponents (fun U =>
    { hom := MorphismProperty.Over.homMk U.2.isoSpec.inv (U.2.isoSpec_inv_ι) trivial
      inv := MorphismProperty.Over.homMk U.2.isoSpec.hom U.2.isoSpec_hom_fromSpec trivial
      hom_inv_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.inv_hom_id
      inv_hom_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.hom_inv_id }) (fun {_ V} _ =>
    @Subsingleton.elim _ (subsingleton_hom_opensToEtale _ (V : AffOpens Y).1) _ _)

private theorem zariski_inducedTopology (Y : SmSch) :
    zariski Y = (affineOpens Y).inducedTopology (Opens.grothendieckTopology Y.obj) := by
  let := (affineOpensFullyFaithful Y).full
  let := (affineOpensFullyFaithful Y).faithful
  let := affineOpensCoverDense Y
  ext U sieve
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  constructor
  · intro h x hx
    obtain ⟨V, f, hf, hxV⟩ := h x hx
    exact ⟨V.1, (affineOpens Y).map f, Sieve.image_mem_functorPushforward _ sieve hf, hxV⟩
  · intro h x hx
    obtain ⟨V, f, ⟨W, g, k, hk, rfl⟩, hxV⟩ := h x hx
    exact ⟨W, g, hk, (leOfHom k) hxV⟩

private theorem restrictToOpens (Y : SmSch) (F : Sheaf Y.obj.smallEtaleTopology ModZ) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((openChart Y).op ⋙ (restrictCharts Y ℤ).obj F),
      Injective F → Injective (⟨_, h⟩ : Sheaf (zariski Y) ModZ) := by
  rw [zariski_inducedTopology]
  let := (affineOpensFullyFaithful Y).full
  let := (affineOpensFullyFaithful Y).faithful
  let := affineOpensCoverDense Y
  let O := Opens.grothendieckTopology Y.obj
  let J := (affineOpens Y).inducedTopology O
  let z := (affineOpens Y).sheafInducedTopologyEquivOfIsCoverDense O ModZ
  let u := opensToEtale Y.obj
  let P := u.sheafPushforwardContinuous ModZ O Y.obj.smallEtaleTopology
  let L := Functor.sheafPullbackConstruction.sheafPullback u ModZ O Y.obj.smallEtaleTopology
  let adj : L ⊣ P := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
  let : PreservesFiniteLimits (u.op.lan : (_ ⥤ ModZ) ⥤ (_ ⥤ ModZ)) :=
    Stacks.Topology.lan_preservesFiniteLimits_of_flat u (fun W => by
      have : IsFiltered (CostructuredArrow u.op W) :=
        IsFiltered.of_equivalence (structuredArrowOpEquivalence u (unop W))
      infer_instance)
  let : PreservesFiniteLimits L := by
    change PreservesFiniteLimits (sheafToPresheaf O ModZ ⋙ u.op.lan ⋙
      presheafToSheaf Y.obj.smallEtaleTopology ModZ)
    infer_instance
  let e₂ : (openChart Y).op ⋙ ((Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj) ≅
      (z.inverse.obj (P.obj F)).obj :=
    Functor.isoWhiskerRight (NatIso.op (openChartComparison Y)).symm F.obj
  let e := e₂.symm
  let h := (Presheaf.isSheaf_of_iso_iff (J := J) e).1 (z.inverse.obj (P.obj F)).property
  refine ⟨h, fun hF => ?_⟩
  have hZ := z.inverse.injective_obj_of_injective (adj.map_injective F hF)
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf J ModZ).preimageIso
    (X := z.inverse.obj (P.obj F)) (Y := (⟨_, h⟩ : Sheaf J ModZ)) e) hZ

private def zarCharts (Y : SmSch) : Sheaf Y.obj.smallEtaleTopology ModZ ⥤
    Sheaf (zariski Y) ModZ where
  obj F := ⟨_, (restrictToOpens Y F).choose⟩
  map f := ⟨Functor.whiskerLeft (openChart Y).op ((restrictCharts Y ℤ).map f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem zarCharts_additive (Y : SmSch) : (zarCharts Y).Additive := ⟨by intros; rfl⟩

attribute [local instance] zarCharts_additive

private theorem sheafQuasiIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [R.Additive] [R.Full] [R.Faithful] [L.PreservesHomology] (a : L ⊣ R)
    {I I' : CochainComplex D ℕ} (f : I ⟶ I') (h : QuasiIso ((R.mapHomologicalComplex upN).map f)) :
    QuasiIso f := by
  let b := a.mapHomologicalComplexAdjunction upN
  have e := b.counit.naturality f
  rw [Functor.id_map] at e
  rw [← quasiIso_iff_comp_left (b.counit.app I), ← e,
    quasiIso_iff_comp_right]
  exact quasiIso_map_of_preservesHomology ((R.mapHomologicalComplex upN).map f) L

local notation "J" => zariski Y
local notation "sectionsAt" U:arg => (sheafToPresheaf (J) ModZ ⋙ Functor.obj (evaluation _ ModZ) U)

-- Restriction need only be exact on this resolution. This follows after evaluating
-- its underlying presheaves, by affine vanishing on the small étale site.
private def zarFormsResolution (q : ℕ) (I : InjectiveResolution (etaleFormsSheaf Y q)) :
    InjectiveResolution ((zarCharts Y).obj (etaleFormsSheaf Y q)) where
  cocomplex := ((zarCharts Y).mapHomologicalComplex upN).obj I.cocomplex
  injective n := (restrictToOpens Y (I.cocomplex.X n)).choose_spec (I.injective n)
  ι := (singleMapHomologicalComplex (zarCharts Y) upN 0).inv.app _ ≫
    ((zarCharts Y).mapHomologicalComplex upN).map I.ι
  quasiIso := by
    rw [quasiIso_iff_comp_left]
    apply sheafQuasiIso (sheafificationAdjunction (J) ModZ)
    exact (quasiIso_iff_evaluation _).mpr fun U =>
      (formsResolution_onChart Y q I ((openChart Y).obj U.unop)).1

private theorem zarForms_acyclic (U : (AffOpens Y)ᵒᵖ) (q p : ℕ) (hp : 0 < p) :
    IsZero (((sectionsAt U).rightDerived p).obj ((zarCharts Y).obj (etaleFormsSheaf Y q))) := by
  let I := injectiveResolution (etaleFormsSheaf Y q)
  refine IsZero.of_iso ?_ ((zarFormsResolution q I).isoRightDerivedObj (sectionsAt U) p)
  exact (formsResolution_onChart Y q I ((openChart Y).obj U.unop)).2 p hp

private def zariskiForms_termIso (Y : SmSch) (q : ℕ) :
    (diagramComplex (zariskiForms Y)).X q ≅ ((zarCharts Y).obj (etaleFormsSheaf Y q)).obj :=
  Functor.isoWhiskerLeft (openChart Y).op
    (Functor.isoWhiskerLeft (chartRings Y ⋙ deRham)
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso ModZ (i := q) (i' := (q : ℤ)) rfl) ≪≫
        (etaleFormsSheafIso Y q).symm)

private theorem zariskiForms_negative (Y : SmSch) (n : ℤ) (hn : n < 0) :
    IsZero ((diagramComplex (zariskiForms Y)).X n) :=
  Functor.isZero _ fun U => forms_isZero ((chartRings Y).obj ((openChart Y).op.obj U)) n hn

end ZariskiAcyclic

/-- Paper: Complete Theorem I.3.1.1.1 (proof), pp. 73–74. On an affine open the sections of the Zariski
hypersheaf of forms are the complex of forms: the terms are quasi-coherent sheaves, so they have no
higher cohomology on affine schemes. -/
theorem isIso_zariskiForms_unit (M : IntegralModel (zariski Y) (zariskiForms Y))
    (U : (AffOpens Y)ᵒᵖ) : IsIso (DerivedCategory.Q.map (M.unit.app U)) := by
  exact isIso_unit_of_acyclic M U (fun q => (zarCharts Y).obj (Descent.etaleFormsSheaf Y q))
    (zariskiForms_termIso Y) (zariskiForms_negative Y) (zarForms_acyclic U)

section EtaleAcyclic

open Descent
local notation "ModZ" => (ModuleCat ℤ : Type 1)

-- Compute additivity and exactness before specializing to the two sheaf categories.
private def basisResolution {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (E : C ≌ D) {F : D} (I : InjectiveResolution F) : InjectiveResolution (E.inverse.obj F) := by
  have : E.inverse.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full E.inverse
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  exact E.inverse.mapInjectiveResolution I

private theorem etaleForms_acyclic (U : Y.obj.AffineEtaleᵒᵖ) (q p : ℕ) (hp : 0 < p) :
    let G := sheafToPresheaf (Scheme.AffineEtale.topology Y.obj) ModZ ⋙ (evaluation _ ModZ).obj U
    IsZero ((G.rightDerived p).obj
      ((Scheme.AffineEtale.sheafEquiv Y.obj ModZ).inverse.obj (etaleFormsSheaf Y q))) := by
  intro G
  let I := injectiveResolution (etaleFormsSheaf Y q)
  let R := basisResolution (Scheme.AffineEtale.sheafEquiv Y.obj ModZ) I
  refine IsZero.of_iso ?_ (R.isoRightDerivedObj G p)
  exact (formsResolution_onChart Y q I U.unop).2 p hp

private def etaleForms_termIso (Y : SmSch) (q : ℕ) :
    (diagramComplex (etaleForms Y)).X q ≅
      ((Scheme.AffineEtale.sheafEquiv Y.obj ModZ).inverse.obj (etaleFormsSheaf Y q)).obj :=
  Functor.isoWhiskerLeft (chartRings Y ⋙ deRham)
    (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso ModZ (i := q) (i' := (q : ℤ)) rfl) ≪≫
      (etaleFormsSheafIso Y q).symm

end EtaleAcyclic

/-- Paper: Complete Theorem I.3.1.1.1 (proof), pp. 73–74. On an affine étale chart the sections of the
étale hypersheaf of forms are the complex of forms. -/
theorem isIso_etaleForms_unit
    (M : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y))
    (U : (Y.obj.AffineEtale)ᵒᵖ) : IsIso (DerivedCategory.Q.map (M.unit.app U)) := by
  let E := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} ℤ)
  refine isIso_unit_of_acyclic M U (fun q => E.inverse.obj (Descent.etaleFormsSheaf Y q))
    (etaleForms_termIso Y) ?_ (etaleForms_acyclic U)
  exact fun n hn => Functor.isZero _ fun V => forms_isZero ((Descent.chartRings Y).obj V) n hn

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The étale hypercohomology of the complex of forms is the
étale hypercohomology constructed on the small étale site in Chapter I.3. -/
theorem etaleForms_sections (M : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y)) :
    Nonempty (M.sections ≅ Descent.etaleSections Y deRham) := by
  exact chartSections M

/-! ### De Rham cohomology as a functor -/

/-- Paper: Complete §I.3.1.1, p. 73. The functor of points `A ↦ X(A)` of a smooth scheme `X` on smooth
`ℤ`-algebras, functorially in `X`. -/
@[expose] def smoothPoints : SmSch ⥤ SmoothZ ⥤ Type :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj Hab.TaylorNatural.smoothSpec.rightOp

theorem smoothPoints_obj (X : SmSch) (A : SmoothZ) :
    (smoothPoints.obj X).obj A = (Hab.TaylorNatural.smoothSpec.obj (op A) ⟶ X) := by rfl

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The functor `X ↦ RΓ_dR(X/ℤ)` on smooth schemes over `ℤ`
with its pullback maps: the derived sections of `A ↦ Ω^•_{A/ℤ}` over the points of `X` with values in
smooth `ℤ`-algebras. It takes values in `ℤ`-modules of the next universe;
`deRhamCohomology_zariski` identifies it with Zariski hypercohomology. -/
@[expose] def deRhamCohomology : SmSchᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} ℤ) :=
  smoothPoints.op ⋙ pointSections deRham

/-- Characterizing lemma for `deRhamCohomology`. -/
theorem deRhamCohomology_def : deRhamCohomology = smoothPoints.op ⋙ pointSections deRham := by rfl

/-- The homomorphism `A ⟶ B` of a point of `Spec A` with values in `B`. -/
@[expose] def pointRing {A B : SmoothZ}
    (x : Hab.TaylorNatural.smoothSpec.obj (op B) ⟶ Hab.TaylorNatural.smoothSpec.obj (op A)) :
    A ⟶ B :=
  ObjectProperty.homMk (Spec.preimage (R := A.obj) (S := B.obj) x.hom)

theorem pointRing_map {A B : SmoothZ} (f : A ⟶ B) :
    pointRing (Hab.TaylorNatural.smoothSpec.map f.op) = f :=
  ObjectProperty.hom_ext _ (Spec.map_injective (Spec.map_preimage _))

theorem pointRing_comp {A B C : SmoothZ}
    (y : Hab.TaylorNatural.smoothSpec.obj (op C) ⟶ Hab.TaylorNatural.smoothSpec.obj (op B))
    (x : Hab.TaylorNatural.smoothSpec.obj (op B) ⟶ Hab.TaylorNatural.smoothSpec.obj (op A)) :
    pointRing (y ≫ x) = pointRing x ≫ pointRing y :=
  ObjectProperty.hom_ext _ (Spec.preimage_comp (R := C.obj) (S := B.obj) (T := A.obj) y.hom x.hom)

/-- Pullback of forms along the points of an affine scheme. -/
@[expose] def formsFamily :
    PointFamily deRham (Hab.TaylorNatural.smoothSpec.rightOp ⋙ smoothPoints.op) deRham where
  map A B x := deRham.map (pointRing (A := A) (B := B) x)
  map_arrow A {B B'} g x :=
    (deRham.map_comp _ _).symm.trans (congrArg deRham.map
      ((congrArg (pointRing (A := A) (B := B) x ≫ ·) (pointRing_map g).symm).trans
        (pointRing_comp (A := A) (B := B) (C := B') (Hab.TaylorNatural.smoothSpec.map g.op) x).symm))
  map_index {A A'} g B x :=
    (deRham.map_comp _ _).symm.trans (congrArg deRham.map
      ((congrArg (· ≫ pointRing (A := A') (B := B) x) (pointRing_map g).symm).trans
        (pointRing_comp (A := A) (B := A') (C := B) x (Hab.TaylorNatural.smoothSpec.map g.op)).symm))

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The map from the complex of forms of a smooth algebra `A`
to the de Rham cohomology of `Spec A`, by pullback of forms along the points. It is natural in
`A`. -/
@[expose] def formsToDeRham :
    forms ⋙ DerivedCategory.Q ⋙ lift ⟶ Hab.TaylorNatural.smoothSpec.rightOp ⋙ deRhamCohomology where
  app A := (pointAugmentation formsFamily).app A
  naturality _ _ f := (pointAugmentation formsFamily).naturality f

section Representable

open AlgebraicTopology
open scoped Simplicial

variable {T : Type 1} [Category.{0} T] {h : T ⥤ Type} {A : T}
  {F : T ⥤ ModuleCat.{0} ℤ}

-- The initial point supplies the extra vertex in the bar resolution.
private def prependPoint (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    {n : ℕ} (x : PointCochain h F ⦋n + 1⦌) : PointCochain h F ⦋n⦌ :=
  fun σ y => x (σ.precomp (r _ y)) u

private theorem prependChain_face {n : ℕ} (σ : ComposableArrows T (n + 1)) (g : A ⟶ σ.obj 0)
    (i : Fin (n + 2)) :
    chainMap (SimplexCategory.δ i.succ) (σ.precomp g) =
      (chainMap (SimplexCategory.δ i) σ).precomp (g ≫ chainFirst (SimplexCategory.δ i) σ) := by
  change (SimplexCategory.δ i.succ).toOrderHom.monotone.functor ⋙ σ.precomp g = _
  rw [Masullo.Roos.δ_succ_fin, ← Masullo.Roos.precomp_comp_functor]
  have e : (σ.precomp g).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ i).toOrderHom 0).succ)) =
      (σ.precomp g).map (homOfLE (Fin.zero_le 1)) ≫
        (σ.precomp g).map (homOfLE (Fin.succ_le_succ_iff.mpr
          (Fin.zero_le ((SimplexCategory.δ i).toOrderHom 0)))) := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  exact congrArg (ComposableArrows.precomp (chainMap (SimplexCategory.δ i) σ)) e

private theorem pointValue_congr {n : ℕ} (x : PointCochain h F ⦋n⦌)
    {σ τ : ComposableArrows T n} (e : σ = τ) {B : T}
    (f : σ.obj (Fin.last n) ⟶ B) (g : τ.obj (Fin.last n) ⟶ B) (ef : HEq f g)
    (y : h.obj (σ.obj 0)) (z : h.obj (τ.obj 0)) (ey : HEq y z) :
    F.map f (x σ y) = F.map g (x τ z) := by
  subst τ
  cases ef
  cases ey
  rfl

private theorem pointFace_zero (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hr : ∀ B y, h.map (r B y) u = y) {n : ℕ} (x : PointCochain h F ⦋n⦌)
    (σ : ComposableArrows T n) (y : h.obj (σ.obj 0)) :
    (show PointCochain h F ⦋n + 1⦌ from (pointCochains h F).δ 0 x)
      (σ.precomp (r _ y)) u = x σ y := by
  let P := σ.precomp (r _ y)
  change F.map (P.map (𝟙 (Fin.last (n+1)))) (x σ (h.map (r _ y) u)) = _
  rw [P.map_id, F.map_id, hr]
  rfl

private theorem pointFace_succ (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hn : ∀ {B C} (f : B ⟶ C) y, r C (h.map f y) = r B y ≫ f)
    {n : ℕ} (x : PointCochain h F ⦋n + 1⦌)
    (σ : ComposableArrows T (n + 1)) (y : h.obj (σ.obj 0)) (i : Fin (n + 2)) :
    (show PointCochain h F ⦋n + 2⦌ from (pointCochains h F).δ i.succ x)
      (σ.precomp (r _ y)) u =
    (show PointCochain h F ⦋n + 1⦌ from (pointCochains h F).δ i (prependPoint u r x)) σ y := by
  let P := σ.precomp (r _ y)
  let θ := SimplexCategory.δ i
  let φ := SimplexCategory.δ i.succ
  have e := (prependChain_face σ (r _ y) i).trans
    (congrArg (ComposableArrows.precomp (chainMap θ σ)) (hn (chainFirst θ σ) y).symm)
  refine pointValue_congr x e (chainLast φ P) (chainLast θ σ) ?_
    (h.map (chainFirst φ P) u) u ?_
  · have he {a a' b : Fin (n + 3)} (e : a = a') (l : a ≤ b) (l' : a' ≤ b) :
        HEq (P.map (homOfLE l)) (P.map (homOfLE l')) := by
      subst a'
      rfl
    exact he (Fin.succ_succAbove_succ i (Fin.last n)) (Fin.le_last _)
      (Fin.succ_le_succ_iff.mpr (Fin.le_last _))
  · apply heq_of_eq
    change h.map (𝟙 A) u = u
    rw [h.map_id]
    rfl

private theorem pointFace_one (u : h.obj A) (x : PointCochain h F ⦋0⦌)
    (σ : ComposableArrows T 0) (g : A ⟶ σ.obj 0) :
    (show PointCochain h F ⦋1⦌ from (pointCochains h F).δ 1 x) (σ.precomp g) u =
      F.map g (x (ComposableArrows.mk₀ A) u) := by
  have e : chainMap (SimplexCategory.δ 1) (σ.precomp g) = ComposableArrows.mk₀ A :=
    ComposableArrows.ext₀ rfl
  refine pointValue_congr x e (chainLast (SimplexCategory.δ 1) (σ.precomp g)) g
    (heq_of_eq rfl) (h.map (𝟙 A) u) u (heq_of_eq ?_)
  rw [h.map_id]
  rfl

private theorem pointDifferential {n : ℕ} (x : PointCochain h F ⦋n⦌)
    (σ : ComposableArrows T (n + 1)) (y : h.obj (σ.obj 0)) :
    (show PointCochain h F ⦋n + 1⦌ from ((pointComplex h).obj F).d n (n+1) x) σ y =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (show PointCochain h F ⦋n + 1⦌ from (pointCochains h F).δ i x) σ y := by
  let E := pointCochains h F
  let ev : (E.obj ⦋n⦌ ⟶ E.obj ⦋n+1⦌) →+ F.obj (σ.obj (Fin.last (n+1))) :=
    { toFun := fun f => (show PointCochain h F ⦋n+1⦌ from f x) σ y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have e : ((pointComplex h).obj F).d n (n+1) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • E.δ i :=
    CochainComplex.of_d (fun k => E.obj ⦋k⦌) (AlternatingCofaceMapComplex.objD E) n
  refine (congrArg ev e).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul ev _ _

private theorem pointExact_succ (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hr : ∀ B y, h.map (r B y) u = y)
    (hn : ∀ {B C} (f : B ⟶ C) y, r C (h.map f y) = r B y ≫ f)
    {n : ℕ} (x : PointCochain h F ⦋n + 1⦌)
    (hx : ((pointComplex h).obj F).d (n+1) (n+2) x = 0) :
    ((pointComplex h).obj F).d n (n+1) (prependPoint u r x) = x := by
  refine funext fun σ => funext fun y => ?_
  let P := σ.precomp (r _ y)
  have hv := (pointDifferential x P u).symm.trans (congrFun (congrFun hx P) u)
  rw [Fin.sum_univ_succ] at hv
  have h₀ := pointFace_zero u r hr x σ y
  have hs := pointFace_succ u r hn x σ y
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_zsmul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hv
  refine (pointDifferential (prependPoint u r x) σ y).trans ?_
  refine Eq.trans ?_ ((sub_eq_zero.mp hv).symm.trans h₀)
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t => (-1 : ℤ) ^ i.val • t) (hs i).symm

private theorem pointExact_zero (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hr : ∀ B y, h.map (r B y) u = y) (x : PointCochain h F ⦋0⦌)
    (hx : ((pointComplex h).obj F).d 0 1 x = 0)
    (σ : ComposableArrows T 0) (y : h.obj (σ.obj 0)) :
    F.map (r _ y) (x (ComposableArrows.mk₀ A) u) = x σ y := by
  let P := σ.precomp (r _ y)
  have hv := (pointDifferential x P u).symm.trans (congrFun (congrFun hx P) u)
  rw [Fin.sum_univ_two] at hv
  have h₀ := pointFace_zero u r hr x σ y
  have h₁ := pointFace_one u x σ (r _ y)
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg] at hv
  exact h₁.symm.trans ((sub_eq_zero.mp hv).symm.trans h₀)

private theorem pointEdge_quasiIso (u : h.obj A) (r : ∀ B, h.obj B → (A ⟶ B))
    (hr : ∀ B y, h.map (r B y) u = y) (hi : r A u = 𝟙 A)
    (hn : ∀ {B C} (f : B ⟶ C) y, r C (h.map f y) = r B y ≫ f)
    (a : (CochainComplex.single₀ _).obj (liftModules.obj (F.obj A)) ⟶ (pointComplex h).obj F)
    (ha : ∀ (x : ULift.{1} (F.obj A)) (σ : ComposableArrows T 0) (y : h.obj (σ.obj 0)),
      (show PointCochain h F ⦋0⦌ from a.f 0 x) σ y = F.map (r _ y) x.down) : QuasiIso a := by
  let E := (pointComplex h).obj F
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 0)
      (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 1) (E.shape _ _ (by decide))]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      refine ⟨ULift.up ((show PointCochain h F ⦋0⦌ from x) (ComposableArrows.mk₀ A) u),
        funext fun σ => funext fun y => ?_⟩
      exact (ha _ σ y).trans (pointExact_zero (F := F) u r hr x hx σ y)
    · apply (ModuleCat.mono_iff_injective (a.f 0)).mpr
      intro x y e
      have ev (z : ULift.{1} (F.obj A)) :
          (show PointCochain h F ⦋0⦌ from a.f 0 z) (ComposableArrows.mk₀ A) u = z.down :=
        (ha z (ComposableArrows.mk₀ A) u).trans (ConcreteCategory.congr_hom
          ((congrArg F.map hi).trans (F.map_id A)) z.down)
      exact ULift.ext ((ev x).symm.trans ((congrFun (congrFun e (ComposableArrows.mk₀ A)) u).trans (ev y)))
  | succ n =>
    apply (quasiIsoAt_iff_exactAt a (n+1) (CochainComplex.exactAt_succ_single_obj _ _)).mpr
    apply (HomologicalComplex.exactAt_iff' E n (n+1) (n+2) (by simp) (by simp)).mpr
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => ⟨_, pointExact_succ u r hr hn (n := n) (F := F) x hx⟩

end Representable

section AffineAugmentation

open Hab.TaylorNatural (smoothSpec)

private theorem formsFamily_edge_quasiIso (A : SmoothZ) (q : ℕ) :
    QuasiIso (formsFamily.edge A q) := by
  refine pointEdge_quasiIso (h := smoothPoints.obj (smoothSpec.obj (op A)))
    (F := (termDiagrams deRham).X q) (A := A) (smoothSpec.map (𝟙 A).op)
    (fun B x => pointRing (A := A) (B := B) x) ?_ (pointRing_map (𝟙 A)) ?_ _ ?_
  · intro B x
    have e : smoothSpec.map (pointRing (A := A) (B := B) x).op = x :=
      ObjectProperty.hom_ext _ (Spec.map_preimage (R := A.obj) (S := B.obj) x.hom)
    exact (congrArg (smoothSpec.map (pointRing (A := A) (B := B) x).op ≫ ·)
      (smoothSpec.map_id (op A))).trans ((Category.comp_id _).trans e)
  · intro B C f y
    exact (pointRing_comp (A := A) (B := B) (C := C) (smoothSpec.map f.op) y).trans
      (congrArg (pointRing (A := A) (B := B) y ≫ ·) (pointRing_map f))
  · intro x σ y
    rw [PointFamily.edge_f]
    rfl

private theorem formsToDeRham_app_isIso (A : SmoothZ) : IsIso (formsToDeRham.app A) := by
  let f := (ClassicalCech.fromRow formsFamily.rows).app A
  have hf : QuasiIso f :=
    ClassicalCech.fromRow_quasiIso formsFamily.rows formsFamily_edge_quasiIso A
  have he := (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr hf
  exact IsIso.comp_isIso' (inferInstance : IsIso (liftIso.hom.app (deRham.obj A)))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr he)

end AffineAugmentation

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. On affine schemes de Rham cohomology is the complex of
forms. The category of points of `Spec A` with values in smooth algebras has the initial object
`A`, so its bar resolution is contractible. -/
theorem isIso_formsToDeRham : IsIso formsToDeRham := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  exact formsToDeRham_app_isIso

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. The natural isomorphism `Ω^•_{A/ℤ} ≃ RΓ_dR(Spec A/ℤ)`. -/
@[expose] def affineDeRham :
    forms ⋙ DerivedCategory.Q ⋙ lift ≅ Hab.TaylorNatural.smoothSpec.rightOp ⋙ deRhamCohomology :=
  @asIso _ _ _ _ formsToDeRham isIso_formsToDeRham

/-! ### Comparison with hypercohomology -/

variable (Y) in
/-- An affine étale chart `U → X`, as a map of smooth schemes from the spectrum of its ring. -/
@[expose] def chartMap (U : Y.obj.AffineEtale) :
    Hab.TaylorNatural.smoothSpec.obj (op ((Descent.chartRings Y).obj (op U))) ⟶ Y :=
  ObjectProperty.homMk U.hom

section ChartBarComparison

open AlgebraicTopology HomologicalComplex HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns affineEtaleModuleLimits

local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "ModOne" => (ModuleCat ℤ : Type 2)
local notation "CxN" => CochainComplex ModZ ℕ
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat.extendFunctor ModZ
local notation "resN" => ComplexShape.embeddingUpNat.restrictionFunctor ModZ
local notation "QL" => (ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙ DerivedCategory.Q ⋙ lift)

private theorem chartNatLimits (Y : SmSch) : HasLimitsOfShape Y.obj.AffineEtaleᵒᵖ CxN :=
  haveI : HasLimitsOfSize.{0, 0} CxN := ⟨fun _ _ => inferInstance⟩
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

attribute [local instance] chartNatLimits

private theorem extendPreservesLimits {C : Type*} [Category* C] [HasLimitsOfShape C ModZ] :
    PreservesLimitsOfShape C extN := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro n
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso ModZ hi).symm
  · refine Functor.preservesLimitsOfShape_of_isZero _ ?_ _
    rw [Functor.isZero_iff]
    exact fun K => K.isZero_extend_X e n (fun i hi => hn ⟨i, hi⟩)

section
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

private theorem natModel (F : Cᵒᵖ ⥤ CxN) (N : IntegralModel J (F ⋙ extN))
    (hb : ∀ U, (N.val.obj U).IsStrictlyGE 0)
    (hu : ∀ U, QuasiIso (N.unit.app U)) :
    ∃ (t : F ⟶ N.val ⋙ resN)
      (e : (N.val ⋙ resN) ⋙ extN ≅ N.val),
      (Functor.whiskerRight t extN) ≫ e.hom = N.unit ∧ ∀ U, QuasiIso (t.app U) := by
  let E := extN
  let W := (Functor.whiskeringRight Cᵒᵖ CxN Cxℤ).obj E
  let G := N.val ⋙ resN
  let e : G ⋙ E ≅ N.val := NatIso.ofComponents
    (fun U => @asIso _ _ _ _ ((N.val.obj U).ιStupidTrunc ComplexShape.embeddingUpNat)
      (by have := hb U; infer_instance))
    (fun f => HomologicalComplex.ιStupidTrunc_naturality (N.val.map f) ComplexShape.embeddingUpNat)
  let t : F ⟶ G := W.preimage (N.unit ≫ e.inv)
  have ht : Functor.whiskerRight t E = N.unit ≫ e.inv := W.map_preimage _
  refine ⟨t, e, ?_, fun U => ?_⟩
  · rw [ht, Category.assoc, e.inv_hom_id, Category.comp_id]
  · apply (HomologicalComplex.quasiIso_extendMap_iff _ _).mp
    have he : E.map (t.app U) = N.unit.app U ≫ e.inv.app U := NatTrans.congr_app ht U
    rw [show HomologicalComplex.extendMap (t.app U) ComplexShape.embeddingUpNat =
      E.map (t.app U) from rfl, he, quasiIso_iff_comp_right]
    exact hu U

end

private theorem natModelInjective (N : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y)) (q : ℕ) :
    Injective ((N.val ⋙ resN) ⋙ HomologicalComplex.eval ModZ upN q) := by
  let R := sheafToPresheaf (Scheme.AffineEtale.topology Y.obj) ModZ
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction (Scheme.AffineEtale.topology Y.obj) ModZ)
  exact R.injective_obj_of_injective (N.injective (q : ℤ))

private abbrev unitPoints (C : Type 1) [Category.{0} C] : C ⥤ Type :=
  (Functor.const C).obj PUnit

-- The distinguished point on a chart is its structure map to the base scheme.
private abbrev chartPoints (Y : SmSch) : Y.obj.AffineEtaleᵒᵖ ⥤ Type :=
  unitPoints Y.obj.AffineEtaleᵒᵖ

private def chartPointUnit (Y : SmSch) :
    chartPoints Y ⟶ Descent.chartRings Y ⋙ smoothPoints.obj Y where
  app U := ↾fun _ => chartMap Y U.unop
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ObjectProperty.hom_ext
    exact f.unop.w.symm

private def chartBarRestriction (Y : SmSch) :
    (pointBicomplex deRham).obj (op (smoothPoints.obj Y)) ⟶
      (pointBicomplex (Descent.chartRings Y ⋙ deRham)).obj (op (chartPoints Y)) :=
  (pointBicomplexRestrict (Descent.chartRings Y) deRham).app (op (smoothPoints.obj Y)) ≫
    (pointBicomplex (Descent.chartRings Y ⋙ deRham)).map (chartPointUnit Y).op

/-- Paper: Complete Theorem I.3.1.1.1 (proof), p. 74, and Theorem I.3.2.1.4,
pp. 84–85. For each sheaf of forms, the bar complex of cochains on all smooth affine
points of a smooth scheme compares by restriction to the bar complex of
cochains on its affine étale charts. The coefficients have no higher étale
cohomology on either kind of affine object. -/
private theorem chartBarRestriction_quasiIso_at (Y : SmSch) (q : ℕ) :
    QuasiIso ((chartBarRestriction Y).f q) := by
  refine SmoothForms.compare Y q (chartPointUnit Y) (fun _ => rfl)
    (fun _ U => etaleForms_acyclic U q) ?_
  -- The affine point contraction applies in every degree of the resolution.
  intro I A n
  let i := Hab.TaylorNatural.smoothSpec
  have h (B : SmoothZ) (x : i.obj (op B) ⟶ i.obj (op A)) :
      i.map (pointRing (A := A) (B := B) x).op = x :=
    ObjectProperty.hom_ext _ (Spec.map_preimage (R := A.obj) (S := B.obj) x.hom)
  refine pointEdge_quasiIso (h := smoothPoints.obj (i.obj (op A)))
    (F := (termDiagrams (i.rightOp ⋙ I)).X n) (A := A) (i.map (𝟙 A).op)
    (fun B x => pointRing (A := A) (B := B) x) ?_ (pointRing_map (𝟙 A)) ?_ _ ?_
  · intro B x
    exact (congrArg (i.map (pointRing (A := A) (B := B) x).op ≫ ·)
      (i.map_id (op A))).trans ((Category.comp_id _).trans (h B x))
  · intro B C f y
    exact (pointRing_comp (A := A) (B := B) (C := C) (i.map f.op) y).trans
      (congrArg (pointRing (A := A) (B := B) y ≫ ·) (pointRing_map f))
  · intro x σ y
    rw [PointFamily.edge_f]
    exact congrArg (fun g => (I.map (Quiver.Hom.op g)).f n x.down) (h (σ.obj 0) y).symm

private theorem chartBarRestriction_eval (Y : SmSch) (U : Y.obj.AffineEtale) :
    totalize.map (chartBarRestriction Y) ≫
      pointEvaluation (chartPoints Y) (Descent.chartRings Y ⋙ deRham) (op U) PUnit.unit =
    pointEvaluation (smoothPoints.obj Y) deRham ((Descent.chartRings Y).obj (op U))
      (chartMap Y U) := by
  let b := (pointBicomplexRestrict (Descent.chartRings Y) deRham).app (op (smoothPoints.obj Y))
  let c := (pointBicomplex (Descent.chartRings Y ⋙ deRham)).map (chartPointUnit Y).op
  let v := pointEvaluation (chartPoints Y) (Descent.chartRings Y ⋙ deRham) (op U) PUnit.unit
  have h : totalize.map (chartBarRestriction Y) ≫ v = totalize.map b ≫ totalize.map c ≫ v :=
    (congrArg (· ≫ v) (totalize.map_comp b c)).trans (Category.assoc _ _ _)
  have e := pointEvaluation_pullback (Descent.chartRings Y ⋙ smoothPoints.obj Y)
    (Descent.chartRings Y ⋙ deRham) (chartPointUnit Y) (op U) PUnit.unit
  have e' := pointEvaluation_restrict (smoothPoints.obj Y) deRham
    (Descent.chartRings Y) (op U) (chartMap Y U)
  exact h.trans ((congrArg (totalize.map b ≫ ·) e).trans e')

private theorem affineEvaluation (A : SmoothZ) :
    pointEvaluation (smoothPoints.obj (Hab.TaylorNatural.smoothSpec.obj (op A))) deRham A
      (Hab.TaylorNatural.smoothSpec.map (𝟙 A).op) = affineDeRham.inv.app A := by
  have e := pointAugmentation_eval formsFamily A A (Hab.TaylorNatural.smoothSpec.map (𝟙 A).op)
  have he : affineDeRham.hom.app A ≫
      pointEvaluation (smoothPoints.obj (Hab.TaylorNatural.smoothSpec.obj (op A))) deRham A
        (Hab.TaylorNatural.smoothSpec.map (𝟙 A).op) = 𝟙 _ := by
    change (pointAugmentation formsFamily).app A ≫ _ = _
    change _ = (QL).map (deRham.map (pointRing (Hab.TaylorNatural.smoothSpec.map (𝟙 A).op))) at e
    rw [pointRing_map, deRham.map_id, CategoryTheory.Functor.map_id] at e
    exact e
  apply (cancel_epi (affineDeRham.hom.app A)).mp
  exact he.trans (affineDeRham.hom_inv_id_app A).symm

private theorem evalChart (Y : SmSch) (U : Y.obj.AffineEtale) :
    pointEvaluation (smoothPoints.obj Y) deRham ((Descent.chartRings Y).obj (op U)) (chartMap Y U) =
      deRhamCohomology.map (chartMap Y U).op ≫ affineDeRham.inv.app ((Descent.chartRings Y).obj (op U)) := by
  let A := (Descent.chartRings Y).obj (op U)
  let x := Hab.TaylorNatural.smoothSpec.map (𝟙 A).op
  let t := smoothPoints.map (chartMap Y U)
  have e : t.app A x = chartMap Y U := by
    change x ≫ chartMap Y U = chartMap Y U
    rw [show x = 𝟙 _ from Hab.TaylorNatural.smoothSpec.map_id (op A), Category.id_comp]
  have h := pointEvaluation_pullback (smoothPoints.obj Y) deRham t A x
  exact (congrArg (pointEvaluation (smoothPoints.obj Y) deRham A) e).symm.trans
    (h.symm.trans (congrArg (deRhamCohomology.map (chartMap Y U).op ≫ ·) (affineEvaluation A)))

section LimitFamily

variable {C : Type 1} [Category.{0} C] (G : C ⥤ CxN) [HasLimit G]

private def limitPointFamily :
    PointFamily (Functor.fromPUnit.{0} (limit G)) (Functor.fromPUnit.{0} (op (unitPoints C))) G where
  map _ U _ := limit.π G U
  map_arrow _ {_ _} f _ := limit.w G f
  map_index := by
    intro j j' f U x
    exact Category.id_comp _

/-- The bar augmentation of the limit of a complex of diagrams, in one coefficient
degree, is a quasi-isomorphism when that coefficient diagram is injective. The
augmentation sends a section to its compatible family of values at the vertices. -/
private theorem limitPointFamily_edge_quasiIso [EssentiallySmall.{0} C]
    (q : ℕ) (hi : Injective ((termDiagrams G).X q)) :
    QuasiIso ((limitPointFamily G).edge (Discrete.mk PUnit.unit) q) := by
  let F := (termDiagrams G).X q
  let v := HomologicalComplex.eval ModZ upN q
  let c : Cone F := v.mapCone (limit.cone G)
  have : HasLimitsOfShape C ModZ := hasLimitsOfShape_of_essentiallySmall.{0} _ _
  have hc : IsLimit c := isLimitOfPreserves v (limit.isLimit G)
  refine pointLimitEdge_quasiIso F c hc hi ((limitPointFamily G).edge (Discrete.mk PUnit.unit) q) ?_
  intro x σ y
  rw [PointFamily.edge_f]
  rfl

private theorem limitPointFamily_isIso [EssentiallySmall.{0} C]
    (hi : ∀ q, Injective ((termDiagrams G).X q)) :
    IsIso ((pointAugmentation (limitPointFamily G)).app (Discrete.mk PUnit.unit)) := by
  apply pointAugmentation_isIso
  exact fun q => limitPointFamily_edge_quasiIso G q (hi q)

end LimitFamily


section ComparisonSquares

private theorem chartComparisonSquare {D : Type*} [Category* D]
    {X B B' K L V W : D}
    (r : X ≅ B) (s : B ≅ B') (a : K ≅ B') (c : K ≅ L)
    (v : B ⟶ V) (w : B' ⟶ W) (i : V ⟶ W)
    {Z : D} (p : L ⟶ Z) (j : W ⟶ Z) (t : X ⟶ V) (u : V ⟶ Z)
    (hr : r.hom ≫ v = t) (hs : s.hom ≫ w = v ≫ i)
    (hc : c.hom ≫ p = a.hom ≫ w ≫ j) (hi : i ≫ j = u) :
    (r ≪≫ s ≪≫ a.symm ≪≫ c).hom ≫ p = t ≫ u := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hc, Iso.inv_hom_id_assoc, ← Category.assoc s.hom w, hs,
    Category.assoc, hi, ← Category.assoc r.hom v, hr]

private theorem compareChartModels {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) {K L V W P : D} {X : E}
    (s : X ≅ F.obj K) (e : K ≅ L)
    (r : K ⟶ V) (r' : L ⟶ W) (g : V ⟶ W) (i : P ⟶ V) (i' : P ⟶ W)
    (a : X ⟶ F.obj P)
    (hs : s.hom ≫ F.map r = a ≫ F.map i)
    (he : e.hom ≫ r' = r ≫ g) (hi : i ≫ g = i') :
    (s ≪≫ F.mapIso e).hom ≫ F.map r' = a ≫ F.map i' := by
  rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← F.map_comp, he,
    F.map_comp, ← Category.assoc, hs, Category.assoc, ← F.map_comp, hi]

end ComparisonSquares

-- Extend a nonnegative model, keeping the projection from its limit on every chart.
private theorem compareNonnegativeModel
    (N : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y))
    (hb : ∀ U, (N.val.obj U).IsStrictlyGE 0)
    (hrow : ∀ q, QuasiIso ((chartBarRestriction Y).f q)) :
    ∃ e : deRhamCohomology.obj (op Y) ≅ lift.obj N.sections, ∀ U : Y.obj.AffineEtale,
      e.hom ≫ lift.map (N.restrict U) =
        deRhamCohomology.map (chartMap Y U).op ≫
          affineDeRham.inv.app ((Descent.chartRings Y).obj (op U)) ≫
            lift.map (DerivedCategory.Q.map (N.unit.app (op U))) := by
  let F := Descent.chartRings Y ⋙ deRham
  let G := N.val ⋙ resN
  obtain ⟨t, e, ht, hqt⟩ := natModel F N hb (fun U =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (isIso_etaleForms_unit N U))
  let r := totalize.map (chartBarRestriction Y)
  have hr : IsIso r := totalize_isIso_of_columns _ hrow
  let s := (pointSectionsMap t).app (op (chartPoints Y))
  have hs : IsIso s := pointSectionsMap_isIso (chartPoints Y) F t hqt
  let a := (pointAugmentation (limitPointFamily G)).app (Discrete.mk PUnit.unit)
  have ha : IsIso a := limitPointFamily_isIso G (natModelInjective N)
  have : PreservesLimitsOfShape Y.obj.AffineEtaleᵒᵖ extN := extendPreservesLimits
  let c := preservesLimitIso extN G ≪≫ lim.mapIso e
  let QLZ := (DerivedCategory.Q : Cxℤ ⥤ Dℤ) ⋙ lift
  let d := QLZ.mapIso c
  let rIso := @asIso _ _ _ _ r hr
  let sIso := @asIso _ _ _ _ s hs
  let aIso := @asIso _ _ _ _ a ha
  refine ⟨rIso ≪≫ sIso ≪≫ aIso.symm ≪≫ d, fun U => ?_⟩
  let A := (Descent.chartRings Y).obj (op U)
  let v := pointEvaluation (chartPoints Y) F (op U) PUnit.unit
  let w := pointEvaluation (chartPoints Y) G (op U) PUnit.unit
  let i := (QL).map (t.app (op U))
  let j := QLZ.map (e.hom.app (op U))
  let p := lift.map (N.restrict U)
  let z := deRhamCohomology.map (chartMap Y U).op ≫ affineDeRham.inv.app A
  have hr' : r ≫ v = z :=
    (chartBarRestriction_eval Y U).trans (evalChart Y U)
  have hs' : s ≫ w = v ≫ i := pointEvaluation_coefficients (chartPoints Y) F t (op U) PUnit.unit
  have ha' : a ≫ w = (QL).map (limit.π G (op U)) :=
    pointAugmentation_eval (limitPointFamily G) (Discrete.mk PUnit.unit) (op U) PUnit.unit
  have hπ : c.hom ≫ limit.π N.val (op U) =
      (extN).map (limit.π G (op U)) ≫ e.hom.app (op U) := by
    let k := preservesLimitIso extN G
    exact (Category.assoc k.hom (limMap e.hom) _).trans
      ((congrArg (k.hom ≫ ·) (limMap_π e.hom (op U))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ e.hom.app (op U)) (preservesLimitIso_hom_π extN G (op U)))))
  have hc : d.hom ≫ p = a ≫ w ≫ j := by
    change QLZ.map c.hom ≫ QLZ.map (limit.π N.val (op U)) = _
    rw [← QLZ.map_comp, hπ, QLZ.map_comp, ← Category.assoc, ha']
    rfl
  have hi : i ≫ j = lift.map (DerivedCategory.Q.map (N.unit.app (op U))) := by
    change QLZ.map ((extN).map (t.app (op U))) ≫ QLZ.map (e.hom.app (op U)) = QLZ.map _
    rw [← QLZ.map_comp]
    exact congrArg QLZ.map (NatTrans.congr_app ht (op U))
  exact (chartComparisonSquare rIso sIso aIso d v w i p j z _
    hr' hs' hc hi).trans (Category.assoc _ _ _)

end ChartBarComparison

/-- Paper: Complete Theorem I.3.1.1.1 (proof), pp. 73–74. The same identification with the étale
hypercohomology `RΓ(X_ét, Ω^•_{X/ℤ})`, compatibly with restriction to every affine étale chart. In
particular Zariski and étale hypercohomology of the de Rham complex agree. -/
theorem deRhamCohomology_etale
    (M : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y)) :
    ∃ e : deRhamCohomology.obj (op Y) ≅ lift.obj M.sections, ∀ U : Y.obj.AffineEtale,
      e.hom ≫ lift.map (M.restrict U) =
        deRhamCohomology.map (chartMap Y U).op ≫
          affineDeRham.inv.app ((Descent.chartRings Y).obj (op U)) ≫
            lift.map (DerivedCategory.Q.map (M.unit.app (op U))) := by
  obtain ⟨I, f, hi, hf, _⟩ := Descent.exists_chart_resolution Y deRham
  obtain ⟨N, hN⟩ := modelOfChartResolution I f hi hf
  have hb (U : Y.obj.AffineEtaleᵒᵖ) : CochainComplex.IsStrictlyGE (N.val.obj U) 0 := by
    apply (CochainComplex.isStrictlyGE_iff _ _).mpr
    intro n hn
    rw [hN]
    exact ((evaluation _ (ModuleCat.{0} ℤ)).obj U).map_isZero
      ((Descent.restrictCharts Y ℤ).map_isZero
        (CochainComplex.isZero_of_isStrictlyGE (I.extend ComplexShape.embeddingUpNat) 0 n hn))
  obtain ⟨e, he⟩ := compareNonnegativeModel N hb (chartBarRestriction_quasiIso_at Y)
  let := affineEtaleModuleLimits Y
  obtain ⟨g, hg, hu⟩ := compareModelMaps N M
  let k : N.sections ≅ M.sections := @asIso _ _ _ _ (DerivedCategory.Q.map (limMap g)) hg
  refine ⟨e ≪≫ lift.mapIso k, fun U => ?_⟩
  have hk : k.hom ≫ M.restrict U =
      N.restrict U ≫ DerivedCategory.Q.map (g.app (op U)) := by
    change DerivedCategory.Q.map (limMap g) ≫ DerivedCategory.Q.map (limit.π M.val (op U)) =
      DerivedCategory.Q.map (limit.π N.val (op U)) ≫ DerivedCategory.Q.map (g.app (op U))
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, limMap_π]
  exact (compareChartModels lift e k (N.restrict U) (M.restrict U)
    (DerivedCategory.Q.map (g.app (op U))) (DerivedCategory.Q.map (N.unit.app (op U)))
    (DerivedCategory.Q.map (M.unit.app (op U)))
    (deRhamCohomology.map (chartMap Y U).op ≫
      affineDeRham.inv.app ((Descent.chartRings Y).obj (op U)))
    ((he U).trans (Category.assoc _ _ _).symm) hk (hu (op U))).trans (Category.assoc _ _ _)

section RestrictModels

local notation "ModZ" => (ModuleCat ℤ : Type 1)
attribute [local instance] affineEtaleModuleLimits

-- Global sections of an étale sheaf can be taken over affine opens.
-- As in Globalisation.ThreeValues, first compare both limits with the full site.
private theorem isIso_limitPre_opens (Y : SmSch) (F : Y.obj.Etaleᵒᵖ ⥤ ModZ)
    (hF : Presheaf.IsSheaf Y.obj.smallEtaleTopology F) :
    IsIso (limit.pre F ((affineOpens Y).op ⋙ (opensToEtale Y.obj).op)) := by
  let := (affineOpensFullyFaithful Y).full
  let := affineOpensCoverDense Y
  let G := (opensToEtale Y.obj).op ⋙ F
  have hG : Presheaf.IsSheaf (Opens.grothendieckTopology Y.obj) G :=
    (opensToEtale Y.obj).op_comp_isSheaf _ _ ⟨F, hF⟩
  have h₁ : IsIso (limit.pre F (opensToEtale Y.obj).op) := by
    let topOpen := op (⊤ : Y.obj.Opens)
    let P := Functor.fromPUnit.{0} topOpen
    let : P.Initial := Functor.initial_fromPUnit_of_isInitial
      (isTerminalTop (α := Y.obj.Opens)).op
    let : (Functor.fromPUnit.{0} ((opensToEtale Y.obj).op.obj topOpen)).Initial :=
      Functor.initial_fromPUnit_of_isInitial (isTerminal_opensToEtale_top Y.obj).op
    let : (P ⋙ (opensToEtale Y.obj).op).Initial :=
      Functor.initial_of_natIso
        (F := Functor.fromPUnit.{0} ((opensToEtale Y.obj).op.obj topOpen))
        (Discrete.natIso (fun _ => Iso.refl _))
    let : (opensToEtale Y.obj).op.Initial := Functor.initial_of_initial_comp P _
    infer_instance
  have h₂ := isIso_limitPre_dense _ (affineOpens Y) G hG
  rw [← limit.pre_pre]
  infer_instance

private theorem isIso_limitPre_chart (Y : SmSch) (F : Y.obj.AffineEtaleᵒᵖ ⥤ ModZ)
    (hF : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y.obj) F) :
    IsIso (limit.pre F (openChart Y).op) := by
  let e := Scheme.AffineEtale.sheafEquiv Y.obj ModZ
  let E := e.functor.obj ⟨F, hF⟩
  let spec := (Scheme.AffineEtale.Spec Y.obj).op
  let c := (openChart Y).op
  let b := (affineOpens Y).op ⋙ (opensToEtale Y.obj).op
  let comparison : spec ⋙ E.obj ≅ F :=
    (sheafToPresheaf _ _).mapIso (e.unitIso.app ⟨F, hF⟩).symm
  let chartIso : c ⋙ (spec ⋙ E.obj) ≅ b ⋙ E.obj :=
    Functor.isoWhiskerRight (NatIso.op (openChartComparison Y)).symm E.obj
  have h₁ := isIso_limitPre_dense Y.obj.smallEtaleTopology
    (Scheme.AffineEtale.Spec Y.obj) E.obj E.property
  have h₂ := isIso_limitPre_opens Y E.obj E.property
  have h : limit.pre E.obj spec ≫ limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso chartIso).hom =
      limit.pre E.obj b := by
    apply limit.hom_ext
    intro U
    rw [Category.assoc, Category.assoc, Functor.mapIso_hom, limit.map_π,
      limit.pre_π_assoc, limit.pre_π_assoc, limit.pre_π]
    exact limit.w E.obj ((openChartComparison Y).app (unop U)).inv.op
  have : IsIso (limit.pre (spec ⋙ E.obj) c) := by
    have hcomp : IsIso (limit.pre E.obj spec ≫
        (limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso chartIso).hom)) := h ▸ h₂
    have := IsIso.of_isIso_comp_left (limit.pre E.obj spec)
      (limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso chartIso).hom)
    exact IsIso.of_isIso_comp_right _ (lim.mapIso chartIso).hom
  have he : (lim.mapIso comparison).hom ≫ limit.pre F c =
      limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso (Functor.isoWhiskerLeft c comparison)).hom := by
    apply limit.hom_ext
    intro U
    change ((lim.mapIso comparison).hom ≫ limit.pre F c) ≫ limit.π (c ⋙ F) U =
      (limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso (Functor.isoWhiskerLeft c comparison)).hom) ≫
        limit.π (c ⋙ F) U
    simp only [Category.assoc, limit.pre_π, Functor.mapIso_hom, limit.map_π,
      limit.pre_π_assoc]
    rfl
  have : IsIso ((lim.mapIso comparison).hom ≫ limit.pre F c) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left (lim.mapIso comparison).hom _

private theorem isIso_sectionsPre (Y : SmSch)
    (H : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y)) :
    IsIso (limit.pre H.val (openChart Y).op) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  let ev := HomologicalComplex.eval ModZ (ComplexShape.up ℤ) n
  let u := (openChart Y).op
  let F := H.val ⋙ ev
  let a := preservesLimitIso ev H.val
  let b := preservesLimitIso ev (u ⋙ H.val)
  have he : ev.map (limit.pre H.val u) ≫ b.hom = a.hom ≫ limit.pre F u := by
    apply limit.hom_ext
    intro U
    change (ev.map (limit.pre H.val u) ≫ b.hom) ≫ limit.π ((u ⋙ H.val) ⋙ ev) U =
      (a.hom ≫ limit.pre F u) ≫ limit.π (u ⋙ F) U
    rw [Category.assoc, preservesLimitIso_hom_π, ← ev.map_comp, limit.pre_π,
      Category.assoc, limit.pre_π, preservesLimitIso_hom_π]
  have := isIso_limitPre_chart Y F (H.isSheaf n)
  have : IsIso (ev.map (limit.pre H.val u) ≫ b.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right (ev.map (limit.pre H.val u)) b.hom

private theorem restrictBasisInjective (Y : SmSch)
    (E : Sheaf (Scheme.AffineEtale.topology Y.obj) ModZ) (hE : Injective E) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((openChart Y).op ⋙ E.obj),
      Injective (⟨_, h⟩ : Sheaf (zariski Y) ModZ) := by
  let s := Scheme.AffineEtale.sheafEquiv Y.obj ModZ
  let F := s.functor.obj E
  obtain ⟨h, hi⟩ := restrictToOpens Y F
  let e := Functor.isoWhiskerLeft (openChart Y).op
    ((sheafToPresheaf _ _).mapIso (s.unitIso.app E).symm)
  let h' := (Presheaf.isSheaf_of_iso_iff (J := zariski Y) e).mp h
  refine ⟨h', ?_⟩
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf (zariski Y) ModZ).preimageIso
    (X := (⟨_, h⟩ : Sheaf (zariski Y) ModZ)) (Y := (⟨_, h'⟩ : Sheaf (zariski Y) ModZ)) e)
    (hi (s.functor.injective_obj_of_injective hE))

-- The affine unit comparison makes the restricted diagram a Zariski model.
private def restrictModel (N : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y))
    (hu : ∀ U, IsIso (DerivedCategory.Q.map (N.unit.app U))) :
    IntegralModel (zariski Y) (zariskiForms Y) where
  val := (openChart Y).op ⋙ N.val
  isSheaf n := (restrictBasisInjective Y ((modelComplex N).X n) (N.injective n)).choose
  injective n := (restrictBasisInjective Y ((modelComplex N).X n) (N.injective n)).choose_spec
  bounded := by
    obtain ⟨m, hm⟩ := N.bounded
    exact ⟨m, fun n hn U => hm n hn ((openChart Y).op.obj U)⟩
  unit := Functor.whiskerLeft (openChart Y).op N.unit
  isLocal := by
    apply (localQuasiIso_iff (zariski Y) _).mpr
    have h : QuasiIso (diagramComplexMap (Functor.whiskerLeft (openChart Y).op N.unit)) :=
      (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun U =>
        (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hu ((openChart Y).op.obj U))
    exact HomologicalComplex.quasiIso_map_of_preservesHomology
      (diagramComplexMap (Functor.whiskerLeft (openChart Y).op N.unit))
      (presheafToSheaf (zariski Y) ModZ)

private theorem transferRestriction {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {X Z A B T : C} {W V : D}
    (s : W ≅ G.obj X) (e : X ≅ Z) (a : X ⟶ A) (b : Z ⟶ B) (p : W ⟶ V)
    (c : V ⟶ G.obj T) (i : T ⟶ A) (j : T ⟶ B) (f : A ⟶ B)
    (hs : s.hom ≫ G.map a = p ≫ c ≫ G.map i)
    (he : e.hom ≫ b = a ≫ f) (hf : i ≫ f = j) :
    (s ≪≫ G.mapIso e).hom ≫ G.map b = p ≫ c ≫ G.map j := by
  rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← G.map_comp, he,
    G.map_comp, ← Category.assoc, hs, Category.assoc, Category.assoc, ← G.map_comp, hf]

private theorem mapRestrictionSquare {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {A B P X Z : C} (p : A ⟶ B) (f : B ⟶ P) (b : B ⟶ X) (a : A ⟶ X)
    (c : P ⟶ Z) (g : X ⟶ Z) (hp : p ≫ b = a) (hf : f ≫ c = b ≫ g) :
    (G.map p ≫ G.map f) ≫ G.map c = G.map a ≫ G.map g := by
  rw [Category.assoc, ← G.map_comp, hf, G.map_comp, ← Category.assoc, ← G.map_comp, hp]

private theorem restrictModelSections
    (N : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y))
    (hu : ∀ U, IsIso (DerivedCategory.Q.map (N.unit.app U)))
    (M : IntegralModel (zariski Y) (zariskiForms Y)) :
    ∃ e : N.sections ≅ M.sections, ∀ U : AffOpens Y,
      ∃ f : DerivedCategory.Q.obj (N.val.obj (op ((openChart Y).obj U))) ⟶
          DerivedCategory.Q.obj (M.val.obj (op U)),
        e.hom ≫ M.restrict U = N.restrict ((openChart Y).obj U) ≫ f ∧
        DerivedCategory.Q.map (N.unit.app (op ((openChart Y).obj U))) ≫ f =
          DerivedCategory.Q.map (M.unit.app (op U)) := by
  obtain ⟨f, hf, h⟩ := compareModelMaps (restrictModel N hu) M
  let p : limit N.val ⟶ limit (restrictModel N hu).val := limit.pre N.val (openChart Y).op
  have hp₀ : IsIso p := isIso_sectionsPre Y N
  let e := DerivedCategory.Q.mapIso (@asIso _ _ _ _ p hp₀) ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map (limMap f)) hf
  refine ⟨e, fun U => ⟨DerivedCategory.Q.map (f.app (op U)), ?_, h (op U)⟩⟩
  have hp : p ≫ limit.π (restrictModel N hu).val (op U) =
      limit.π N.val (op ((openChart Y).obj U)) := limit.pre_π N.val (openChart Y).op (op U)
  exact mapRestrictionSquare DerivedCategory.Q p (limMap f)
    (limit.π (restrictModel N hu).val (op U)) (limit.π N.val (op ((openChart Y).obj U)))
    (limit.π M.val (op U)) (f.app (op U)) hp (limMap_π f (op U))

end RestrictModels

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. For a smooth scheme `X` the value of
`deRhamCohomology` at `X` is the Zariski hypercohomology `RΓ(X_Zar, Ω^•_{X/ℤ})`, computed with any
model. Under this identification the restriction to every affine open `U` is the pullback to
`RΓ_dR(U/ℤ) ≃ Ω^•_{Γ(U)/ℤ}`. -/
theorem deRhamCohomology_zariski (M : IntegralModel (zariski Y) (zariskiForms Y)) :
    ∃ e : deRhamCohomology.obj (op Y) ≅ lift.obj M.sections, ∀ U : AffOpens Y,
      e.hom ≫ lift.map (M.restrict U) =
        deRhamCohomology.map (chartMap Y ((openChart Y).obj U)).op ≫
          affineDeRham.inv.app ((Descent.chartRings Y).obj (op ((openChart Y).obj U))) ≫
            lift.map (DerivedCategory.Q.map (M.unit.app (op U))) := by
  obtain ⟨N⟩ := exists_etaleForms_model Y
  obtain ⟨s, hs⟩ := deRhamCohomology_etale N
  obtain ⟨e, he⟩ := restrictModelSections N (isIso_etaleForms_unit N) M
  refine ⟨s ≪≫ lift.mapIso e, fun U => ?_⟩
  let V := (openChart Y).obj U
  obtain ⟨f, hf, hu⟩ := he U
  exact transferRestriction lift s e (N.restrict V) (M.restrict U)
    (deRhamCohomology.map (chartMap Y V).op)
    (affineDeRham.inv.app ((Descent.chartRings Y).obj (op V)))
    (DerivedCategory.Q.map (N.unit.app (op V))) (DerivedCategory.Q.map (M.unit.app (op U)))
    f (hs V) hf hu

end Masullo.Complete.UncompletedCrystalline
