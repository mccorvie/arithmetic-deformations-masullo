module

public import Masullo.PartI.Chapter2.Crystals.RawSitePullback
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_PointComparison
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointResolution
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SeparatedResolution
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonSite
import Masullo.PartI.Chapter3.HodgeTate.SpecialFibreNaturality_Imports

/-! # Naturality on the derived fibre at one

Complete Theorem I.3.1.1.1, pp. 73–74. The map on the raw site is
`RawSitePullback.rawPB`. The middle comparison is proved natural for
`HabiroModel.pullback` by comparing two cones on pairs of charts under
the affine unit. The Taylor-linear map is determined by completion.

`crystalline_natural` gives the three squares in the point models of
`UncompletedCrystalline`. The squares in `geometric_squares` use restriction
to the affine étale basis and a single resolution of the structure modules
on all affine PD thickenings. The composites are in `geometric_deRham` and
`geometric_outer`.
-/

public section
noncomputable section
namespace Masullo.Complete.SpecialFibreNaturality

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.Complete.Globalisation
  Masullo.Complete.CrystallineSite PairedSite RawSitePullback
  Masullo.Complete.UncompletedCrystalline Masullo.ADII.Hab.TaylorNatural
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "Sp" => smoothSpec.rightOp
local notation "Q" => DerivedCategory.Q
local notation "ι" => DerivedCategory.Plus.ι

local notation "R(" X ")" => Descent.chartRings X
local notation "Et(" X ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj X)
local notation "X(" A ")" => smoothSpec.obj (op A)

section ChartCones
variable {X Y : SmSch} (M : HabiroModel) (E : SmSchᵒᵖ ⥤ Cx)
  (η : habiroCohomologyComplex ⟶ Sp ⋙ E)

private theorem local_unit (Y : SmSch) (b : R(Y) ⋙ Sp ⋙ E ⟶ (M.model Y).val)
    (hb : Functor.whiskerLeft R(Y) η ≫ b = (M.model Y).unit)
    (hq : ∀ U, QuasiIso (b.app U)) :
    IsLocalQuasiIso Et(Y) (Functor.whiskerLeft R(Y) η) := by
  intro n
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  have : IsIso (Functor.whiskerRight b H) := (NatTrans.isIso_iff_isIso_app _).mpr fun U => by
    have := hq U
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (b.app U) n))
  have h := (Et(Y).W_iff _).mp ((M.model Y).isLocal n)
  erw [← hb, Functor.whiskerRight_comp, Functor.map_comp] at h
  exact (Et(Y).W_iff _).mpr (@IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    ((presheafToSheaf Et(Y) ModH).map_isIso (Functor.whiskerRight b H)) h)

private theorem pairs (f : X ⟶ Y)
    (b : ∀ W : SmSch, R(W) ⋙ Sp ⋙ E ⟶ (M.model W).val)
    (hb : ∀ W, Functor.whiskerLeft R(W) η ≫ b W = (M.model W).unit)
    (hq : ∀ W U, QuasiIso ((b W).app U)) :
    (Q).map (limit.pre (R(Y) ⋙ Sp ⋙ E) (pairTarget f) ≫ limMap
      (Functor.whiskerRight (pairRingMap f) (Sp ⋙ E) ≫ Functor.whiskerLeft (pairSource f) (b X))) =
    (Q).map (limit.pre (R(Y) ⋙ Sp ⋙ E) (pairTarget f) ≫ limMap
      (Functor.whiskerLeft (pairTarget f) (b Y) ≫ M.pull f)) := by
  apply QOmegaAlgebra.Paired.cancel_pairs f _ (local_unit M E η Y (b Y) (hb Y) (hq Y))
  apply NatTrans.ext
  funext p
  let u := (pairRingMap f).app p
  have ex := NatTrans.congr_app (hb X) ((pairSource f).obj p)
  have ey := NatTrans.congr_app (hb Y) ((pairTarget f).obj p)
  rw [NatTrans.comp_app] at ex ey
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    ← Category.assoc, ← η.naturality u, Category.assoc, ex,
    ← Category.assoc _ _ ((M.pull f).app p), ey, M.unit_pull_app]

private theorem cone_natural (f : X ⟶ Y)
    (b : ∀ W : SmSch, R(W) ⋙ Sp ⋙ E ⟶ (M.model W).val)
    (w : ∀ W : SmSch, E.obj (op W) ⟶ limit (M.model W).val)
    (hb : ∀ W, Functor.whiskerLeft R(W) η ≫ b W = (M.model W).unit)
    (hq : ∀ W U, QuasiIso ((b W).app U))
    (hw : ∀ W U, w W ≫ limit.π (M.model W).val (op U) =
      E.map (chartMap W U).op ≫ (b W).app (op U)) :
    (Q).map (E.map f.op) ≫ (Q).map (w X) = (Q).map (w Y) ≫ M.pullback f := by
  let r : E.obj (op Y) ⟶ limit (R(Y) ⋙ Sp ⋙ E) := limit.lift _ (ChartResolution.charts Y E)
  have hr (U : Y.obj.AffineEtaleᵒᵖ) :
      r ≫ limit.π _ U = E.map (chartMap Y U.unop).op := limit.lift_π _ _
  let q := limit.pre (M.model X).val (pairSource f)
  let s := Functor.whiskerRight (pairRingMap f) (Sp ⋙ E) ≫ Functor.whiskerLeft (pairSource f) (b X)
  let t := Functor.whiskerLeft (pairTarget f) (b Y) ≫ M.pull f
  have hs : (E.map f.op ≫ w X) ≫ q = r ≫ limit.pre _ (pairTarget f) ≫ limMap s := by
    apply limit.hom_ext
    intro p
    let u := (pairRingMap f).app p
    have e : f.op ≫ (chartMap X ((pairSource f).obj p).unop).op =
        (chartMap Y ((pairTarget f).obj p).unop).op ≫ (Sp).map u :=
      Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (pairArrow_over f p).symm)
    erw [Category.assoc, limit.pre_π, Category.assoc, hw, ← Category.assoc,
      ← E.map_comp, e, E.map_comp, Category.assoc, Category.assoc r, Category.assoc (limit.pre _ _),
      limMap_π, limit.pre_π_assoc, ← Category.assoc r, hr]
    rfl
  have ht : (w Y ≫ M.pullbackComplex f) ≫ q = r ≫ limit.pre _ (pairTarget f) ≫ limMap t := by
    apply limit.hom_ext
    intro p
    erw [Category.assoc, limit.pre_π, Category.assoc, M.pullbackComplex_π, ← Category.assoc,
      hw, Category.assoc, Category.assoc r, Category.assoc (limit.pre _ _),
      limMap_π, limit.pre_π_assoc, ← Category.assoc r, hr]
    rfl
  have : IsIso q := pairSections_isIso f (M.model X)
  apply (cancel_mono ((Q).map q)).mp
  erw [HabiroModel.pullback, ← (Q).map_comp, ← (Q).map_comp, hs,
    ← (Q).map_comp (w Y), ← (Q).map_comp, ht, (Q).map_comp r, (Q).map_comp r,
    pairs M E η f b hb hq]

end ChartCones

section Descent

variable (M : HabiroModel)

-- Identify the sections using a single geometric diagram for every scheme.
-- The cone identities, including the unit, hold before localization.
private theorem compare_models (N : NaturalValues)
    (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology) (hd : N.ChartCompatible d)
    (hg : N.Geometric) :
    ∃ k : ∀ X : SmSch, N.C.obj (op X) ≅ M.sections X,
      (∀ {X Y : SmSch} (f : X ⟶ Y),
        N.C.map f.op ≫ (k X).hom = (k Y).hom ≫ M.pullback f) ∧
      ∀ (Y : SmSch) (U : Y.obj.AffineEtale),
        d.hom.app (op Y) ≫ deRhamCohomology.map (chartMap Y U).op =
        lift.map (fibreAtOne.map (k Y).hom ≫ restrictToForms (M.model Y) U) ≫
          affineDeRham.hom.app (R(Y).obj (op U)) := by
  obtain ⟨E, η, e, he⟩ := hg
  have h (Y : SmSch) (P : HyperModel Et(Y) (chartRule Y))
      (T : ThreeValues Y) (ht : T.et = P) :
      ∃ (k : N.C.obj (op Y) ≅ P.sections)
        (b : R(Y) ⋙ Sp ⋙ E ⟶ P.val) (w : E.obj (op Y) ⟶ limit P.val),
        Functor.whiskerLeft R(Y) η ≫ b = P.unit ∧
        (∀ U, QuasiIso (b.app U)) ∧
        (∀ U, w ≫ limit.π P.val (op U) = E.map (chartMap Y U).op ≫ b.app (op U)) ∧
        k.hom = e.hom.app (op Y) ≫ (Q).map w ∧
        ∀ U : Y.obj.AffineEtale,
          d.hom.app (op Y) ≫ deRhamCohomology.map (chartMap Y U).op =
          lift.map (fibreAtOne.map k.hom ≫ restrictToForms P U) ≫
            affineDeRham.hom.app (R(Y).obj (op U)) := by
    subst P
    obtain ⟨b, w, hb, hq, hw, hk⟩ := he Y T
    exact ⟨N.k Y T, b, w, hb, hq, hw, hk, hd Y T⟩
  choose k b w hb hq hw hk hc using fun Y : SmSch =>
    h Y (M.model Y) _ (TaylorGlobal.exists_threeValues_over M Y).choose_spec
  refine ⟨k, ?_, hc⟩
  intro X Y f
  erw [hk X, hk Y, ← Category.assoc, e.hom.naturality, Category.assoc, Category.assoc]
  exact congrArg (e.hom.app (op Y) ≫ ·) (cone_natural M E η f b w hb hq hw)

private theorem forms_comparison :
    ∃ a : ∀ X : SmSch, lift.obj (fibreAtOne.obj (M.sections X)) ≅ deRhamCohomology.obj (op X),
      (∀ {X Y : SmSch} (f : X ⟶ Y), lift.map (fibreAtOne.map (M.pullback f)) ≫ (a X).hom =
        (a Y).hom ≫ deRhamCohomology.map f.op) ∧
      ∀ (Y : SmSch) (U : Y.obj.AffineEtale),
        (a Y).hom ≫ deRhamCohomology.map (chartMap Y U).op =
          lift.map (restrictToForms (M.model Y) U) ≫ affineDeRham.hom.app (R(Y).obj (op U)) := by
  obtain ⟨N, d, hg, hd, -⟩ := etale_deRham_natural
  obtain ⟨k, hk, hc⟩ := compare_models M N d hd hg
  let F := fibreAtOne ⋙ lift
  refine ⟨fun X => (F.mapIso (k X)).symm ≪≫ d.app (op X), ?_, ?_⟩
  · intro X Y f
    have h : M.pullback f ≫ (k X).inv = (k Y).inv ≫ N.C.map f.op := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hk, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change F.map (M.pullback f) ≫ F.map (k X).inv ≫ d.hom.app (op X) =
      (F.map (k Y).inv ≫ d.hom.app (op Y)) ≫ _
    rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc, Category.assoc]
    exact congrArg (F.map (k Y).inv ≫ ·) (d.hom.naturality f.op)
  · intro Y U
    change (lift.map (fibreAtOne.map (k Y).inv) ≫ d.hom.app (op Y)) ≫ _ = _
    erw [Category.assoc, hc, ← Category.assoc, ← lift.map_comp, ← Category.assoc (fibreAtOne.map (k Y).inv),
      ← fibreAtOne.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

end Descent

/-! ## The three arrows of (I.3.1.1.1) -/

section Comparisons

variable (N : NaturalComparison) (M : HabiroModel) {X Y : SmSch}

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The first arrow is the
map from the labelled presentations to the étale model, evaluated at one. -/
@[expose] def siteEtaleIso (X : SmSch) :
    fibreAtOne.obj ((ι).obj (cohomology X)) ≅ fibreAtOne.obj (M.sections X) :=
  @asIso _ _ _ _ _ (isIso_fibreAtOne_map _ (siteToEtale_reduction N M X))

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The second arrow compares
étale sections with the complex of forms on smooth affine points. -/
def etaleFormsIso (X : SmSch) :
    lift.obj (fibreAtOne.obj (M.sections X)) ≅ deRhamCohomology.obj (op X) :=
  (forms_comparison M).choose X

/-- Paper: Complete Theorem I.3.1.1.1, p. 74, (I.3.1.1.2). On each affine
étale chart the map is the given affine comparison after restriction. -/
theorem etaleFormsIso_chart (Y : SmSch) (U : Y.obj.AffineEtale) :
    (etaleFormsIso M Y).hom ≫ deRhamCohomology.map (chartMap Y U).op =
      lift.map (restrictToForms (M.model Y) U) ≫ affineDeRham.hom.app (R(Y).obj (op U)) :=
  (forms_comparison M).choose_spec.2 Y U

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The third arrow is chosen
once on the category of smooth schemes, compatibly with functions. -/
def formsCrisIso : deRhamCohomology ≅ crystallineCohomology :=
  deRham_crystalline_natural.choose

/-- Projection to functions corresponds to restriction to trivial thickenings. -/
theorem formsCrisIso_functions :
    formsCrisIso.hom ≫ crystallineToFunctions = deRhamToFunctions :=
  deRham_crystalline_natural.choose_spec

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The first square uses
postcomposition on all tests on top and restriction on pairs below. -/
theorem site_etale_square (f : X ⟶ Y) :
    CommSq (fibreAtOne.map ((ι).map (rawPB f))) (siteEtaleIso N M Y).hom
      (siteEtaleIso N M X).hom (fibreAtOne.map (M.pullback f)) :=
  fibreAtOne.map_commSq ⟨rawPB_etale f N M⟩

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The second square uses
the actual pullback of the étale model and the pullback of forms. -/
theorem etale_forms_square (f : X ⟶ Y) :
    CommSq (lift.map (fibreAtOne.map (M.pullback f))) (etaleFormsIso M Y).hom
      (etaleFormsIso M X).hom (deRhamCohomology.map f.op) :=
  ⟨(forms_comparison M).choose_spec.1 f⟩

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The third square uses
postcomposition by the given map on smooth points and on closed points
of divided power thickenings. -/
theorem forms_cris_square (f : X ⟶ Y) :
    CommSq (deRhamCohomology.map f.op) (formsCrisIso.hom.app (op Y))
      (formsCrisIso.hom.app (op X)) (crystallineCohomology.map f.op) :=
  ⟨formsCrisIso.hom.naturality f.op⟩

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The three naturality
squares for an arbitrary morphism of smooth schemes over the integers. -/
theorem crystalline_natural (f : X ⟶ Y) :
    CommSq (fibreAtOne.map ((ι).map (rawPB f))) (siteEtaleIso N M Y).hom
        (siteEtaleIso N M X).hom (fibreAtOne.map (M.pullback f)) ∧
    CommSq (lift.map (fibreAtOne.map (M.pullback f))) (etaleFormsIso M Y).hom
        (etaleFormsIso M X).hom (deRhamCohomology.map f.op) ∧
    CommSq (deRhamCohomology.map f.op) (formsCrisIso.hom.app (op Y))
        (formsCrisIso.hom.app (op X)) (crystallineCohomology.map f.op) :=
  ⟨site_etale_square N M f, etale_forms_square M f, forms_cris_square f⟩

/-- The composite comparison with de Rham cohomology. -/
@[expose] def rawFormsIso (X : SmSch) :
    lift.obj (fibreAtOne.obj ((ι).obj (cohomology X))) ≅ deRhamCohomology.obj (op X) :=
  lift.mapIso (siteEtaleIso N M X) ≪≫ etaleFormsIso M X

/-- The composite square from the raw site to differential forms. -/
theorem raw_forms_square (f : X ⟶ Y) :
    CommSq (lift.map (fibreAtOne.map ((ι).map (rawPB f)))) (rawFormsIso N M Y).hom
      (rawFormsIso N M X).hom (deRhamCohomology.map f.op) :=
  (lift.map_commSq (site_etale_square N M f)).vert_comp (etale_forms_square M f)

/-- The outer square with the classical crystalline pullback. -/
theorem raw_cris_square (f : X ⟶ Y) :
    CommSq (lift.map (fibreAtOne.map ((ι).map (rawPB f))))
      ((rawFormsIso N M Y).hom ≫ formsCrisIso.hom.app (op Y))
      ((rawFormsIso N M X).hom ≫ formsCrisIso.hom.app (op X)) (crystallineCohomology.map f.op) :=
  (raw_forms_square N M f).vert_comp (forms_cris_square f)

end Comparisons

section Points
variable {X Y : SmSch} (f : X ⟶ Y)

/-- The pullback in the de Rham square evaluates at a smooth affine point
by composing that point with the scheme map. -/
theorem forms_evaluation (A : SmoothZ) (x : X(A) ⟶ X) :
    deRhamCohomology.map f.op ≫ pointEvaluation (smoothPoints.obj X) deRham A x =
      pointEvaluation (smoothPoints.obj Y) deRham A (x ≫ f) :=
  pointEvaluation_pullback _ deRham (smoothPoints.map f) A x

local notation "PD" => Thickening.structureModules ⋙ CochainComplex.single₀ (ModuleCat ℤ)

/-- The crystalline pullback evaluates at every affine PD thickening by
composing its closed point with the scheme map, leaving the PD ring fixed. -/
theorem crystalline_evaluation (T : Thickening) (x : Spec T.R ⟶ X.obj) :
    crystallineCohomology.map f.op ≫ pointEvaluation (crystallinePoints.obj X) (PD) T x =
      pointEvaluation (crystallinePoints.obj Y) (PD) T (x ≫ f.hom) :=
  pointEvaluation_pullback _ (PD) (crystallinePoints.map f) T x

end Points

/-! ## The completed site over the Taylor ring -/

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "H₀" => algebraMap (Polynomial ℤ) Habiro h
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "DSh" => (DerivedCategory (ModuleCat Sh) : Type 1)

section Coefficients
open CochainComplex.DerivedExtensionScalars

-- Both augmentation ideals are generated by the same element. The quotient
-- section over the integers suffices for the derived counit test.
private theorem taylor_surj_mod (s : Sh) : ∃ a b, s = taylor a + taylor H₀ * b := by
  let a : Habiro := (completedBaseAug s : ℤ)
  have he : s - taylor a ∈ RingHom.ker completedBaseAug := by
    rw [RingHom.mem_ker, map_sub]
    simp only [a, map_intCast, Int.cast_id, sub_self]
  rw [Descent.specialFibre_quotient.2, Ideal.mem_span_singleton, ← taylor_algebraMap] at he
  obtain ⟨b, hb⟩ := he
  exact ⟨a, b, sub_eq_iff_eq_add'.mp hb⟩

private theorem counit_iso (K : DSh) :
    IsIso (derivedAtOne.map ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.counit.app K)) := by
  let q := (Int.castRingHom (Habiro ⧸ Ideal.span {H₀})).comp completedBaseAug
  have he : q.comp taylor = Ideal.Quotient.mk _ := by
    apply RingHom.ext
    intro x
    change (TaylorNerve.aug x : Habiro ⧸ Ideal.span {H₀}) = Ideal.Quotient.mk _ x
    rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {H₀})), Ideal.Quotient.eq,
      ← TaylorNerve.aug_quotient.2, RingHom.mem_ker, map_sub, map_intCast, Int.cast_id, sub_self]
  have ht : IsRegular (taylor H₀) := by
    rw [taylor_algebraMap]
    exact Descent.completed_parameter_regular
  have hi := TaylorBaseChange.isIso_baseChange_transpose taylor H₀
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h) ht taylor_surj_mod
    q he completedBaseAug aug_h (Y := K) (𝟙 _) (by infer_instance)
  rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at hi
  exact hi

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, and Proposition I.3.2.1.3,
p. 84. On Taylor complexes the derived fibre over the Habiro ring agrees
with derived extension along the constant term map on the Taylor ring. -/
def fibreRestrictIso : resD ⋙ fibreAtOne ≅ derivedAtOne :=
  Functor.isoWhiskerLeft resD (totalDerivedExtensionScalarsComp.{0,0} taylor completedBaseAug).symm ≪≫
    @asIso _ _ _ _ (Functor.whiskerRight
      (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.counit derivedAtOne)
      ((NatTrans.isIso_iff_isIso_app _).mpr counit_iso)

end Coefficients

open TaylorSite (completedCohomology completedCohomologyRestrict completedCohomologyRestrict_isIso
  completionTaylorMap completionTaylorMap_restrict completedCohomology_isCompletion
  completedCohomology_complete)

section TaylorMap

variable {X Y Z : SmSch}

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The Taylor-linear
pullback is the unique extension of the raw pullback along the unit. -/
def taylorPullback (f : X ⟶ Y) :
    (ι).obj (completedCohomology Y) ⟶ (ι).obj (completedCohomology X) :=
  ((completedCohomology_isCompletion Y _ (completedCohomology_complete X)).surjective
    ((ι).map (rawPB f) ≫ completionTaylorMap X)).choose

/-- The defining square of the Taylor-linear pullback. -/
theorem taylorPullback_unit (f : X ⟶ Y) :
    completionTaylorMap Y ≫ (resD).map (taylorPullback f) =
      (ι).map (rawPB f) ≫ completionTaylorMap X :=
  ((completedCohomology_isCompletion Y _ (completedCohomology_complete X)).surjective
    ((ι).map (rawPB f) ≫ completionTaylorMap X)).choose_spec

/-- Forgetting Taylor scalars recovers the completed site pullback
defined by the two restrictions on the joint site. -/
theorem taylorPullback_restrict (f : X ⟶ Y) :
    (resD).map (taylorPullback f) ≫ (ι).map (completedCohomologyRestrict X) =
      (ι).map (completedCohomologyRestrict Y) ≫ (ι).map (completedPullback f) := by
  have hi := completedCohomologyRestrict_isIso Y
  let F := derivedReduction H₀
  have hu : IsIso (F.map (completionTaylorMap Y)) := by
    have h := congrArg F.map (completionTaylorMap_restrict Y)
    erw [F.map_comp] at h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (F.map_isIso
      ((ι).map (completedCohomologyRestrict Y)))
        ((congrArg IsIso h).mpr (completedSiteCohomology_isCompletion Y).2)
  apply (bijective_precomp_of_taylor_reduction hu (completedSiteCohomology_isCompletion X).1).injective
  dsimp only
  erw [← Category.assoc, taylorPullback_unit, Category.assoc, completionTaylorMap_restrict,
    ← Category.assoc, completionTaylorMap_restrict, ← Functor.map_comp, ← Functor.map_comp,
    rawPB_completed]

/-- The Taylor-linear map on spectra agrees with the affine pullback
on the completed structure sheaf over the Taylor ring. -/
theorem taylorPullback_affine {A B : SmoothZ} (u : A ⟶ B) :
    taylorPullback (smoothSpec.map u.op) = TaylorSite.completedPullback u := by
  apply (completedCohomology_isCompletion X(A) _ (completedCohomology_complete X(B))).injective
  dsimp only
  erw [taylorPullback_unit, rawPB_affine, TaylorSite.completionTaylorMap_completedPullback,
    TaylorGlobal.sitePullback_eq_crisPullbackUncompleted]
  rfl

/-- Taylor pullback preserves identities. -/
theorem taylorPullback_id (X : SmSch) : taylorPullback (𝟙 X) = 𝟙 _ := by
  apply (completedCohomology_isCompletion X _ (completedCohomology_complete X)).injective
  dsimp only
  rw [taylorPullback_unit, rawPB_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- Taylor pullback is contravariant. -/
theorem taylorPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    taylorPullback (f ≫ g) = taylorPullback g ≫ taylorPullback f := by
  apply (completedCohomology_isCompletion Z _ (completedCohomology_complete X)).injective
  dsimp only
  rw [taylorPullback_unit, rawPB_comp, Functor.map_comp, Functor.map_comp,
    ← Category.assoc (completionTaylorMap Z), taylorPullback_unit, Category.assoc,
    Category.assoc, taylorPullback_unit]

end TaylorMap

section Completion

variable (N : NaturalComparison) (M : HabiroModel) {X Y : SmSch}

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The completion unit of
the structure sheaf becomes an isomorphism on the derived fibre. -/
@[expose] def unitIso (X : SmSch) :
    fibreAtOne.obj ((ι).obj (cohomology X)) ≅
    fibreAtOne.obj ((ι).obj (completedSiteCohomology X)) :=
  @asIso _ _ _ _ _ (isIso_fibreAtOne_map _ (completedSiteCohomology_isCompletion X).2)

/-- The completed and uncompleted pullbacks agree under the actual unit. -/
theorem unit_square (f : X ⟶ Y) :
    CommSq (fibreAtOne.map ((ι).map (rawPB f))) (unitIso Y).hom (unitIso X).hom
      (fibreAtOne.map ((ι).map (completedPullback f))) :=
  fibreAtOne.map_commSq ((ι).map_commSq ⟨(rawPB_completed f).symm⟩)

/-- The completed pullback also specializes to the map on the completed
bar of all affine tests. -/
theorem completed_bar_square (f : X ⟶ Y) :
    CommSq (fibreAtOne.map ((ι).map (completedPullback f)))
      (fibreAtOne.map (completedRawIso Y).hom) (fibreAtOne.map (completedRawIso X).hom)
      (fibreAtOne.map (taylorCompletionFunctor.map ((Q).map (Comparison.allAffine.map f.hom.op)))) :=
  fibreAtOne.map_commSq ⟨completed_raw_square f⟩

/-- Change coefficients on the completed site by restriction from the
Taylor ring followed by the derived counit at one. -/
def taylorFibreIso (X : SmSch) :
    fibreAtOne.obj ((ι).obj (completedSiteCohomology X)) ≅
    derivedAtOne.obj ((ι).obj (completedCohomology X)) :=
  have := completedCohomologyRestrict_isIso X
  fibreAtOne.mapIso ((ι).mapIso (asIso (completedCohomologyRestrict X))).symm ≪≫
    fibreRestrictIso.app ((ι).obj (completedCohomology X))

/-- Specializing the joint-site map over ℋ and the Taylor-linear
map over ℤ[[h]] gives the same pullback. -/
theorem taylor_fibre_square (f : X ⟶ Y) :
    CommSq (fibreAtOne.map ((ι).map (completedPullback f)))
      (taylorFibreIso Y).hom (taylorFibreIso X).hom (derivedAtOne.map (taylorPullback f)) := by
  have := completedCohomologyRestrict_isIso X
  have := completedCohomologyRestrict_isIso Y
  have sq : CommSq ((resD).map (taylorPullback f))
      ((ι).mapIso (asIso (completedCohomologyRestrict Y))).hom
      ((ι).mapIso (asIso (completedCohomologyRestrict X))).hom ((ι).map (completedPullback f)) :=
    ⟨taylorPullback_restrict f⟩
  exact (fibreAtOne.map_commSq sq.vert_inv).vert_comp
    ⟨fibreRestrictIso.hom.naturality (taylorPullback f)⟩

/-- The completed comparison with étale sections on the special fibre. -/
@[expose] def completedEtaleIso (X : SmSch) :
    derivedAtOne.obj ((ι).obj (completedCohomology X)) ≅ fibreAtOne.obj (M.sections X) :=
  (taylorFibreIso X).symm ≪≫ (unitIso X).symm ≪≫ siteEtaleIso N M X

/-- The completed first square over ℤ[[h]]. -/
theorem completed_etale_square (f : X ⟶ Y) :
    CommSq (derivedAtOne.map (taylorPullback f)) (completedEtaleIso N M Y).hom
      (completedEtaleIso N M X).hom (fibreAtOne.map (M.pullback f)) :=
  (taylor_fibre_square f).vert_inv.vert_comp
    ((unit_square f).vert_inv.vert_comp (site_etale_square N M f))

/-- The completed comparison with de Rham cohomology. -/
@[expose] def completedFormsIso (X : SmSch) :
    lift.obj (derivedAtOne.obj ((ι).obj (completedCohomology X))) ≅
      deRhamCohomology.obj (op X) :=
  lift.mapIso (completedEtaleIso N M X) ≪≫ etaleFormsIso M X

/-- The de Rham square for the completed structure sheaf. -/
theorem completed_forms_square (f : X ⟶ Y) :
    CommSq (lift.map (derivedAtOne.map (taylorPullback f))) (completedFormsIso N M Y).hom
      (completedFormsIso N M X).hom (deRhamCohomology.map f.op) :=
  (lift.map_commSq (completed_etale_square N M f)).vert_comp (etale_forms_square M f)

/-- The outer crystalline square for the completed structure sheaf. -/
theorem completed_cris_square (f : X ⟶ Y) :
    CommSq (lift.map (derivedAtOne.map (taylorPullback f)))
      ((completedFormsIso N M Y).hom ≫ formsCrisIso.hom.app (op Y))
      ((completedFormsIso N M X).hom ≫ formsCrisIso.hom.app (op X))
      (crystallineCohomology.map f.op) :=
  (completed_forms_square N M f).vert_comp (forms_cris_square f)

end Completion

section Laws

variable (M : HabiroModel) {X Y Z : SmSch}

/-- Identity laws on every row of the specialized comparisons. -/
theorem special_id (X : SmSch) :
    fibreAtOne.map ((ι).map (rawPB (𝟙 X))) = 𝟙 _ ∧
    fibreAtOne.map ((ι).map (completedPullback (𝟙 X))) = 𝟙 _ ∧
    derivedAtOne.map (taylorPullback (𝟙 X)) = 𝟙 _ ∧
    fibreAtOne.map (M.pullback (𝟙 X)) = 𝟙 _ ∧
    deRhamCohomology.map (𝟙 X).op = 𝟙 _ ∧
    crystallineCohomology.map (𝟙 X).op = 𝟙 _ := by
  simp only [rawPB_id, completedPullback_id, taylorPullback_id, M.pullback_id, op_id,
    CategoryTheory.Functor.map_id, and_self]

/-- The horizontal maps of the squares compose in reverse scheme order. -/
theorem special_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    fibreAtOne.map ((ι).map (rawPB (f ≫ g))) =
      fibreAtOne.map ((ι).map (rawPB g)) ≫ fibreAtOne.map ((ι).map (rawPB f)) ∧
    fibreAtOne.map ((ι).map (completedPullback (f ≫ g))) =
      fibreAtOne.map ((ι).map (completedPullback g)) ≫
        fibreAtOne.map ((ι).map (completedPullback f)) ∧
    derivedAtOne.map (taylorPullback (f ≫ g)) =
      derivedAtOne.map (taylorPullback g) ≫ derivedAtOne.map (taylorPullback f) ∧
    fibreAtOne.map (M.pullback (f ≫ g)) =
      fibreAtOne.map (M.pullback g) ≫ fibreAtOne.map (M.pullback f) ∧
    deRhamCohomology.map (f ≫ g).op = deRhamCohomology.map g.op ≫ deRhamCohomology.map f.op ∧
    crystallineCohomology.map (f ≫ g).op =
      crystallineCohomology.map g.op ≫ crystallineCohomology.map f.op := by
  simp only [rawPB_comp, completedPullback_comp, taylorPullback_comp, M.pullback_comp, op_comp,
    CategoryTheory.Functor.map_comp, and_self]

end Laws

section Affine

variable (N : NaturalComparison) (M : HabiroModel) {A B : SmoothZ}

/-- On spectra the completion and coefficient squares specialize to the
two affine pullbacks and the Taylor-linear affine map. -/
theorem affine_units (u : A ⟶ B) :
    CommSq (fibreAtOne.map ((ι).map (crisPullbackUncompleted u)))
      (unitIso X(A)).hom (unitIso X(B)).hom (fibreAtOne.map (crisPullback u)) ∧
    CommSq (fibreAtOne.map (crisPullback u))
      (taylorFibreIso X(A)).hom (taylorFibreIso X(B)).hom
      (derivedAtOne.map (TaylorSite.completedPullback u)) := by
  rw [← rawPB_affine, ← completedPullback_affine, ← taylorPullback_affine]
  exact ⟨unit_square _, taylor_fibre_square _⟩

private theorem affine_forms (u : A ⟶ B) :
    CommSq (deRhamCohomology.map (smoothSpec.map u.op).op)
      (affineDeRham.inv.app A) (affineDeRham.inv.app B) (lift.map ((Q).map (forms.map u))) :=
  ⟨affineDeRham.inv.naturality u⟩

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Both affine specializations
intertwine the affine site pullbacks with pullback of differential forms. -/
theorem affine_squares (u : A ⟶ B) :
    CommSq (lift.map (fibreAtOne.map ((ι).map (crisPullbackUncompleted u))))
      ((rawFormsIso N M X(A)).hom ≫ affineDeRham.inv.app A)
      ((rawFormsIso N M X(B)).hom ≫ affineDeRham.inv.app B)
      (lift.map ((Q).map (forms.map u))) ∧
    CommSq (lift.map (derivedAtOne.map (TaylorSite.completedPullback u)))
      ((completedFormsIso N M X(A)).hom ≫ affineDeRham.inv.app A)
      ((completedFormsIso N M X(B)).hom ≫ affineDeRham.inv.app B)
      (lift.map ((Q).map (forms.map u))) := by
  rw [← rawPB_affine, ← taylorPullback_affine]
  exact ⟨(raw_forms_square N M _).vert_comp (affine_forms u),
    (completed_forms_square N M _).vert_comp (affine_forms u)⟩

end Affine

/-! ## Geometric pullback on the small étale basis -/

section Etale
variable {X Y Z : SmSch}
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "ModOne" => (ModuleCat ℤ : Type 2)
local notation "one(" X ")" =>
  Functor.obj (Functor.const (Scheme.AffineEtale (ObjectProperty.FullSubcategory.obj X))ᵒᵖ) PUnit
local notation "charts(" X ")" => pointSections (R(X) ⋙ deRham)

-- A constant sequence of affine stages contracts the resolution on a spectrum.
private def stages (A : SmoothZ) : SequentialPoints.Stages (smoothPoints.obj X(A)) where
  X _ := A
  u _ := 𝟙 _
  inj _ B f g h := by
    change smoothSpec.map f.op ≫ 𝟙 _ = smoothSpec.map g.op ≫ 𝟙 _ at h
    rw [Category.comp_id, Category.comp_id] at h
    exact (pointRing_map f).symm.trans ((congrArg pointRing h).trans (pointRing_map g))
  step _ := 𝟙 _
  fac _ := by rw [CategoryTheory.Functor.map_id]; rfl
  covers B x := by
    refine ⟨0, pointRing (A := A) (B := B) x, ?_⟩
    change smoothSpec.map _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact ObjectProperty.hom_ext _ (Spec.map_preimage (R := A.obj) (S := B.obj) x.hom)

private theorem affine_edge (I : SmSchᵒᵖ ⥤ CochainComplex ModZ ℕ) (A : SmoothZ) (n : ℕ) :
    QuasiIso ((BarDescent.family smoothSpec I).edge ((Sp).obj A) n) := by
  let F := (termDiagrams (Sp ⋙ I)).X n
  refine (stages A).quasiIso F _ (fun _ x => x)
    (fun _ => Function.surjective_id) (fun _ _ h => h 0) ?_ ?_
  · intro x hx
    refine ⟨x 0, fun k => ?_⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : F.map (𝟙 A) (x (k+1)) = x k := hx k
      rw [F.map_id] at h
      exact ih.trans h.symm
  · intro x k
    rw [PointFamily.edge_f]
    exact ConcreteCategory.congr_hom (((termDiagrams I).X n).map_id ((Sp).obj A)) x.down

open Descent in
private theorem acyclic (X : SmSch) (U : X.obj.AffineEtaleᵒᵖ) (q p : ℕ) (hp : 0 < p) :
    let G := sheafToPresheaf Et(X) ModZ ⋙ (evaluation _ ModZ).obj U
    IsZero ((G.rightDerived p).obj
      ((Scheme.AffineEtale.sheafEquiv X.obj ModZ).inverse.obj (etaleFormsSheaf X q))) := by
  intro G
  let E := Scheme.AffineEtale.sheafEquiv X.obj ModZ
  have : E.inverse.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full E.inverse
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let I := injectiveResolution (etaleFormsSheaf X q)
  let V := (Scheme.AffineEtale.Spec X.obj).obj U.unop
  refine IsZero.of_iso ?_ ((E.inverse.mapInjectiveResolution I).isoRightDerivedObj G p)
  have hz := (FormsSlice.isZero_forms_H' X U.unop q p hp).of_iso (moduleResolutionHomologyIso I V p)
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp hz)

/-- The point of each chart given by its structure map. -/
@[expose] def chartPoints (X : SmSch) : one(X) ⟶ R(X) ⋙ smoothPoints.obj X where
  app U := ↾fun _ => chartMap X U.unop
  naturality _ _ u := by
    apply ConcreteCategory.hom_ext
    exact fun _ => ObjectProperty.hom_ext _ u.unop.w.symm

/-- Étale hypercohomology computed on the affine basis by the bar complex
of the diagram of differential forms. -/
@[expose] def drSections (X : SmSch) : DerivedCategory ModOne :=
  charts(X).obj (op one(X))

/-- Restriction to the entire diagram of affine étale charts. -/
@[expose] def drRestriction (X : SmSch) : deRhamCohomology.obj (op X) ⟶ drSections X :=
  (pointSectionsRestrict R(X) deRham).app (op (smoothPoints.obj X)) ≫
    charts(X).map (chartPoints X).op

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Restriction to charts is
an isomorphism by descent for every sheaf of forms. -/
theorem drRestriction_isIso (X : SmSch) : IsIso (drRestriction X) := by
  let b := (pointBicomplexRestrict R(X) deRham).app (op (smoothPoints.obj X))
  let c := (pointBicomplex (R(X) ⋙ deRham)).map (chartPoints X).op
  change IsIso (totalize.map b ≫ totalize.map c)
  rw [← totalize.map_comp]
  exact totalize_isIso_of_columns _ fun q => SmoothForms.compare X q (chartPoints X)
    (fun _ => rfl) (fun W U => acyclic W U q) affine_edge

/-- The comparison to the small étale basis, with its particular restriction map. -/
@[expose] def drSiteIso (X : SmSch) : deRhamCohomology.obj (op X) ≅ drSections X :=
  @asIso _ _ _ _ _ (drRestriction_isIso X)

/-- Pull back a cochain by applying it to the whole diagram of charts of
the source, each mapped to the target by postcomposition with `f`. -/
@[expose] def drPull (f : X ⟶ Y) : drSections Y ⟶ drSections X :=
  (drSiteIso Y).inv ≫ (pointSectionsRestrict R(X) deRham).app (op (smoothPoints.obj Y)) ≫
    charts(X).map (chartPoints X ≫ Functor.whiskerLeft R(X) (smoothPoints.map f)).op

/-- Naturality of chart restriction, before evaluating at any single chart. -/
theorem dr_site_square (f : X ⟶ Y) :
    CommSq (deRhamCohomology.map f.op) (drSiteIso Y).hom (drSiteIso X).hom (drPull f) := by
  constructor
  rw [drPull, Iso.hom_inv_id_assoc, op_comp, CategoryTheory.Functor.map_comp]
  change (pointSections deRham).map (smoothPoints.map f).op ≫
      (pointSectionsRestrict R(X) deRham).app _ ≫ _ = _
  erw [← Category.assoc, (pointSectionsRestrict R(X) deRham).naturality]
  exact Category.assoc _ _ _

/-- Evaluation of the étale bar on a chart. -/
@[expose] def drChart (X : SmSch) (U : X.obj.AffineEtale) :
    drSections X ⟶ lift.obj ((Q).obj (forms.obj (R(X).obj (op U)))) :=
  pointEvaluation one(X) (R(X) ⋙ deRham) (op U) PUnit.unit

private theorem eval_affine (A : SmoothZ) :
    pointEvaluation (smoothPoints.obj X(A)) deRham A (smoothSpec.map (𝟙 A).op) =
      affineDeRham.inv.app A := by
  apply (cancel_epi (affineDeRham.hom.app A)).mp
  refine Eq.trans ?_ (affineDeRham.hom_inv_id_app A).symm
  have e := pointAugmentation_eval formsFamily A A (smoothSpec.map (𝟙 A).op)
  let F := ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙ DerivedCategory.Q ⋙ lift
  change _ = F.map (deRham.map (pointRing (smoothSpec.map (𝟙 A).op))) at e
  rw [pointRing_map, deRham.map_id, CategoryTheory.Functor.map_id] at e
  exact e

private theorem eval_point (X : SmSch) (A : SmoothZ) (y : X(A) ⟶ X) :
    pointEvaluation (smoothPoints.obj X) deRham A y =
      deRhamCohomology.map y.op ≫ affineDeRham.inv.app A := by
  have e := forms_evaluation y A (smoothSpec.map (𝟙 A).op)
  erw [eval_affine, show smoothSpec.map (𝟙 A).op = 𝟙 _ from smoothSpec.map_id (op A),
    Category.id_comp] at e
  exact e.symm

/-- Chart evaluation agrees with geometric restriction from smooth points. -/
theorem drChart_restrict (X : SmSch) (U : X.obj.AffineEtale) :
    (drSiteIso X).hom ≫ drChart X U =
      deRhamCohomology.map (chartMap X U).op ≫ affineDeRham.inv.app (R(X).obj (op U)) := by
  refine Eq.trans ?_ (eval_point X _ (chartMap X U))
  let p := (pointSectionsRestrict R(X) deRham).app (op (smoothPoints.obj X))
  let q := charts(X).map (chartPoints X).op
  exact (Category.assoc p q (drChart X U)).trans
    ((congrArg (p ≫ ·) (pointEvaluation_pullback _ (R(X) ⋙ deRham) (chartPoints X)
      (op U) PUnit.unit)).trans
      (pointEvaluation_restrict (smoothPoints.obj X) deRham R(X) (op U) (chartMap X U)))

/-- On a commuting pair of affine étale charts, pullback acts by the map
on forms of the given ring homomorphism. The scheme map can be arbitrary. -/
theorem drPull_chart (f : X ⟶ Y) (U : Y.obj.AffineEtale) (V : X.obj.AffineEtale)
    (u : R(Y).obj (op U) ⟶ R(X).obj (op V)) (h : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    drPull f ≫ drChart X V = drChart Y U ≫ lift.map ((Q).map (forms.map u)) := by
  have e : f.op ≫ (chartMap X V).op = (chartMap Y U).op ≫ (Sp).map u :=
    Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ h.symm)
  apply (cancel_epi (drSiteIso Y).hom).mp
  rw [← Category.assoc, ← (dr_site_square f).w, Category.assoc, drChart_restrict,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, e, CategoryTheory.Functor.map_comp,
    Category.assoc, ← Category.assoc (drSiteIso Y).hom, drChart_restrict, Category.assoc]
  exact congrArg (deRhamCohomology.map (chartMap Y U).op ≫ ·) (affine_forms u).w

/-- Comparison with any bounded below injective model on the small étale site. -/
@[expose] def drIntegralIso (X : SmSch) (P : IntegralModel Et(X) (etaleForms X)) :
    drSections X ≅ lift.obj P.sections :=
  (drSiteIso X).symm ≪≫ (deRhamCohomology_etale P).choose

/-- The comparison with injective sections respects each chart restriction. -/
theorem drIntegralIso_chart (X : SmSch) (P : IntegralModel Et(X) (etaleForms X))
    (U : X.obj.AffineEtale) :
    (drIntegralIso X P).hom ≫ lift.map (P.restrict U) =
      drChart X U ≫ lift.map ((Q).map (P.unit.app (op U))) := by
  apply (cancel_epi (drSiteIso X).hom).mp
  rw [← Category.assoc, ← Category.assoc _ (drChart X U), drChart_restrict, Category.assoc]
  dsimp only [drIntegralIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc (drSiteIso X).inv, Iso.hom_inv_id_assoc, Category.assoc]
  exact (deRhamCohomology_etale P).choose_spec U

end Etale

/-! ## Geometric pullback on divided power thickenings -/

section DividedPowers
open PointResolution
attribute [local instance] ModuleCat.hasLimitsOfSize AffineCris.cochainSigns
local notation "ModOne" => (ModuleCat ℤ : Type 2)
local notation "extQ" => (ComplexShape.embeddingUpNat.extendFunctor ModOne ⋙ DerivedCategory.Q)
local notation "pts(" X ")" => crystallinePoints.obj X
variable {X Y Z : SmSch}

/-- A single resolution on the category of affine thickenings over
`(ℤ,0)`, with terms separated for open covers of the closed point. -/
def pdResolution : InjectiveResolution (Thickening.structureModules ⋙ liftModules) :=
  SeparatedResolution.exists_resolution.choose

/-- Compatible families on all thickenings of affine schemes mapping to
the given scheme, with values in the resolution of the structure modules. -/
@[expose] def pdComplex : SmSchᵒᵖ ⥤ CochainComplex ModOne ℕ :=
  crystallinePoints.op ⋙ diagram pdResolution.cocomplex

/-- Pullback evaluates a family at the same thickening with its closed
point composed with the given scheme map. This holds in every degree. -/
theorem pdComplex_eval (f : X ⟶ Y) (n : ℕ) (T : Thickening) (x : Spec T.R ⟶ X.obj) :
    (pdComplex.map f.op).f n ≫ ev pts(X) (pdResolution.cocomplex.X n) T x =
      ev pts(Y) (pdResolution.cocomplex.X n) T (x ≫ f.hom) :=
  pull_ev pts(Y) (crystallinePoints.map f) _ T x

/-- Paper: Complete Theorem I.3.1.1.1, p. 73. Derived sections of
the classical crystalline structure sheaf on the big affine site. -/
@[expose] def pdSections : SmSchᵒᵖ ⥤ DerivedCategory ModOne := pdComplex ⋙ extQ

/-- Classical crystalline pullback, induced by restriction of families
along postcomposition on the category of affine PD thickenings. -/
@[expose] def pdPull (f : X ⟶ Y) : pdSections.obj (op Y) ⟶ pdSections.obj (op X) :=
  (extQ).map (pdComplex.map f.op)

/-- Compare the bar complex with resolved families on all schemes at
once, by the same map of diagrams on every category of elements. -/
def pdSiteIso : crystallineCohomology ≅ pdSections := by
  let u := (PointResolution.resolve Thickening.structureModules pdResolution).choose
  let t := Functor.whiskerRight (Functor.whiskerLeft crystallinePoints.op u) extQ
  have ht : IsIso t := by
    refine (NatTrans.isIso_iff_isIso_app _).mpr fun x => ?_
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff (u.app (crystallinePoints.op.obj x))
        ComplexShape.embeddingUpNat).mpr
        ((PointResolution.resolve Thickening.structureModules pdResolution).choose_spec _))
  exact @asIso _ _ _ _ t ht

/-- Naturality for the crystalline pullback defined on compatible families. -/
theorem pd_site_square (f : X ⟶ Y) :
    CommSq (crystallineCohomology.map f.op) (pdSiteIso.hom.app (op Y))
      (pdSiteIso.hom.app (op X)) (pdPull f) :=
  ⟨pdSiteIso.hom.naturality f.op⟩

/-- A local criterion for the chain map. It suffices to evaluate on
thickenings over an open cover of the source with factorizations through
opens of the target. No postcomposition of an open is used as an open. -/
theorem pdComplex_unique (f : X ⟶ Y)
    (a : pdComplex.obj (op Y) ⟶ pdComplex.obj (op X))
    (h : ∀ p : X.obj, ∃ (U V : SmSch) (i : U ⟶ X) (j : V ⟶ Y) (g : U ⟶ V),
      IsOpenImmersion i.hom ∧ p ∈ Set.range i.hom ∧ IsOpenImmersion j.hom ∧ i ≫ f = g ≫ j ∧
      ∀ (n : ℕ) (T : Thickening) (r : Spec T.R ⟶ U.obj),
        a.f n ≫ ev pts(X) (pdResolution.cocomplex.X n) T (r ≫ i.hom) =
        ev pts(Y) (pdResolution.cocomplex.X n) T (r ≫ g.hom ≫ j.hom)) :
    a = pdComplex.map f.op := by
  refine HomologicalComplex.hom_ext _ _ fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  let I := pdResolution.cocomplex.X n
  apply PointResolution.ext pts(X) I
  intro T b
  apply sub_eq_zero.mp
  have hd : SeparatedResolution.Detects I := SeparatedResolution.exists_resolution.choose_spec n
  apply hd T X b
  intro p
  obtain ⟨U, V, i, j, g, hi, hp, _, he, ha⟩ := h p
  refine ⟨U, i, hi, hp, fun S k r hr => ?_⟩
  have hv (w : (values pts(X)).obj I) :
      I.map k (ev pts(X) I T b w) = ev pts(X) I S (r ≫ i.hom) w :=
    (ConcreteCategory.congr_hom (ev_res pts(X) I k b) w).trans
      (congrArg (fun q => ev pts(X) I S q w) hr.symm)
  have e : (r ≫ i.hom) ≫ f.hom = r ≫ g.hom ≫ j.hom :=
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) (congrArg (fun u : U ⟶ Y => u.hom) he))
  erw [map_sub, hv, hv, sub_eq_zero]
  exact (ConcreteCategory.congr_hom (ha n S r) x).trans
    ((congrArg (fun q => ev pts(Y) I S q x) e.symm).trans
      (ConcreteCategory.congr_hom (pdComplex_eval f n S (r ≫ i.hom)) x).symm)

end DividedPowers

section GeometricSquares

variable (N : NaturalComparison) (M : HabiroModel) {X Y Z : SmSch}

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The second comparison
on the diagram of affine étale charts. -/
@[expose] def etaleDrIso (X : SmSch) :
    lift.obj (fibreAtOne.obj (M.sections X)) ≅ drSections X :=
  etaleFormsIso M X ≪≫ drSiteIso X

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The third comparison,
from the étale bar of forms to resolved families on PD thickenings. -/
@[expose] def drPdIso (X : SmSch) : drSections X ≅ pdSections.obj (op X) :=
  (drSiteIso X).symm ≪≫ formsCrisIso.app (op X) ≪≫ pdSiteIso.app (op X)

/-- The three squares with the site maps on the étale basis and the
classical crystalline site. -/
theorem geometric_squares (f : X ⟶ Y) :
    CommSq (fibreAtOne.map ((ι).map (rawPB f))) (siteEtaleIso N M Y).hom
        (siteEtaleIso N M X).hom (fibreAtOne.map (M.pullback f)) ∧
    CommSq (lift.map (fibreAtOne.map (M.pullback f))) (etaleDrIso M Y).hom
        (etaleDrIso M X).hom (drPull f) ∧
    CommSq (drPull f) (drPdIso Y).hom (drPdIso X).hom (pdPull f) :=
  ⟨site_etale_square N M f, (etale_forms_square M f).vert_comp (dr_site_square f),
    (dr_site_square f).vert_inv.vert_comp ((forms_cris_square f).vert_comp (pd_site_square f))⟩

/-- The uncompleted and Taylor-linear comparisons directly with the
geometric pullback on the small étale basis. -/
theorem geometric_deRham (f : X ⟶ Y) :
    CommSq (lift.map (fibreAtOne.map ((ι).map (rawPB f))))
      ((rawFormsIso N M Y).hom ≫ (drSiteIso Y).hom)
      ((rawFormsIso N M X).hom ≫ (drSiteIso X).hom) (drPull f) ∧
    CommSq (lift.map (derivedAtOne.map (taylorPullback f)))
      ((completedFormsIso N M Y).hom ≫ (drSiteIso Y).hom)
      ((completedFormsIso N M X).hom ≫ (drSiteIso X).hom) (drPull f) :=
  ⟨(raw_forms_square N M f).vert_comp (dr_site_square f),
    (completed_forms_square N M f).vert_comp (dr_site_square f)⟩

/-- Both specializations carry the given pullbacks to the classical
crystalline pullback through the same geometric comparisons. -/
theorem geometric_outer (f : X ⟶ Y) :
    CommSq (lift.map (fibreAtOne.map ((ι).map (rawPB f))))
      (((rawFormsIso N M Y).hom ≫ (drSiteIso Y).hom) ≫ (drPdIso Y).hom)
      (((rawFormsIso N M X).hom ≫ (drSiteIso X).hom) ≫ (drPdIso X).hom) (pdPull f) ∧
    CommSq (lift.map (derivedAtOne.map (taylorPullback f)))
      (((completedFormsIso N M Y).hom ≫ (drSiteIso Y).hom) ≫ (drPdIso Y).hom)
      (((completedFormsIso N M X).hom ≫ (drSiteIso X).hom) ≫ (drPdIso X).hom) (pdPull f) := by
  obtain ⟨a, b⟩ := geometric_deRham N M f
  have s := (geometric_squares N M f).2.2
  exact ⟨a.vert_comp s, b.vert_comp s⟩

/-- The geometric pullbacks on the two sites preserve identities. -/
theorem geometric_id (X : SmSch) : drPull (𝟙 X) = 𝟙 _ ∧ pdPull (𝟙 X) = 𝟙 _ := by
  refine ⟨(cancel_epi (drSiteIso X).hom).mp ?_, pdSections.map_id (op X)⟩
  rw [← (dr_site_square _).w, op_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- The geometric pullbacks on the two sites compose. -/
theorem geometric_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    drPull (f ≫ g) = drPull g ≫ drPull f ∧ pdPull (f ≫ g) = pdPull g ≫ pdPull f := by
  refine ⟨(cancel_epi (drSiteIso Z).hom).mp ?_, pdSections.map_comp g.op f.op⟩
  rw [← (dr_site_square _).w, op_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    (dr_site_square _).w, ← Category.assoc, (dr_site_square _).w, Category.assoc]

end GeometricSquares

section ChartCompatibility

variable (N : NaturalComparison) (M : HabiroModel) {X Y : SmSch}

/-- Paper: Complete Theorem I.3.1.1.1, p. 74, (I.3.1.1.2). On each
affine étale chart, restriction of the second comparison is the
specialization of the affine rule followed by the comparison on forms. -/
theorem etaleDrIso_chart (X : SmSch) (U : X.obj.AffineEtale) :
    (etaleDrIso M X).hom ≫ drChart X U = lift.map (restrictToForms (M.model X) U) := by
  change ((etaleFormsIso M X).hom ≫ (drSiteIso X).hom) ≫ _ = _
  erw [Category.assoc, drChart_restrict, ← Category.assoc, etaleFormsIso_chart, Category.assoc,
    affineDeRham.hom_inv_id_app, Category.comp_id]

/-- On a spectrum the second isomorphism evaluates by (I.3.1.1.2). -/
theorem etale_affine_chart (A : SmoothZ) :
    (etaleFormsIso M X(A)).hom ≫ affineDeRham.inv.app A =
      lift.map (restrictToForms (M.model X(A)) (ChartSite.AffineEtale.whole A.obj)) := by
  let W := ChartSite.AffineEtale.whole A.obj
  have e : chartMap X(A) W = 𝟙 X(A) := ObjectProperty.hom_ext _ rfl
  have h := etaleFormsIso_chart M X(A) W
  erw [e, op_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  erw [h, Category.assoc, affineDeRham.hom_inv_id_app, Category.comp_id]

/-- The affine comparison for the uncompleted site, via the whole chart
of the spectrum. -/
theorem raw_affine_chart (A : SmoothZ) :
    (rawFormsIso N M X(A)).hom ≫ affineDeRham.inv.app A =
      lift.map ((siteEtaleIso N M X(A)).hom ≫
        restrictToForms (M.model X(A)) (ChartSite.AffineEtale.whole A.obj)) :=
  (Category.assoc _ _ _).trans
    ((congrArg (lift.map (siteEtaleIso N M X(A)).hom ≫ ·) (etale_affine_chart M A)).trans
      (lift.map_comp _ _).symm)

/-- The same whole-chart formula for the Taylor-linear specialization. -/
theorem completed_affine_chart (A : SmoothZ) :
    (completedFormsIso N M X(A)).hom ≫ affineDeRham.inv.app A =
      lift.map ((completedEtaleIso N M X(A)).hom ≫
        restrictToForms (M.model X(A)) (ChartSite.AffineEtale.whole A.obj)) :=
  (Category.assoc _ _ _).trans
    ((congrArg (lift.map (completedEtaleIso N M X(A)).hom ≫ ·) (etale_affine_chart M A)).trans
      (lift.map_comp _ _).symm)

/-- Reduction of the chart-pair formula of I.2.1.2.1, followed by the
comparison (I.3.1.1.2) on both rings. -/
theorem raw_chart_pair (f : X ⟶ Y) (U : Y.obj.AffineEtale) (V : X.obj.AffineEtale)
    (u : R(Y).obj (op U) ⟶ R(X).obj (op V)) (h : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    CommSq (fibreAtOne.map ((ι).map (rawPB f)))
      (fibreAtOne.map (rawProjection Y U) ≫ chartComparison.hom.app (R(Y).obj (op U)))
      (fibreAtOne.map (rawProjection X V) ≫ chartComparison.hom.app (R(X).obj (op V)))
      ((Q).map (forms.map u)) :=
  (fibreAtOne.map_commSq ⟨rawPB_pair f U V u h⟩).vert_comp ⟨chartComparison.hom.naturality u⟩

end ChartCompatibility

end Masullo.Complete.SpecialFibreNaturality
