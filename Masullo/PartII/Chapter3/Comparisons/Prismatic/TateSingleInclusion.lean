module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSingleModel

/-!
# Augmentation of a sheaf in degree one

Complete II.3.8.1.2, p. 207. The image of a single object in the
shifted model is represented by the ordinary augmentation.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite HodgeTateChart TateTwist

attribute [local instance] HasDerivedCategory.standard

local notation "c" => ComplexShape.up ℤ
local notation "mc" T:arg => Functor.mapHomologicalComplex T (ComplexShape.up ℤ)
local notation "qd" C:arg => HomotopyCategory.quotient C (ComplexShape.up ℤ)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {L : C ⥤ D} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {U : D ⥤ C} [U.Additive] [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)

local notation "r" => Functor.rightDerivedFunctor U
local notation "l" => Functor.mapDerivedCategory L
local notation "s" => (-1 : ℤ)
local notation "d" => SingleFunctors.shiftIso (singleFunctors D) (-1) 1 0 (neg_add_cancel 1)
local notation "d₀" => SingleFunctors.shiftIso (CochainComplex.singleFunctors D)
  (-1) 1 0 (neg_add_cancel 1)

variable (F : D) (I : InjectiveResolution F)

/-- The inclusion in degree one on the shifted resolution. -/
@[expose] def shiftedInclusion :
    (CochainComplex.singleFunctor D 1).obj F ⟶ I.cochainComplex⟦s⟧ :=
  (d₀).inv.app F ≫ I.ι'⟦s⟧'

theorem shiftedInclusion_f :
    (shiftedInclusion F I).f 1 =
      (HomologicalComplex.singleObjXSelf c 1 F).hom ≫ I.ι.f 0 ≫
        (I.cochainComplexXIso 0 0 rfl).inv := by
  have e : ((d₀).inv.app F).f 1 =
      (HomologicalComplex.singleObjXSelf c 1 F).hom ≫
        (HomologicalComplex.singleObjXSelf c 0 F).inv := by
    change 𝟙 _ = 𝟙 F ≫ 𝟙 F
    rw [Category.id_comp]
  rw [shiftedInclusion, HomologicalComplex.comp_f, e]
  erw [show (I.ι'⟦s⟧').f 1 = I.ι'.f 0 from rfl, I.ι'_f_zero, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- The induced inclusion into the shifted underlying complex. -/
@[expose] def augmented (T : D ⥤ C) [T.Additive] :
    (CochainComplex.singleFunctor C 1).obj (T.obj F) ⟶
      ((mc T).obj I.cochainComplex)⟦s⟧ :=
  (T.mapCochainComplexSingleFunctor 1).inv.app F ≫ (mc T).map (shiftedInclusion F I) ≫
    ((mc T).commShiftIso s).hom.app I.cochainComplex

theorem augmented_f (T : D ⥤ C) [T.Additive] :
    (augmented F I T).f 1 = (HomologicalComplex.singleObjXSelf c 1 (T.obj F)).hom ≫
      T.map (I.ι.f 0) ≫ T.map (I.cochainComplexXIso 0 0 rfl).inv := by
  have e : (((mc T).commShiftIso s).hom.app I.cochainComplex).f 1 =
      𝟙 (T.obj (I.cochainComplex.X 0)) := rfl
  erw [augmented, HomologicalComplex.comp_f, HomologicalComplex.comp_f, e,
    Category.comp_id, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, shiftedInclusion_f,
    Category.assoc, ← T.map_comp, Iso.inv_hom_id_assoc, T.map_comp]

private theorem single_counit :
    (mc L).map ((U.mapCochainComplexSingleFunctor 1).inv.app F) ≫
        (a.mapHomologicalComplex c).counit.app ((CochainComplex.singleFunctor D 1).obj F) =
      (L.mapCochainComplexSingleFunctor 1).hom.app (U.obj F) ≫
        (CochainComplex.singleFunctor D 1).map (a.counit.app F) := by
  apply (cancel_epi ((L.mapCochainComplexSingleFunctor 1).inv.app (U.obj F))).mp
  rw [Iso.inv_hom_id_app_assoc]
  apply HomologicalComplex.from_single_hom_ext
  have e : (CochainComplex.singleFunctor D 1).map (a.counit.app F) =
      (HomologicalComplex.single D c 1).map (a.counit.app F) := rfl
  simp [Functor.mapCochainComplexSingleFunctor, e, HomologicalComplex.single_map_f_self]
  exact a.counit.naturality (HomologicalComplex.singleObjXSelf c 1 F).inv

private theorem comm_shift_counit (J : CochainComplex D ℤ) :
    (mc L).map (((mc U).commShiftIso s).hom.app J) ≫
      ((mc L).commShiftIso s).hom.app ((mc U).obj J) ≫
      ((a.mapHomologicalComplex c).counit.app J)⟦s⟧' =
    (a.mapHomologicalComplex c).counit.app (J⟦s⟧) := by
  ext n
  change L.map (𝟙 (U.obj (J.X (n + s)))) ≫ 𝟙 _ ≫ a.counit.app (J.X (n + s)) =
    a.counit.app (J.X (n + s))
  rw [L.map_id, Category.id_comp, Category.id_comp]

private theorem augmented_counit :
    (mc L).map (augmented F I U) ≫
      ((mc L).commShiftIso s).hom.app ((mc U).obj I.cochainComplex) ≫
      ((a.mapHomologicalComplex c).counit.app I.cochainComplex)⟦s⟧' =
    (L.mapCochainComplexSingleFunctor 1).hom.app (U.obj F) ≫
      (CochainComplex.singleFunctor D 1).map (a.counit.app F) ≫ shiftedInclusion F I := by
  have h := (a.mapHomologicalComplex c).counit.naturality (shiftedInclusion F I)
  dsimp only [Functor.id_map, Functor.comp_map] at h
  erw [augmented, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    comm_shift_counit a, h, reassoc_of% (single_counit a F)]

/-- A sheaf as its injective resolution. -/
@[expose] def singleResolution : (singleFunctor D 0).obj F ≅ Q.obj I.cochainComplex :=
  (singleFunctorIsoCompQ D 0).app F ≪≫ asIso (Q.map I.ι')

private theorem resolution_shift :
    (d).inv.app F ≫ (singleResolution F I).hom⟦s⟧' =
      Q.map (shiftedInclusion F I) ≫ (Q.commShiftIso s).hom.app I.cochainComplex := by
  have h : (d).inv.app F = Q.map ((d₀).inv.app F) ≫
      (Q.commShiftIso s).hom.app ((CochainComplex.singleFunctor D 0).obj F) := by
    simp only [singleFunctors, SingleFunctors.postcomp_shiftIso_inv_app]
  have e := (Q.commShiftIso s).hom.naturality I.ι'
  dsimp only [Functor.comp_map] at e
  have t : (singleResolution F I).hom = Q.map I.ι' := Category.id_comp _
  rw [h, t, shiftedInclusion, Q.map_comp, Category.assoc, Category.assoc, e]

private theorem single_map_counit :
    (L.mapDerivedCategorySingleFunctor 1).hom.app (U.obj F) ≫
        (singleFunctor D 1).map (a.counit.app F) =
      L.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 1).obj (U.obj F)) ≫
        Q.map ((L.mapCochainComplexSingleFunctor 1).hom.app (U.obj F) ≫
          (CochainComplex.singleFunctor D 1).map (a.counit.app F)) := by
  erw [Functor.mapDerivedCategorySingleFunctor_hom_app, singleFunctorIsoCompQ_hom_app,
    singleFunctorIsoCompQ_inv_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id, Q.map_comp, Category.assoc]
  rfl

/-- The signed comparison applied to the single-object unit is the map of
complexes induced by the original augmentation. -/
theorem singleUnit_model [I.cochainComplex.IsKInjective] :
    singleUnit 1 a F ≫ (shiftedModel I.cochainComplex (singleResolution F I) U).hom =
      Q.map (augmented F I U) := by
  let e := shiftedModel I.cochainComplex (singleResolution F I) U
  have hm := shifted_counit a I.cochainComplex (singleResolution F I)
  have hn := L.mapDerivedCategoryFactors.hom.naturality (augmented F I U)
  dsimp only [Functor.comp_map] at hn
  apply (cancel_mono e.inv).mp
  erw [Category.assoc, e.hom_inv_id, Category.comp_id]
  apply ((derivedReflection a).homEquiv _ _).symm.injective
  erw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, singleUnit_transpose]
  apply (cancel_mono ((d).inv.app F ≫ (singleResolution F I).hom⟦s⟧')).mp
  erw [single_map_counit, L.mapDerivedCategory.map_comp,
    Category.assoc ((l).map _ ≫ (l).map e.inv), Category.assoc ((l).map (Q.map _)), hm,
    reassoc_of% hn, resolution_shift, ShiftedHom.map]
  rw [Category.assoc, ← Q.map_comp_assoc, ← Q.map_comp_assoc]
  erw [augmented_counit a F I, Category.assoc _ _ (shiftedInclusion F I)]
  rfl

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
