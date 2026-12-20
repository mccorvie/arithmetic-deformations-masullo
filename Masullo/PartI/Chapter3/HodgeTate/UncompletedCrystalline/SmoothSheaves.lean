module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.EtaleCharts
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SmoothSite
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SmoothSheaves_Imports

/-! # Étale descent on smooth schemes

Restriction commutes with sheafification by continuity and cocontinuity.
To restrict injective sheaves, lift coefficients and check injectivity on
presheaves, where pointwise left Kan extension is exact. Sections on the
small site are computed at its terminal object.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.SmoothSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "resZ" => ModuleCat.restrictScalars (algebraMap ℤ Habiro)
local notation "J" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.etaleTopology)
local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "R(" Y ")" => (Descent.chartRings Y ⋙ Sp)

private def ff : smoothSpec.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := Descent.smoothSchemes.ι)
    (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)

private theorem full : smoothSpec.Full := ff.full
private theorem faithful : smoothSpec.Faithful := ff.faithful

attribute [local instance] full faithful dense continuous cocontinuous

private theorem sheafify : HasSheafify J ModH :=
  (AffineRestriction.sheaf_category (R := Habiro) J smoothSpec).1

attribute [local instance] sheafify

variable (Y : SmSch)

local notation "i" => (Scheme.AffineEtale.Spec Y.obj)

private theorem spec_cocontinuous :
    (i).IsCocontinuous Et(Y) Y.obj.smallEtaleTopology := by
  rw [Scheme.AffineEtale.topology, ← Functor.restrictedTopology_eq_inducedTopology]
  infer_instance

private theorem test {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z) :
    Et(Y).W (Functor.whiskerLeft R(Y) f) ↔
      IsIso (Functor.whiskerLeft R(Y) ((presheafToSheaf J ModH).map f).hom) := by
  let P := i ⋙ forget Y
  have : P.IsContinuous Et(Y) J :=
    Functor.isContinuous_comp _ _ _ Y.obj.smallEtaleTopology _
  have := spec_cocontinuous Y
  have : P.IsCocontinuous Et(Y) J :=
    isCocontinuous_comp _ _ _ Y.obj.smallEtaleTopology
  have (F : Y.obj.AffineEtaleᵒᵖ ⥤ ModH) : P.op.HasPointwiseRightKanExtension F := by
    intro j
    have : HasLimitsOfShape (StructuredArrow j P.op) ModH :=
      hasLimitsOfShape_of_essentiallySmall.{0} _ _
    infer_instance
  let e := P.pushforwardContinuousSheafificationCompatibility ModH Et(Y) J
  rw [GrothendieckTopology.W_iff]
  exact (NatIso.isIso_map_iff e f).trans
    (isIso_iff_of_reflects_iso _ (sheafToPresheaf Et(Y) ModH)).symm

private theorem detect {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z) :
    (J).W f ↔ ∀ Y : SmSch, Et(Y).W (Functor.whiskerLeft R(Y) f) := by
  rw [GrothendieckTopology.W_iff]
  constructor
  · intro h Y
    apply (test Y f).mpr
    infer_instance
  · intro h
    apply Functor.IsCoverDense.iso_of_restrict_iso (G := smoothSpec)
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro A
    let Y := smoothSpec.obj A.unop
    let U : Y.obj.AffineEtale := @Scheme.AffineEtale.mk _ _ (𝟙 (Spec A.unop.unop.obj))
      (inferInstanceAs (Etale (𝟙 (Spec A.unop.unop.obj))))
    have := (test Y f).mp (h Y)
    exact NatIso.isIso_app_of_isIso
      (Functor.whiskerLeft R(Y) ((presheafToSheaf J ModH).map f).hom) (op U)

private theorem injective {I : Sheaf J ModH} (hi : Injective I) :
    ∃ h : Presheaf.IsSheaf Et(Y) (R(Y) ⋙ I.obj), Injective (⟨_, h⟩ : Sheaf Et(Y) ModH) := by
  let V := (forget Y).sheafPushforwardContinuous ModH Y.obj.smallEtaleTopology J
  let U := (i).sheafPushforwardContinuous ModH Et(Y) Y.obj.smallEtaleTopology
  refine ⟨(U.obj (V.obj I)).property, U.injective_obj_of_injective (X := V.obj I) ?_⟩
  apply (sheafToPresheaf Y.obj.smallEtaleTopology ModH).injective_of_map_injective
  let G := ModuleCat.uliftFunctor.{1,0} Habiro
  apply ((Functor.whiskeringRight _ _ _).obj G).injective_of_map_injective
  have h := AffineRestriction.dense_local smoothSpec J G I hi
  exact AffineRestriction.restrict_injective (forget Y).op (exactIndex Y) _ h.injective_full

private theorem affine {I : Sheaf J ModH} (hi : Injective I) :
    AffineRestriction.LocalTerm Sp (I.obj ⋙ resZ ⋙ liftModules) := by
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0}
    (algebraMap ℤ Habiro) Scholze.RelativeSheafBridge.flat_habiro
  have : (resZ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (ModuleCat.extendRestrictScalarsAdj _)
  have h := AffineRestriction.dense_local smoothSpec J
    (resZ ⋙ ModuleCat.uliftFunctor.{1,0} ℤ) I hi
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{1} ℤ)).obj
    (opOpEquivalence smoothRings.FullSubcategory).inverse
  refine ⟨fun P => ?_, W.injective_obj_of_injective h.injective⟩
  exact ((Functor.FullyFaithful.ofFullyFaithful W).map_bijective _ _).comp (h.restrict P)

private theorem sections (I : Sheaf J ModH) :
    Nonempty (IsLimit (ChartResolution.charts Y I.obj)) := by
  let H := ((forget Y).sheafPushforwardContinuous ModH Y.obj.smallEtaleTopology J).obj I
  let T : Y.obj.Etale := Scheme.Etale.mk (𝟙 Y.obj)
  let p (U : Y.obj.Etale) : U ⟶ T :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _)
  have uniq (U : Y.obj.Etale) (u : U ⟶ T) : u = p U :=
    MorphismProperty.Over.Hom.ext ((Category.comp_id u.left).symm.trans
      (MorphismProperty.Over.w u))
  let c : Cone H.obj :=
    { pt := H.obj.obj (op T)
      π :=
        { app U := H.obj.map (p U.unop).op
          naturality U V u := by
            exact (Category.id_comp _).trans
              ((congrArg (fun f => H.obj.map (Quiver.Hom.op f))
                (uniq _ (u.unop ≫ p _)).symm).trans (H.obj.map_comp _ _)) } }
  have d (A : ModH) : Function.Bijective
      (Functor.whiskerLeft (i).op : ((Functor.const _).obj A ⟶ H.obj) → _) :=
    Functor.whiskerLeft_obj_map_bijective_of_isCoverDense Y.obj.smallEtaleTopology i
      _ H.obj H.property
  let ext (s : Cone (R(Y) ⋙ I.obj)) :=
    ((d s.pt).surjective s.π).choose
  have he (s : Cone (R(Y) ⋙ I.obj)) : Functor.whiskerLeft (i).op (ext s) = s.π :=
    ((d s.pt).surjective s.π).choose_spec
  refine ⟨IsLimit.mk (fun s => (ext s).app (op T)) ?_ ?_⟩
  · intro s U
    have h := (ext s).naturality (p ((i).obj U.unop)).op
    exact h.symm.trans ((Category.id_comp _).trans (NatTrans.congr_app (he s) U))
  · intro s m hm
    have hh : (Functor.const _).map m ≫ c.π = ext s := by
      apply (d s.pt).injective
      rw [he]
      exact NatTrans.ext (funext hm)
    have h := NatTrans.congr_app hh (op T)
    change m ≫ H.obj.map (p T).op = _ at h
    rw [← uniq T (𝟙 _), op_id, H.obj.map_id] at h
    exact (Category.comp_id m).symm.trans h

/-- The restricted étale topology fulfils the ordinary sheaf hypotheses
for the simultaneous construction and the descent test. -/
public theorem site :
    HasSheafify J ModH ∧ EnoughInjectives (Sheaf J ModH) ∧ ChartResolution.Site J := by
  exact ⟨sheafify, (AffineRestriction.sheaf_category (R := Habiro) J smoothSpec).2,
    ⟨detect, fun _ hi Y => injective Y hi, fun I _ Y => sections Y I, fun _ hi => affine hi⟩⟩

end Masullo.Complete.UncompletedCrystalline.SmoothSite
