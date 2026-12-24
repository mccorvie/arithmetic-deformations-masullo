module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_BarDescent
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsSheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_SmoothForms_Imports

/-! # Resolving absolute forms on the smooth site

Extend the affine rule by right Kan extension and sheafification. Restriction
to every small étale basis commutes with sheafification. The forms on that
basis are already a sheaf and are acyclic at each affine chart. Consequently
an injective resolution on the smooth site resolves the original rule
objectwise on smooth affines.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.SmoothForms

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Descent HomologicalComplex AlgebraicTopology
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open SmoothSite

local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "A" => smoothRings.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "M" => (ModuleCat ℤ : Type 1)
local notation "N" => CochainComplex M ℕ
local notation "upN" => ComplexShape.up ℕ
local notation "J" => (Functor.restrictedTopology smoothSchemes.ι Scheme.etaleTopology)
local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "R(" Y ")" => (chartRings Y ⋙ Sp)

private def ff : smoothSpec.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := smoothSchemes.ι)
    (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)

private theorem full : smoothSpec.Full := ff.full
private theorem faithful : smoothSpec.Faithful := ff.faithful

attribute [local instance] full faithful dense continuous cocontinuous

private theorem sheafify : HasSheafify J M :=
  (AffineRestriction.sheaf_category (R := ℤ) J smoothSpec).1

attribute [local instance] sheafify

section Charts

variable (Y : SmSch)
local notation "i" => (Scheme.AffineEtale.Spec Y.obj)
local notation "P" => (i ⋙ SmoothSite.forget Y)

private theorem chart_continuous : (P).IsContinuous Et(Y) J :=
  Functor.isContinuous_comp _ _ _ Y.obj.smallEtaleTopology _

private theorem chart_cocontinuous : (P).IsCocontinuous Et(Y) J := by
  have : (i).IsCocontinuous Et(Y) Y.obj.smallEtaleTopology := by
    rw [Scheme.AffineEtale.topology, ← Functor.restrictedTopology_eq_inducedTopology]
    infer_instance
  exact isCocontinuous_comp _ _ _ Y.obj.smallEtaleTopology

private theorem rightKan (F : Y.obj.AffineEtaleᵒᵖ ⥤ M) :
    (P).op.HasPointwiseRightKanExtension F := by
  intro j
  have : HasLimitsOfShape (StructuredArrow j (P).op) M :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  infer_instance

attribute [local instance] chart_continuous chart_cocontinuous rightKan

private theorem chart_unit (E : SmSchᵒᵖ ⥤ M) (h : Presheaf.IsSheaf Et(Y) (R(Y) ⋙ E)) :
    IsIso (Functor.whiskerLeft R(Y) (toSheafify J E)) := by
  change IsIso (Functor.whiskerLeft (P).op (toSheafify J E))
  have : IsIso (toSheafify Et(Y) ((P).op ⋙ E)) := isIso_toSheafify _ h
  rw [← (P).toSheafify_pullbackSheafificationCompatibility M Et(Y) J E]
  exact IsIso.comp_isIso' this ((sheafToPresheaf Et(Y) M).map_isIso
    (((P).pushforwardContinuousSheafificationCompatibility M Et(Y) J).hom.app E))

local notation "V" => Functor.sheafPushforwardContinuous P M Et(Y) J

-- On the full small site, left Kan extension of presheaves is exact
-- by SmoothSite.exactIndex. Lift the coefficients to form these colimits,
-- then pass to the equivalent affine basis.
private theorem chart_injective : (V).PreservesInjectiveObjects := by
  constructor
  intro I hi
  let W := (SmoothSite.forget Y).sheafPushforwardContinuous M Y.obj.smallEtaleTopology J
  let U := (i).sheafPushforwardContinuous M Et(Y) Y.obj.smallEtaleTopology
  apply U.injective_obj_of_injective (X := W.obj I)
  apply (sheafToPresheaf Y.obj.smallEtaleTopology M).injective_of_map_injective
  let G := ModuleCat.uliftFunctor.{1,0} ℤ
  apply ((Functor.whiskeringRight _ _ _).obj G).injective_of_map_injective
  have h := AffineRestriction.dense_local smoothSpec J G I hi
  exact AffineRestriction.restrict_injective (SmoothSite.forget Y).op (exactIndex Y) _ h.injective_full

private theorem chart_additive : (V).Additive := ⟨by intros; rfl⟩

attribute [local instance] chart_additive

-- Restriction preserves limits on presheaves, and cocontinuity
-- gives a right adjoint on sheaves.
private theorem chart_exact : (V).PreservesHomology := by
  have : PreservesFiniteLimits V := by
    have : PreservesFiniteLimits (V ⋙ sheafToPresheaf Et(Y) M) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J M ⋙
        (Functor.whiskeringLeft _ _ M).obj (P).op))
    exact preservesFiniteLimits_of_reflects_of_preserves V (sheafToPresheaf Et(Y) M)
  have : PreservesColimitsOfSize.{0,0} V :=
    Adjunction.leftAdjoint_preservesColimits ((P).sheafAdjunctionCocontinuous M Et(Y) J)
  have : PreservesFiniteColimits V := PreservesColimitsOfSize.preservesFiniteColimits.{0,0} _
  infer_instance

private theorem chart_injective_diagram (I : Sheaf J M) (hI : Injective I) :
    Injective (R(Y) ⋙ I.obj) := by
  have := chart_injective Y
  exact (sheafificationAdjunction Et(Y) M).map_injective _ ((V).injective_obj_of_injective hI)

end Charts

private theorem localTerm (I : Sheaf J M) (hi : Injective I) :
    AffineRestriction.LocalTerm Sp (I.obj ⋙ liftModules) := by
  have h := AffineRestriction.dense_local smoothSpec J (ModuleCat.uliftFunctor.{1,0} ℤ) I hi
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{1} ℤ)).obj
    (opOpEquivalence A).inverse
  refine ⟨fun P => ?_, W.injective_obj_of_injective h.injective⟩
  exact ((Functor.FullyFaithful.ofFullyFaithful W).map_bijective _ _).comp (h.restrict P)

section Forms

-- Use the identity chart at every smooth affine, in particular when
-- checking that sheafification leaves each value unchanged.
private def idChart (a : A) : (smoothSpec.obj (op a)).obj.AffineEtale :=
  @Scheme.AffineEtale.mk _ _ (𝟙 (Spec a.obj)) (inferInstanceAs (Etale (𝟙 (Spec a.obj))))

private theorem extension (F : A ⥤ M) : ∃ E : SmSchᵒᵖ ⥤ M, Nonempty (F ≅ Sp ⋙ E) := by
  let L := Sp
  have : L.Full := ff.rightOp.full
  have : L.Faithful := ff.rightOp.faithful
  have (X : SmSchᵒᵖ) : HasLimitsOfShape (StructuredArrow X L) M :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  have : L.HasPointwiseRightKanExtension F := fun _ => inferInstance
  let c := L.pointwiseRightKanExtensionCounit F
  have : IsIso c := (L.pointwiseRightKanExtensionIsPointwiseRightKanExtension F).isIso_hom
  exact ⟨_, ⟨(asIso c).symm⟩⟩

private theorem smoothForms (q : ℕ) :
    ∃ S : Sheaf J M, Nonempty ((termDiagrams deRham).X q ≅ Sp ⋙ S.obj) := by
  obtain ⟨E, ⟨e⟩⟩ := extension ((termDiagrams deRham).X q)
  have hu (Y : SmSch) : IsIso (Functor.whiskerLeft R(Y) (toSheafify J E)) := by
    apply chart_unit Y E
    exact (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (chartRings Y) e)).mp
      (chartForms_isSheaf Y q)
  let f := Functor.whiskerLeft Sp (toSheafify J E)
  have : IsIso f := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro a
    exact NatIso.isIso_app_of_isIso
      (Functor.whiskerLeft R(smoothSpec.obj (op a)) (toSheafify J E)) (op (idChart a))
  exact ⟨(presheafToSheaf J M).obj E, ⟨e ≪≫ asIso f⟩⟩

end Forms

section Acyclic

-- Evaluate an exact restriction of an injective resolution. The
-- degree-zero calculation uses only left exactness of evaluation.
private theorem evaluate {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    [HasInjectiveResolutions E] (V : D ⥤ E) [V.Additive] [V.PreservesHomology]
    [V.PreservesInjectiveObjects] (G : E ⥤ M) [G.Additive] [PreservesFiniteLimits G]
    {S : D} (I : InjectiveResolution S)
    (h : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj (V.obj S))) :
    QuasiIso (((V ⋙ G).mapHomologicalComplex upN).map I.ι) := by
  let R := V.mapInjectiveResolution I
  let L := G.mapHomologicalComplex upN
  let e := (singleMapHomologicalComplex G upN 0).inv.app (V.obj S)
  let φ := e ≫ L.map R.ι
  have hφ : QuasiIso φ := by
    rw [quasiIso_iff]
    rintro (_ | n)
    · let K := (CochainComplex.single₀ M).obj (G.obj (V.obj S))
      have hK : IsIso (K.iCycles 0) :=
        K.isIso_iCycles 0 1 (by simp) (single_obj_d _ _ _ _ _)
      have h₀ : φ.f 0 = G.map (R.ι.f 0) := by
        simp only [φ, e, L, comp_f, singleMapHomologicalComplex_inv_app_self,
          CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
          Functor.mapHomologicalComplex_map_f]
        erw [G.map_id, Category.id_comp]
      have he : cyclesMap φ 0 = K.iCycles 0 ≫ R.toRightDerivedZero' G := by
        rw [← cancel_mono ((L.obj R.cocomplex).iCycles 0),
          cyclesMap_i, Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles, h₀]
        rfl
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have : IsIso (K.homologyπ 0 ≫ homologyMap φ 0) := by
        rw [homologyπ_naturality, he]
        infer_instance
      exact IsIso.of_isIso_comp_left (K.homologyπ 0) _
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n),
        exactAt_iff_isZero_homology]
      exact (h (n + 1) (Nat.succ_pos _)).of_iso (R.isoRightDerivedObj G (n + 1)).symm
  have h' : QuasiIso (L.map R.ι) := (quasiIso_iff_comp_left e _).mp hφ
  let b := (singleMapHomologicalComplex V upN 0).inv.app S
  let g := (V.mapHomologicalComplex upN).map I.ι
  change QuasiIso (L.map (b ≫ g)) at h'
  rw [L.map_comp, quasiIso_iff_comp_left] at h'
  exact h'

local notation "basis(" Y ")" => Scheme.AffineEtale.sheafEquiv (ObjectProperty.FullSubcategory.obj Y) M
local notation "evalAt(" Y "," U ")" => (sheafToPresheaf Et(Y) M ⋙ Functor.obj (evaluation _ M) U)

attribute [local instance] chart_continuous chart_additive chart_injective chart_exact

private theorem evaluated_resolution (Y : SmSch) (U : Y.obj.AffineEtaleᵒᵖ) (q : ℕ)
    {S : Sheaf J M} (I : InjectiveResolution S)
    (e : (termDiagrams deRham).X q ≅ Sp ⋙ S.obj)
    (h : ∀ n : ℕ, 0 < n → IsZero (((evalAt(Y,U)).rightDerived n).obj
      ((basis(Y)).inverse.obj (etaleFormsSheaf Y q)))) :
    let T := sheafToPresheaf J M ⋙ (evaluation _ M).obj (R(Y).obj U)
    QuasiIso ((T.mapHomologicalComplex upN).map I.ι) := by
  let P := Scheme.AffineEtale.Spec Y.obj ⋙ SmoothSite.forget Y
  let V := P.sheafPushforwardContinuous M Et(Y) J
  let G := evalAt(Y,U)
  let W := sheafToPresheaf Et(Y) M
  let j : V.obj S ≅ (basis(Y)).inverse.obj (etaleFormsSheaf Y q) :=
    W.preimageIso ((Functor.isoWhiskerLeft (chartRings Y) e.symm) ≪≫ (etaleFormsSheafIso Y q).symm)
  exact evaluate V G I (fun n hn => (h n hn).of_iso ((G.rightDerived n).mapIso j))

private theorem resolve (q : ℕ) (S : Sheaf J M)
    (e : (termDiagrams deRham).X q ≅ Sp ⋙ S.obj) (I : InjectiveResolution S)
    (h : ∀ (Y : SmSch) (U : Y.obj.AffineEtaleᵒᵖ) (n : ℕ), 0 < n →
      IsZero (((evalAt(Y,U)).rightDerived n).obj ((basis(Y)).inverse.obj (etaleFormsSheaf Y q)))) :
    let F := (CochainComplex.single₀ _).obj ((termDiagrams deRham).X q)
    let K := ((sheafToPresheaf J M).mapHomologicalComplex upN).obj I.cocomplex
    ∃ t : F.asFunctor ⟶ Sp ⋙ K.asFunctor, ∀ a, QuasiIso (t.app a) := by
  let V := sheafToPresheaf J M ⋙ (Functor.whiskeringLeft _ _ M).obj Sp
  let g := (V.mapHomologicalComplex upN).map I.ι
  have hg : QuasiIso g := by
    rw [quasiIso_iff_evaluation]
    intro a
    exact evaluated_resolution (smoothSpec.obj (op a)) (op (idChart a)) q I e (h _ _)
  let b := (CochainComplex.single₀ _).mapIso e ≪≫
    ((singleMapHomologicalComplex V upN 0).app S).symm
  have ht : QuasiIso (b.hom ≫ g) := by infer_instance
  exact ⟨complexOfFunctorsToFunctorToComplex.map (b.hom ≫ g),
    (quasiIso_iff_evaluation _).mp ht⟩

section Sections

variable (Y : SmSch) (u : (Functor.const Y.obj.AffineEtaleᵒᵖ).obj PUnit ⟶
  chartRings Y ⋙ (AffineRestriction.points smoothSpec).obj Y)

-- Extend each cone uniquely across the dense basis. Its value at the
-- identity chart of the full small site is the desired lift.
private theorem sections
    (hu : ∀ U : Y.obj.AffineEtale, u.app (op U) PUnit.unit = ObjectProperty.homMk U.hom)
    (I : Sheaf J M) :
    Nonempty (IsLimit (BarDescent.cone smoothSpec (chartRings Y) u I.obj)) := by
  let H := ((SmoothSite.forget Y).sheafPushforwardContinuous M Y.obj.smallEtaleTopology J).obj I
  let i := Scheme.AffineEtale.Spec Y.obj
  let T : Y.obj.Etale := Scheme.Etale.mk (𝟙 Y.obj)
  let p (U : Y.obj.Etale) : U ⟶ T :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _)
  have uniq (U : Y.obj.Etale) (f : U ⟶ T) : f = p U :=
    MorphismProperty.Over.Hom.ext ((Category.comp_id f.left).symm.trans
      (MorphismProperty.Over.w f))
  let c : Cone H.obj :=
    { pt := H.obj.obj (op T)
      π :=
        { app U := H.obj.map (p U.unop).op
          naturality U V f := by
            exact (Category.id_comp _).trans
              ((congrArg (fun g => H.obj.map (Quiver.Hom.op g))
                (uniq _ (f.unop ≫ p _)).symm).trans (H.obj.map_comp _ _)) } }
  have hp (U : Y.obj.AffineEtaleᵒᵖ) :
      (BarDescent.cone smoothSpec (chartRings Y) u I.obj).π.app U =
        H.obj.map (p (i.obj U.unop)).op :=
    congrArg (fun g => I.obj.map (Quiver.Hom.op g)) (hu U.unop)
  have d (X : M) : Function.Bijective
      (Functor.whiskerLeft i.op : ((Functor.const _).obj X ⟶ H.obj) → _) :=
    Functor.whiskerLeft_obj_map_bijective_of_isCoverDense Y.obj.smallEtaleTopology i
      _ H.obj H.property
  let ext (s : Cone (R(Y) ⋙ I.obj)) := ((d s.pt).surjective s.π).choose
  have he (s : Cone (R(Y) ⋙ I.obj)) : Functor.whiskerLeft i.op (ext s) = s.π :=
    ((d s.pt).surjective s.π).choose_spec
  refine ⟨IsLimit.mk (fun s => (ext s).app (op T)) ?_ ?_⟩
  · intro s U
    rw [hp]
    have h := (ext s).naturality (p (i.obj U.unop)).op
    exact h.symm.trans ((Category.id_comp _).trans (NatTrans.congr_app (he s) U))
  · intro s m hm
    have hh : (Functor.const _).map m ≫ c.π = ext s := by
      apply (d s.pt).injective
      rw [he]
      exact NatTrans.ext (funext fun U =>
        (congrArg (m ≫ ·) (hp U).symm).trans (hm U))
    have h := NatTrans.congr_app hh (op T)
    change m ≫ H.obj.map (p T).op = _ at h
    rw [← uniq T (𝟙 _), op_id, H.obj.map_id] at h
    exact (Category.comp_id m).symm.trans h

end Sections

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. For one degree of the
complex of forms, affine acyclicity and the contraction over representable
points imply descent along the structure maps of the affine étale charts. -/
public theorem compare (Y : SmSch) (q : ℕ)
    (u : (Functor.const Y.obj.AffineEtaleᵒᵖ).obj PUnit ⟶
      chartRings Y ⋙ (AffineRestriction.points smoothSpec).obj Y)
    (hu : ∀ U : Y.obj.AffineEtale, u.app (op U) PUnit.unit = ObjectProperty.homMk U.hom)
    (h : ∀ (X : SmSch) (U : X.obj.AffineEtaleᵒᵖ) (n : ℕ), 0 < n →
      IsZero (((evalAt(X,U)).rightDerived n).obj ((basis(X)).inverse.obj (etaleFormsSheaf X q))))
    (ha : ∀ (I : SmSchᵒᵖ ⥤ N) a n, QuasiIso ((BarDescent.family smoothSpec I).edge
      ((Sp).obj a) n)) :
    QuasiIso ((alternatingCofaceMapComplex _).map (pointCochainsRestrict (chartRings Y)
      ((AffineRestriction.points smoothSpec).obj Y) ((termDiagrams deRham).X q)) ≫
      (pointComplexPullback u).app (chartRings Y ⋙ (termDiagrams deRham).X q)) := by
  have : EnoughInjectives (Sheaf J M) := (AffineRestriction.sheaf_category (R := ℤ) J smoothSpec).2
  obtain ⟨S, ⟨e⟩⟩ := smoothForms q
  let I := injectiveResolution S
  let F := (CochainComplex.single₀ _).obj ((termDiagrams deRham).X q)
  let K := ((sheafToPresheaf J M).mapHomologicalComplex upN).obj I.cocomplex
  obtain ⟨t, ht⟩ := resolve q S e I h
  refine BarDescent.compare smoothSpec K.asFunctor (chartRings Y) u ff.rightOp
    F.asFunctor ?_ t ht (fun n => localTerm _ (I.injective n)) (ha _)
    (fun n => chart_injective_diagram Y _ (I.injective n))
    (fun n => sections Y u hu (I.cocomplex.X n))
  intro n hn a
  exact ((evaluation _ M).obj a).map_isZero (isZero_single_obj_X upN 0
    ((termDiagrams deRham).X q) n hn)

end Acyclic

end Masullo.Complete.UncompletedCrystalline.SmoothForms
