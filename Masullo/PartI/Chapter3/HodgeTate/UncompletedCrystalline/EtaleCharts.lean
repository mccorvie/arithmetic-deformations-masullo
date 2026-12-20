module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.AffineRestriction
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.EtaleCharts_Imports

/-! # From sheaves on the smooth site to étale cones

Resolve once on the smooth site. Test both the lower bound and the map to
the resolution on the affine étale charts of each scheme. The hypotheses
on the site concern sheaves of modules in a single degree.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.ChartResolution

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "CxH" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "resZ" => ModuleCat.restrictScalars (algebraMap ℤ Habiro)
local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "R(" Y ")" => (Descent.chartRings Y ⋙ Sp)

private theorem chartLimits (Y : SmSch) : HasLimitsOfShape Y.obj.AffineEtaleᵒᵖ ModH :=
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

attribute [local instance] chartLimits

section

variable (Y : SmSch) {V : Type 1} [Category.{0} V]

/-- The cone given by pullback to affine étale charts. -/
@[expose] public def charts (E : SmSchᵒᵖ ⥤ V) : Cone (R(Y) ⋙ E) where
  pt := E.obj (op Y)
  π :=
    { app U := E.map (chartMap Y U.unop).op
      naturality := by
        intro U W f
        have h : (chartMap Y U.unop).op ≫ R(Y).map f = (chartMap Y W.unop).op := by
          apply Quiver.Hom.unop_inj
          apply ObjectProperty.hom_ext
          exact f.unop.w
        exact (Category.id_comp _).trans ((congrArg E.map h.symm).trans (E.map_comp _ _)) }

end

/-- Ordinary sheaf conditions for the smooth site. Local equivalences can
be tested on small sites. Injectives restrict to injectives on each one,
their sections are computed on charts, and they are determined by their
restriction to smooth affines after forgetting and lifting coefficients. -/
public structure Site (J : GrothendieckTopology SmSch) : Prop where
  detect : ∀ {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z),
    J.W f ↔ ∀ Y : SmSch, Et(Y).W (Functor.whiskerLeft R(Y) f)
  restrict : ∀ (I : Sheaf J ModH), Injective I → ∀ Y : SmSch,
    ∃ h : Presheaf.IsSheaf Et(Y) (R(Y) ⋙ I.obj), Injective (⟨_, h⟩ : Sheaf Et(Y) ModH)
  sections : ∀ (I : Sheaf J ModH), Injective I → ∀ Y : SmSch, Nonempty (IsLimit (charts Y I.obj))
  affine : ∀ (I : Sheaf J ModH), Injective I →
    AffineRestriction.LocalTerm Sp (I.obj ⋙ resZ ⋙ liftModules)

variable {J : GrothendieckTopology SmSch}

private def restricted {E : SmSchᵒᵖ ⥤ CxH} (s : Site J)
    (M : HyperModel J E) (Y : SmSch) : HyperModel Et(Y) (R(Y) ⋙ E) where
  val := R(Y) ⋙ M.val
  isSheaf n := (s.restrict ⟨_, M.isSheaf n⟩ (M.injective n) Y).choose
  injective n := (s.restrict ⟨_, M.isSheaf n⟩ (M.injective n) Y).choose_spec
  bounded := by
    obtain ⟨d, hd⟩ := M.bounded
    exact ⟨d, fun n hn U => hd n hn (R(Y).obj U)⟩
  unit := Functor.whiskerLeft R(Y) M.unit
  isLocal n := (s.detect _).mp (M.isLocal n) Y

private theorem chart_iso (s : Site J) {E : SmSchᵒᵖ ⥤ CxH} (M : HyperModel J E) (Y : SmSch) :
    IsIso (limit.lift _ (charts Y M.val)) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let K := R(Y) ⋙ M.val
  let A := HomologicalComplex.eval ModH upZ n
  let e := preservesLimitIso A K
  obtain ⟨h⟩ := s.sections ⟨_, M.isSheaf n⟩ (M.injective n) Y
  let i := h.conePointUniqueUpToIso (limit.isLimit _)
  have he : A.map (limit.lift K (charts Y M.val)) ≫ e.hom = i.hom := by
    apply limit.hom_ext
    intro U
    rw [Category.assoc, preservesLimitIso_hom_π, ← A.map_comp, limit.lift_π]
    exact (h.conePointUniqueUpToIso_hom_comp (limit.isLimit _) U).symm
  change IsIso (A.map (limit.lift K _))
  rw [← isIso_comp_right_iff _ e.hom, he]
  exact i.isIso_hom

local notation "cone(" r ")" => (scalarConeFunctor r ⋙ Functor.mapHomologicalComplex (resZ) upZ ⋙
  Functor.mapHomologicalComplex liftModules upZ)

/-- The unbounded diagram is replaced, before taking the cone, by one
bounded below complex of injective sheaves on the smooth site. -/
public theorem replacement (s : Site J) [HasSheafify J ModH] [EnoughInjectives (Sheaf J ModH)]
    (E : SmSchᵒᵖ ⥤ CxH)
    (h : ∀ Y : SmSch, ∃ (M : HyperModel Et(Y) (chartRule Y))
      (b : R(Y) ⋙ E ⟶ M.val) (w : E.obj (op Y) ⟶ limit M.val),
      (∀ U, QuasiIso (b.app U)) ∧ QuasiIso w ∧
      ∀ U, w ≫ limit.π M.val (op U) = E.map (chartMap Y U).op ≫ b.app (op U))
    (r : Habiro) :
    ∃ (I : SmSchᵒᵖ ⥤ CxH) (u : E ⟶ I) (d : ℤ),
      (∀ j, QuasiIso (cone(r).map (u.app j))) ∧
      (∀ j, CochainComplex.IsStrictlyGE ((I ⋙ cone(r)).obj j) d) ∧
      ∀ n, AffineRestriction.LocalTerm Sp (I ⋙ cone(r) ⋙ HomologicalComplex.eval _ _ n) := by
  have he (n : ℤ) (hn : n < -1) : J.W (0 : homologyPresheaf E n ⟶ homologyPresheaf E n) := by
    apply (s.detect _).mpr
    intro Y
    obtain ⟨M, b, _, hb, _, _⟩ := h Y
    apply zero_local M b hb
    intro U
    let A := (Descent.chartRings Y).obj U
    have : (habiroCohomologyComplex.obj A).IsStrictlyGE (-1 : ℤ) :=
      cyclotomicCompletionComplex_isStrictlyGE
        ((totalComplex habiroData A).extend ComplexShape.embeddingUpNat) 0
    exact CochainComplex.isZero_of_isGE (habiroCohomologyComplex.obj A) (-1) n hn
  obtain ⟨I⟩ := resolve J E (-1) he
  obtain ⟨d, hd⟩ := I.bounded
  refine ⟨I.val, I.unit, d - 1, ?_, ?_, ?_⟩
  · intro j
    let Y := j.unop
    obtain ⟨M, b, w, hb, hw, hπ⟩ := h Y
    let t := limit.lift _ (charts Y E)
    have ht : t ≫ limMap b = w := by
      apply limit.hom_ext
      intro U
      rw [Category.assoc, limMap_π, limit.lift_π_assoc]
      exact (hπ U.unop).symm
    have hq := compare_sections M (restricted s I Y) b hb t (ht.symm ▸ hw)
    let a : I.val.obj j ⟶ limit (restricted s I Y).val := limit.lift _ (charts Y I.val)
    have eq : t ≫ limMap (restricted s I Y).unit = I.unit.app j ≫ a := by
      apply limit.hom_ext
      intro U
      dsimp only [a]
      erw [Category.assoc, limMap_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
      exact I.unit.naturality (chartMap Y U.unop).op
    have : IsIso a := chart_iso s I Y
    rw [eq] at hq
    have hu : QuasiIso (I.unit.app j) := (quasiIso_iff_comp_right _ a).mp hq
    have := cone_map r _ hu
    have := HomologicalComplex.quasiIso_map_of_preservesHomology
      ((scalarConeFunctor r).map (I.unit.app j)) (resZ)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology
      (((resZ).mapHomologicalComplex upZ).map ((scalarConeFunctor r).map (I.unit.app j)))
      liftModules
  · intro j
    apply (CochainComplex.isStrictlyGE_iff _ _).mpr
    intro n hn
    exact liftModules.map_isZero ((resZ).map_isZero
      ((CochainComplex.mappingCone.isZero_X_iff _ n).mpr
        ⟨hd (n+1) (by omega) j, hd n (by omega) j⟩))
  · intro n
    obtain ⟨hI, hi⟩ := scalarCone_terms I r n
    exact s.affine ⟨_, hI⟩ hi

/-- Extend the rule on smooth affines with a uniform lower bound. -/
public theorem extend_rule (ff : (Sp).FullyFaithful) :
    ∃ (P : SmSchᵒᵖ ⥤ CxH) (_ : habiroCohomologyComplex ≅ Sp ⋙ P),
      ∀ n < (-1 : ℤ), ∀ X, IsZero ((P.obj X).X n) := by
  let L := Sp
  let H := habiroCohomologyComplex
  let : L.Full := ff.full
  let : L.Faithful := ff.faithful
  have : HasLimitsOfSize.{0, 0} CxH := ⟨fun _ _ => inferInstance⟩
  have (X : SmSchᵒᵖ) : HasLimitsOfShape (StructuredArrow X L) CxH :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  have (X : SmSchᵒᵖ) : HasLimitsOfShape (StructuredArrow X L) ModH :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  have : L.HasPointwiseRightKanExtension H := fun _ => by infer_instance
  let c := L.pointwiseRightKanExtensionCounit H
  have : IsIso c := (L.pointwiseRightKanExtensionIsPointwiseRightKanExtension H).isIso_hom
  refine ⟨_, (asIso c).symm, fun n hn X => ?_⟩
  let K := StructuredArrow.proj X L ⋙ H
  let A := HomologicalComplex.eval ModH upZ n
  apply IsZero.of_iso _ (preservesLimitIso A K)
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  intro x
  let B := (StructuredArrow.proj X L).obj x
  have : (H.obj B).IsStrictlyGE (-1) :=
    cyclotomicCompletionComplex_isStrictlyGE
      ((totalComplex habiroData B).extend ComplexShape.embeddingUpNat) 0
  exact ((H.obj B).isZero_of_isStrictlyGE (-1) n hn).eq_of_tgt _ _

private theorem chart_mono (s : Site J) [HasSheafify J ModH] {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z)
    (h : Mono ((presheafToSheaf J ModH).map f)) (Y : SmSch) :
    Mono ((presheafToSheaf Et(Y) ModH).map (Functor.whiskerLeft R(Y) f)) := by
  let L := presheafToSheaf J ModH
  let W := (Functor.whiskeringLeft _ _ ModH).obj R(Y)
  let T := presheafToSheaf Et(Y) ModH
  have hz := ((Preadditive.mono_iff_isZero_kernel _).mp h).of_iso (PreservesKernel.iso L f)
  have ht : J.W (0 : kernel f ⟶ kernel f) := by
    rw [GrothendieckTopology.W_iff, Functor.map_zero, isIsoZero_iff_source_target_isZero]
    exact ⟨hz, hz⟩
  have hw : IsIso (T.map (W.map (0 : kernel f ⟶ kernel f))) :=
    (GrothendieckTopology.W_iff _ _).mp ((s.detect _).mp ht Y)
  rw [W.map_zero, T.map_zero, isIsoZero_iff_source_target_isZero] at hw
  change Mono (T.map (W.map f))
  rw [Preadditive.mono_iff_isZero_kernel]
  exact hw.1.of_iso ((PreservesKernel.iso T (W.map f)).symm ≪≫
    T.mapIso (PreservesKernel.iso W f).symm)

private def rebase {C : Type 1} [Category.{0} C] {K : GrothendieckTopology C}
    {P F : Cᵒᵖ ⥤ CxH} (e : P ≅ F) (M : HyperModel K P) : HyperModel K F where
  val := M.val
  isSheaf := M.isSheaf
  injective := M.injective
  bounded := M.bounded
  unit := e.inv ≫ M.unit
  isLocal n := by
    rw [Functor.whiskerRight_comp]
    exact K.W.comp_mem _ _ (ObjectProperty.isLocal_of_isIso _ _) (M.isLocal n)

/-- One complex on smooth schemes realizes all the étale values. The comparison
maps to arbitrary models commute with the unit already on complexes. -/
public theorem simultaneous (s : Site J) [HasSheafify J ModH]
    {P : SmSchᵒᵖ ⥤ CxH} (e : habiroCohomologyComplex ≅ Sp ⋙ P)
    (I : HyperModel J P) (hi : ∀ n, Mono ((presheafToSheaf J ModH).map
        (Functor.whiskerRight I.unit (HomologicalComplex.eval _ _ n)))) :
    let E := I.val
    let η := e.hom ≫ Functor.whiskerLeft Sp I.unit
    ∀ (Y : SmSch) (M : HyperModel Et(Y) (chartRule Y)),
      ∃ (b : R(Y) ⋙ E ⟶ M.val) (w : E.obj (op Y) ⟶ limit M.val),
        Functor.whiskerLeft (Descent.chartRings Y) η ≫ b = M.unit ∧
        (∀ U, QuasiIso (b.app U)) ∧ QuasiIso w ∧
        ∀ U, w ≫ limit.π M.val (op U) = E.map (chartMap Y U).op ≫ b.app (op U) := by
  intro E η Y M
  let i : chartRule Y ≅ R(Y) ⋙ P := Functor.isoWhiskerLeft (Descent.chartRings Y) e
  let N := restricted s I Y
  have hm (n : ℤ) : Mono ((presheafToSheaf Et(Y) ModH).map
      (Functor.whiskerRight N.unit (HomologicalComplex.eval _ _ n))) :=
    chart_mono s _ (hi n) Y
  obtain ⟨b, he, hb, hq⟩ := strict_comparison N (rebase i M) hm
  let a : I.val.obj (op Y) ⟶ limit N.val := limit.lift _ (charts Y I.val)
  have : IsIso a := chart_iso s I Y
  refine ⟨b, a ≫ limMap b, ?_, hb, ?_, ?_⟩
  · erw [Functor.whiskerLeft_comp, Category.assoc]
    change i.hom ≫ N.unit ≫ b = M.unit
    rw [he]
    exact i.hom_inv_id_assoc M.unit
  · exact inferInstanceAs (QuasiIso (a ≫ limMap b))
  · intro U
    dsimp only [a]
    erw [Category.assoc, limMap_π, limit.lift_π_assoc]
    rfl

end Masullo.Complete.UncompletedCrystalline.ChartResolution
