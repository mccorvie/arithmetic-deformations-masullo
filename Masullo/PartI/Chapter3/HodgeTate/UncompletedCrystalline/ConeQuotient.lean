module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Fibre
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ConeQuotient_Imports

/-! # The integral cone with its map to the quotient

The description by a cone in `Fibre` is over the Habiro ring. After forgetting scalars,
fix the comparison over the integers by its composite with the termwise quotient. -/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Masullo.ADII Masullo.ADII.Hab Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard

local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "CxH" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)

section FibreDiagram

open Masullo.ADII.Hab.TaylorNerve (aug)
local notation "Zmod" => (ModuleCat ℤ : Type 1)
local notation "upI" => ComplexShape.up ℤ
local notation "resZ" => ModuleCat.restrictScalars (algebraMap ℤ Habiro)
local notation "resA" => ModuleCat.restrictScalars aug
local notation "coneH" => scalarConeFunctor (algebraMap (Polynomial ℤ) Habiro h)

open CochainComplex
open scoped Pointwise
local notation "valH" => algebraMap (Polynomial ℤ) Habiro h
local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars aug) upI
local notation "Rc" => Functor.mapHomologicalComplex (resA) upI
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj aug)

private theorem fibre_unitExact (M : ModuleCat.{0} Habiro) :
    Function.Exact (fun x : M => valH • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  obtain ⟨e, he⟩ := Masullo.ADII.Scholze.Projectivity.scalar_quotient aug TaylorNerve.aug_quotient.1 M
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, TaylorNerve.aug_quotient.2,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def fibre_quotientSequence (K : CxH) : ShortComplex CxH :=
  let q : K ⟶ (Rc).obj ((Ec).obj K) :=
    { f i := (η).app (K.X i)
      comm' _ _ _ := ((η).naturality _).symm }
  ShortComplex.mk (valH • 𝟙 K) q (by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((fibre_unitExact (K.X i)).1 _).mpr ⟨x, rfl⟩)

private theorem fibre_quotientSequence_shortExact (P : CxH)
    (hP : ∀ i, IsSMulRegular (P.X i) valH) :
    (fibre_quotientSequence P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨hex, hsur⟩ := fibre_unitExact (P.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hP i) hsur

private def fibre_coneToQuotient : scalarConeFunctor valH ⟶ Ec ⋙ Rc where
  app K := mappingCone.descShortComplex (fibre_quotientSequence K)
  naturality K L f := by
    let g : fibre_quotientSequence K ⟶ fibre_quotientSequence L :=
      { τ₁ := f
        τ₂ := f
        τ₃ := (Rc).map ((Ec).map f)
        comm₁₂ := by
          show f ≫ (valH • 𝟙 L) = (valH • 𝟙 K) ≫ f
          rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
        comm₂₃ := by
          ext i : 1
          exact ((η).naturality (f.f i)).symm }
    exact mappingCone.descShortComplex_naturality g

private def forgetAugModules : (resA : Zmod ⥤ ModuleCat.{0} Habiro) ⋙ resZ ≅ 𝟭 Zmod :=
  (ModuleCat.restrictScalarsComp (algebraMap ℤ Habiro) aug).symm ≪≫
    eqToIso (congrArg (fun k : ℤ →+* ℤ => ModuleCat.restrictScalars.{0} k)
      (RingHom.ext_int _ (RingHom.id ℤ))) ≪≫ ModuleCat.restrictScalarsId ℤ

private def forgetAugComplex : Rc ⋙ (resZ).mapHomologicalComplex upI ≅ 𝟭 _ :=
  Functor.mapHomologicalComplexCompIso (Iso.refl _) upI ≪≫
    NatIso.mapHomologicalComplex forgetAugModules upI ≪≫
    Functor.mapHomologicalComplexIdIso _ _


open CochainComplex.DerivedExtensionScalars

local notation "smallCone" => (coneH ⋙ Functor.mapHomologicalComplex (resZ) upI)
local notation "Q₀" => (DerivedCategory.Q : CochainComplex Zmod ℤ ⥤ DerivedCategory Zmod)
local notation "T₀" => totalDerivedExtensionScalars aug

private def smallQuotient : smallCone ⟶ Ec :=
  Functor.whiskerRight fibre_coneToQuotient ((resZ).mapHomologicalComplex upI) ≫
    Functor.whiskerLeft Ec forgetAugComplex.hom

private theorem smallQuotient_regular (K : CxH) (h : ∀ i, IsSMulRegular (K.X i) valH) :
    QuasiIso (smallQuotient.app K) := by
  have hq : QuasiIso (fibre_coneToQuotient.app K) :=
    mappingCone.quasiIso_descShortComplex (fibre_quotientSequence_shortExact K h)
  change QuasiIso (((resZ).mapHomologicalComplex upI).map (fibre_coneToQuotient.app K) ≫
    forgetAugComplex.hom.app _)
  infer_instance

/-- Normalize the cone isomorphism over the integers by the quotient map. The right Kan
property of derived extension fixes this choice before any use of the affine models. -/
private theorem smallCone_normalized :
    ∃ c : DerivedCategory.Q ⋙ fibreAtOne ≅ smallCone ⋙ Q₀, ∀ K : CxH,
      c.hom.app K ≫ (Q₀).map (smallQuotient.app K) = (T₀).comparison.app K := by
  obtain ⟨d⟩ := fibreAtOne_cone
  let Q : CxH ⥤ D := DerivedCategory.Q
  let G := fibreAtOne ⋙ (resA).mapDerivedCategory ⋙ (resZ).mapDerivedCategory
  let e : Q ⋙ G ≅ smallCone ⋙ Q₀ :=
    Functor.isoWhiskerRight d (resZ).mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft coneH (resZ).mapDerivedCategoryFactors
  let β : Q ⋙ G ⟶ extensionOfScalarsComplexGeneral aug :=
    e.hom ≫ Functor.whiskerRight smallQuotient (Q₀)
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension (T₀).functor (T₀).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{0} Habiro) upI)
  let φ := (T₀).functor.liftOfIsRightKanExtension (T₀).comparison G β
  have fac (K : CxH) : φ.app (Q.obj K) ≫ (T₀).comparison.app K = β.app K :=
    (T₀).functor.liftOfIsRightKanExtension_fac_app (T₀).comparison G β K
  have isIsoApp (K : CxH) : IsIso (φ.app (Q.obj K)) := by
    obtain ⟨P, p, hp, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
    have : IsIso ((T₀).comparison.app P) := (T₀).comparison_isIso_of_kFlat P hp
    have : QuasiIso (smallQuotient.app P) := by
      apply smallQuotient_regular
      intro i
      have := hflat i
      exact Module.Flat.isSMulRegular_of_isRegular
        ((Commute.isRegular_iff (Commute.all valH)).mpr h_regular)
    have : IsIso (φ.app (Q.obj P) ≫ (T₀).comparison.app P) := by
      rw [fac]
      change IsIso (e.hom.app P ≫ (Q₀).map (smallQuotient.app P))
      infer_instance
    have : IsIso (φ.app (Q.obj P)) := IsIso.of_isIso_comp_right _ ((T₀).comparison.app P)
    have : IsIso (Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
    have : IsIso (G.map (Q.map p) ≫ φ.app (Q.obj K)) := by
      rw [φ.naturality]
      infer_instance
    exact IsIso.of_isIso_comp_left (G.map (Q.map p)) _
  have : ∀ K, IsIso ((Functor.whiskerLeft Q φ).app K) := isIsoApp
  have : IsIso (Functor.whiskerLeft Q φ) := NatIso.isIso_of_isIso_app _
  let i := asIso (Functor.whiskerLeft Q φ)
  refine ⟨i.symm ≪≫ e, fun K => ?_⟩
  change (i.inv.app K ≫ e.hom.app K) ≫ _ = _
  rw [Category.assoc]
  change i.inv.app K ≫ β.app K = _
  rw [← fac]
  exact i.inv_hom_id_app_assoc K _

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. Over the integers the two-term cone
computes the derived fibre. Its strict map to the ordinary quotient induces the derived
comparison and is a quasi-isomorphism on complexes of h-regular modules. -/
theorem exists_normalizedCone :
    ∃ (q : smallCone ⟶ Ec) (c : DerivedCategory.Q ⋙ fibreAtOne ≅ smallCone ⋙ Q₀),
      (∀ K : CxH, c.hom.app K ≫ (Q₀).map (q.app K) = (T₀).comparison.app K) ∧
      ∀ K : CxH, (∀ i, IsSMulRegular (K.X i) valH) → QuasiIso (q.app K) := by
  obtain ⟨c, h⟩ := smallCone_normalized
  exact ⟨smallQuotient, c, h, smallQuotient_regular⟩

end FibreDiagram
end Masullo.Complete.UncompletedCrystalline
