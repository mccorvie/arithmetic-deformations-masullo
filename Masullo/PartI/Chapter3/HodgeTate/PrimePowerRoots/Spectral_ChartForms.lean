module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmoothSite
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.AffineCharts
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_ChartForms_Imports

/-! Complete Proposition I.3.1.4.2, p. 81. Resolution of the form diagram
over arbitrary coefficients. The affine étale calculation is made over
the original affine ring with the coefficients incorporated in the module. -/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.FormResolution

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
  Masullo.ADII.Descent HomologicalComplex KaehlerDifferential
open Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open scoped TensorProduct

local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "Ωq" A:arg j:arg => (⋀[A]^(j) (Ω[A⁄ℤ]))
attribute [local instance] HasDerivedCategory.standard
variable (R : Type) [CommRing R]
local notation "Mod" => (ModuleCat R : Type 1)
local notation "fg" => forget₂ Mod Ab
local notation "extR" => ModuleCat.extendScalars (algebraMap ℤ R)

/-- Scalar extension of the degree-j row on smooth affine algebras. -/
private def row (j : ℕ) : Sm ⥤ Mod :=
  deRham ⋙ HomologicalComplex.eval _ _ j ⋙ extR

section Tensor
variable (A : Sm)
local notation "sX" => smoothSpec.obj (op A)
local notation "C" => Scheme.AffineEtale (Spec A.obj)
local notation "ι" => Scheme.AffineEtale.Spec (Spec A.obj)
local notation "D" => chartRings sX
local notation "N" =>
  (Functor.obj (ModuleCat.restrictScalars (algebraMap ℤ R)) (ModuleCat.of R R) : (ModuleCat ℤ : Type 1))

private def structureMap (V : C) : A.obj ⟶ V.left.unop :=
  (Scheme.Spec.preimage (X := V.left) (Y := op A.obj) V.hom).unop

private theorem spec_structureMap (V : C) : Spec.map (structureMap A V) = V.hom :=
  Scheme.Spec.map_preimage (X := V.left) (Y := op A.obj) V.hom

private theorem structureMap_etale (V : C) : (structureMap A V).hom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [spec_structureMap]
  exact V.prop

private theorem structureMap_comp {V W : C} (g : V ⟶ W) :
    structureMap A W ≫ g.left.unop = structureMap A V := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [op_comp, Functor.map_comp]
  change Scheme.Spec.map g.left ≫ Spec.map (structureMap A W) = Spec.map (structureMap A V)
  rw [spec_structureMap, spec_structureMap]
  exact g.w

private def specIso (V : C) :
    qcEtaleSpec (structureMap_etale A V) ≅ (Scheme.AffineEtale.Spec (Spec A.obj)).obj V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = Spec.map (structureMap A V)
    rw [Category.id_comp, spec_structureMap])

private theorem specIso_naturality {V W : C} (g : V ⟶ W) :
    qcEtaleSpecMap (structureMap_etale A W) (structureMap_etale A V) g.left.unop
      (structureMap_comp A g) ≫ (specIso A W).hom =
      (specIso A V).hom ≫ (Scheme.AffineEtale.Spec (Spec A.obj)).map g := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id (Scheme.Spec.map g.left)).trans (Category.id_comp _).symm

private def coeff (j : ℕ) : ModuleCat.{0} A.obj :=
  ModuleCat.of A.obj ((Ωq A.obj j) ⊗[ℤ] N)

private def baseChange (j : ℕ) (V : C) :
    letI := (structureMap A V).hom.toAlgebra
    AddCommGrpCat.of (V.left.unop ⊗[A.obj] coeff R A j) ≅
      ((D) ⋙ row R j ⋙ fg).obj (op V) := by
  let := (structureMap A V).hom.toAlgebra
  let B := V.left.unop
  let e := TensorProduct.AlgebraTensorModule.assoc ℤ A.obj B B (Ωq A.obj j) N
  let v := (etaleFormsEquiv (structureMap_etale A V) j).restrictScalars ℤ
  let z := e.symm.restrictScalars ℤ ≪≫ₗ TensorProduct.congr v (LinearEquiv.refl ℤ N) ≪≫ₗ
    TensorProduct.comm ℤ (Ωq B j) N
  letI : Module ℤ (N ⊗[ℤ] (Ωq B j)) := TensorProduct.instModule
  let a := z.toAddEquiv
  exact a.toAddCommGrpIso

private def affineComparison (j : ℕ) (V : C) :
    (qcEtaleSheaf (coeff R A j)).obj.obj (op ((ι).obj V)) ≅
      ((D) ⋙ row R j ⋙ fg).obj (op V) :=
  (qcEtaleSheaf _).obj.mapIso (specIso A V).op ≪≫
    qcEtaleSectionsIso _ (structureMap_etale A V) ≪≫ baseChange R A j V

private theorem form_natural {V W : C} (g : V ⟶ W) (j : ℕ)
    (b : W.left.unop) (ω : Ωq A.obj j) :
    letI := (structureMap A W).hom.toAlgebra
    letI := (structureMap A V).hom.toAlgebra
    chartFormsMap sX g.op j (etaleFormsEquiv (structureMap_etale A W) j (b ⊗ₜ[A.obj] ω)) =
      etaleFormsEquiv (structureMap_etale A V) j (g.left.unop b ⊗ₜ[A.obj] ω) := by
  let := (structureMap A W).hom.toAlgebra
  let := (structureMap A V).hom.toAlgebra
  let f : A ⟶ (D).obj (op W) := ObjectProperty.homMk (structureMap A W)
  let k : A ⟶ (D).obj (op V) := ObjectProperty.homMk (structureMap A V)
  have h : f ≫ (D).map g.op = k := ObjectProperty.hom_ext _ (structureMap_comp A g)
  have hh (a : A.obj) (x : Fin j → A.obj) := deRhamMap_smul_ιMulti_D f j a x
  have hk (a : A.obj) (x : Fin j → A.obj) := deRhamMap_smul_ιMulti_D k j a x
  have e := etaleFormsEquiv_tmul_of_spec (structureMap_etale A W)
    ((deRham.map f).f j).hom hh b ω
  have e' := etaleFormsEquiv_tmul_of_spec (structureMap_etale A V)
    ((deRham.map k).f j).hom hk (g.left.unop b) ω
  erw [e, e', chartFormsMap_smul]
  have hcomp := congrArg (fun p => p.f j)
    ((deRham.map_comp f ((D).map g.op)).symm.trans (congrArg deRham.map h))
  have he := ConcreteCategory.congr_hom hcomp ω
  exact congrArg (fun y : Ωq V.left.unop j => g.left.unop b • y) he

private theorem baseChange_naturality {V W : C} (g : V ⟶ W) (j : ℕ) :
    qcEtaleTensorMap (coeff R A j) g.left.unop (structureMap_comp A g) ≫
      (baseChange R A j V).hom = (baseChange R A j W).hom ≫
        ((D) ⋙ row R j ⋙ fg).map g.op := by
  let := (structureMap A W).hom.toAlgebra
  let := (structureMap A V).hom.toAlgebra
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  change W.left.unop ⊗[A.obj] ((Ωq A.obj j) ⊗[ℤ] N) at x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => erw [map_add, map_add, ha, hb]
  | tmul b w =>
    induction w using TensorProduct.inductionOn with
    | add a c ha hc => erw [TensorProduct.tmul_add, map_add, map_add, ha, hc]
    | tmul ω r =>
      exact congrArg (fun y : Ωq V.left.unop j => r ⊗ₜ[ℤ] y) (form_natural A g j b ω).symm

private theorem paste {E : Type*} [Category* E] (S : Eᵒᵖ ⥤ Ab)
    {x y z w : E} {a b : Ab}
    {f : x ⟶ y} {l : z ⟶ x} {r : w ⟶ y} {g : z ⟶ w}
    (h : g ≫ r = l ≫ f) (s : S.obj (op w) ⟶ a) (t : S.obj (op z) ⟶ b) (u : a ⟶ b)
    (hh : S.map g.op ≫ t = s ≫ u) :
    S.map f.op ≫ S.map l.op ≫ t = (S.map r.op ≫ s) ≫ u := by
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← h, op_comp, Functor.map_comp,
    Category.assoc, hh, Category.assoc]

private def qcIso (j : ℕ) :
    (ι).op ⋙ (qcEtaleSheaf (coeff R A j)).obj ≅ (D) ⋙ row R j ⋙ fg := by
  refine NatIso.ofComponents (fun V => affineComparison R A j V.unop) ?_
  intro W V g
  let L := coeff R A j
  have h := paste (qcEtaleSheaf L).obj (specIso_naturality A g.unop)
    (qcEtaleSectionsIso L (structureMap_etale A W.unop)).hom
    (qcEtaleSectionsIso L (structureMap_etale A V.unop)).hom
    (qcEtaleTensorMap L g.unop.left.unop (structureMap_comp A g.unop))
    (qcEtaleSectionsIso_naturality L (structureMap_etale A W.unop)
      (structureMap_etale A V.unop) g.unop.left.unop (structureMap_comp A g.unop))
  have he := congrArg (· ≫ (baseChange R A j V.unop).hom) h
  simp only [Category.assoc, baseChange_naturality, L] at he
  exact he

end Tensor

section Coefficients

-- The constant ring sheaf comparison works also for nonflat coefficients.
-- Adapted from AppendixA.SmallEtale.NonaffineDescent.
open Stacks.ConstantRingModules Stacks.Cohomology
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] IsGrothendieckAbelian.enoughInjectives

variable {Z : Scheme.{0}}
local notation "Jt" => Z.smallEtaleTopology

private local instance chartForgetCompose (X : Scheme.{0}) :
    X.smallEtaleTopology.HasSheafCompose (fg) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab)
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget Mod) P hP)

private theorem forgetExact :
    let F := sheafCompose Jt fg
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let e := constantModuleSheafEquivalence.{0} R Jt
  let H := SheafOfModules.toSheaf.{0} (constantRingSheaf R Jt)
  let F := sheafCompose Jt fg
  have h : e.inverse ⋙ H ≅ F := Functor.isoWhiskerRight e.counitIso F
  have : PreservesFiniteColimits H :=
    ObjectSections.toSheaf_preservesFiniteColimits Jt (constantRingSheaf R Jt)
  exact ⟨preservesFiniteLimits_of_natIso h, preservesFiniteColimits_of_natIso h⟩

private theorem injEquiv {B C : Type*} [Category* B] [Category* C] (e : B ≌ C) (X : B)
    (hX : Injective X) : Injective (e.functor.obj X) := e.symm.toAdjunction.map_injective X hX

private theorem forgetAcyclic (U : Z.Etale) (X : Sheaf Jt Mod) (hX : Injective X) :
    (sheafToPresheaf Jt Ab ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose Jt fg).obj X) := by
  let e := constantModuleSheafEquivalence.{0} R Jt
  let F := sheafCompose Jt fg
  have : Injective (e.inverse.obj X) := injEquiv e.symm X hX
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  rintro (_ | q) hp
  · exact (Nat.lt_irrefl _ hp).elim
  exact IsZero.of_iso
    (InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{0}
      Jt (constantRingSheaf R Jt) (e.inverse.obj X) U q)
    (((sheafSections Jt Ab).obj (op U)).rightDerived (q + 1) |>.mapIso
      (F.mapIso (e.counitIso.app X).symm))

private theorem acyclic (U : Z.Etale) (H : Sheaf Jt Mod)
    (h : ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'.{0} ((sheafCompose Jt fg).obj H) n U)) :
    (sheafToPresheaf Jt Mod ⋙ (evaluation _ _).obj (op U)).rightAcyclic H := by
  let T := sheafToPresheaf Jt Mod ⋙ (evaluation _ _).obj (op U)
  let F := sheafCompose Jt fg
  let G := sheafToPresheaf Jt Ab ⋙ (evaluation _ _).obj (op U)
  have := (forgetExact R (Z := Z)).1
  have := (forgetExact R (Z := Z)).2
  refine T.le_rightAcyclic (fun M ↦ G.rightAcyclic (F.obj M)) (fun M ↦
    ⟨Injective.under M, forgetAcyclic R _ _ inferInstance, Injective.ι M, inferInstance⟩) ?_ _ ?_
  · intro s hs h₁ h₂
    obtain ⟨h₃, hmap⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (s.map F)
      (hs.map_of_exact F)).2.1 h₁ h₂
    exact ⟨h₃, ShortExact.reflects_shortExact_of_faithful (fg) hmap⟩

  · apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
    intro p hp
    exact (h p hp).of_iso
      (FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology _ _ _ _)

private theorem acyclic_row (A : Sm) (j : ℕ)
    (H : Sheaf (Spec A.obj).smallEtaleTopology Mod)
    (e : (Scheme.AffineEtale.Spec (Spec A.obj)).op ⋙ H.obj ≅
      chartRings (smoothSpec.obj (op A)) ⋙ row R j) :
    (sheafToPresheaf (Spec A.obj).smallEtaleTopology Mod ⋙
      (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 (Spec A.obj))))).rightAcyclic H := by
  let U := Scheme.Etale.mk (𝟙 (Spec A.obj))
  let F := (sheafCompose (Spec A.obj).smallEtaleTopology fg).obj H
  let E := (Scheme.AffineEtale.sheafEquiv (Spec A.obj) Ab).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology (Spec A.obj)) Ab
  let z : F ≅ qcEtaleSheaf (coeff R A j) :=
    E.preimageIso (Functor.isoWhiskerRight e (fg) ≪≫ (qcIso R A j).symm)
  apply acyclic
  intro n hn
  have h := isZero_qcEtaleSheaf_H' (coeff R A j) U (hU := inferInstanceAs (IsAffine (Spec A.obj))) n hn
  let G := sheafToPresheaf (Spec A.obj).smallEtaleTopology Ab ⋙ (evaluation _ _).obj (op U)
  let d (M : Sheaf (Spec A.obj).smallEtaleTopology Ab) :=
    FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
      (Spec A.obj).smallEtaleTopology M n U
  exact h.of_iso ((d F).symm ≪≫ (G.rightDerived n).mapIso z ≪≫ d _)

end Coefficients

-- Restriction from the big smooth site, as in DeRham_SmoothForms.
open SmoothSite
local notation "J" => (Functor.restrictedTopology smoothSchemes.ι Scheme.etaleTopology)
local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "Rings(" Y ")" => (chartRings Y ⋙ Sp)
private def ff : smoothSpec.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := smoothSchemes.ι)
    (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)

private theorem full : smoothSpec.Full := ff.full
private theorem faithful : smoothSpec.Faithful := ff.faithful

attribute [local instance] full faithful dense continuous cocontinuous

private theorem sheafify : HasSheafify J Mod :=
  (AffineRestriction.sheaf_category (R := R) J smoothSpec).1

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

private theorem rightKan (F : Y.obj.AffineEtaleᵒᵖ ⥤ Mod) :
    (P).op.HasPointwiseRightKanExtension F := by
  intro j
  have : HasLimitsOfShape (StructuredArrow j (P).op) Mod :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  infer_instance

attribute [local instance] chart_continuous chart_cocontinuous rightKan

private theorem chart_unit (E : SmSchᵒᵖ ⥤ Mod) (h : Presheaf.IsSheaf Et(Y) (Rings(Y) ⋙ E)) :
    IsIso (Functor.whiskerLeft Rings(Y) (toSheafify J E)) := by
  change IsIso (Functor.whiskerLeft (P).op (toSheafify J E))
  have : IsIso (toSheafify Et(Y) ((P).op ⋙ E)) := isIso_toSheafify _ h
  rw [← (P).toSheafify_pullbackSheafificationCompatibility Mod Et(Y) J E]
  exact IsIso.comp_isIso' this ((sheafToPresheaf Et(Y) Mod).map_isIso
    (((P).pushforwardContinuousSheafificationCompatibility Mod Et(Y) J).hom.app E))

-- On the full small site, left Kan extension of presheaves is exact
-- by SmoothSite.exactIndex. Lift the coefficients to form these colimits,
-- then pass to the equivalent affine basis.
local notation "V" => Functor.sheafPushforwardContinuous (SmoothSite.forget Y) Mod
  (Scheme.smallEtaleTopology (ObjectProperty.FullSubcategory.obj Y)) J
private theorem chart_injective : (V).PreservesInjectiveObjects := by
  constructor
  intro I hi
  apply (sheafToPresheaf Y.obj.smallEtaleTopology Mod).injective_of_map_injective
  let G := ModuleCat.uliftFunctor.{1,0} R
  apply ((Functor.whiskeringRight _ _ _).obj G).injective_of_map_injective
  have h := AffineRestriction.dense_local smoothSpec J G I hi
  exact AffineRestriction.restrict_injective (SmoothSite.forget Y).op (exactIndex Y) _ h.injective_full

private theorem chart_additive : (V).Additive := ⟨by intros; rfl⟩

attribute [local instance] chart_additive

local notation "W" => Functor.sheafPushforwardContinuous P Mod Et(Y) J
private theorem basis_additive : (W).Additive := ⟨by intros; rfl⟩
attribute [local instance] basis_additive
private theorem basis_exact : (W).PreservesHomology := by
  have : PreservesFiniteLimits W := by
    have : PreservesFiniteLimits (W ⋙ sheafToPresheaf Et(Y) Mod) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J Mod ⋙
        (Functor.whiskeringLeft _ _ Mod).obj (P).op))
    exact preservesFiniteLimits_of_reflects_of_preserves W (sheafToPresheaf Et(Y) Mod)
  have : PreservesColimitsOfSize.{0,0} W :=
    Adjunction.leftAdjoint_preservesColimits ((P).sheafAdjunctionCocontinuous Mod Et(Y) J)
  have : PreservesFiniteColimits W := PreservesColimitsOfSize.preservesFiniteColimits.{0,0} _
  infer_instance

private theorem chart_exact : (V).PreservesHomology := by
  let G := (Scheme.AffineEtale.sheafEquiv Y.obj Mod).inverse
  have := basis_exact R Y
  have : PreservesFiniteLimits (V ⋙ G) :=
    Functor.preservesFiniteLimits_of_preservesHomology W
  have : PreservesFiniteColimits (V ⋙ G) :=
    Functor.preservesFiniteColimits_of_preservesHomology W
  have : PreservesFiniteLimits V := preservesFiniteLimits_of_reflects_of_preserves V G
  have : PreservesFiniteColimits V := preservesFiniteColimits_of_reflects_of_preserves V G
  infer_instance

end Charts

private def idChart (a : Sm) : (smoothSpec.obj (op a)).obj.AffineEtale :=
  @Scheme.AffineEtale.mk _ _ (𝟙 (Spec a.obj)) (inferInstanceAs (Etale (𝟙 (Spec a.obj))))

private theorem extension (F : Sm ⥤ Mod) : ∃ E : SmSchᵒᵖ ⥤ Mod, Nonempty (F ≅ Sp ⋙ E) := by
  let L := Sp
  have : L.Full := ff.rightOp.full
  have : L.Faithful := ff.rightOp.faithful
  have (X : SmSchᵒᵖ) : HasLimitsOfShape (StructuredArrow X L) Mod :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  have : L.HasPointwiseRightKanExtension F := fun _ => inferInstance
  let c := L.pointwiseRightKanExtensionCounit F
  have : IsIso c := (L.pointwiseRightKanExtensionIsPointwiseRightKanExtension F).isIso_hom
  exact ⟨_, ⟨(asIso c).symm⟩⟩

private theorem smoothForms (j : ℕ) :
    ∃ S : Sheaf J Mod, Nonempty (row R j ≅ Sp ⋙ S.obj) := by
  obtain ⟨E, ⟨e⟩⟩ := extension R (row R j)
  have hu (a : Sm) : IsIso (Functor.whiskerLeft Rings(smoothSpec.obj (op a)) (toSheafify J E)) := by
    apply chart_unit
    apply (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (chartRings _) e)).mp
    apply Presheaf.isSheaf_of_isSheaf_comp (Scheme.AffineEtale.topology (Spec a.obj)) _ (fg)
    let L := qcEtaleSheaf (coeff R a j)
    let T := (Scheme.AffineEtale.sheafEquiv (Spec a.obj) Ab).inverse.obj L
    exact (Presheaf.isSheaf_of_iso_iff (qcIso R a j)).mp T.property
  let f := Functor.whiskerLeft Sp (toSheafify J E)
  have : IsIso f := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro a
    have := hu a
    exact NatIso.isIso_app_of_isIso
      (Functor.whiskerLeft Rings(smoothSpec.obj (op a)) (toSheafify J E)) (op (idChart a))
  exact ⟨(presheafToSheaf J Mod).obj E, ⟨e ≪≫ asIso f⟩⟩

section SmallBasis

open SmallCharts

private def small : C ⥤ SmSch := equiv.functor ⋙ smoothSpec

private theorem small_full : small.Full :=
  inferInstanceAs (equiv.functor ⋙ smoothSpec).Full

private theorem small_faithful : small.Faithful :=
  inferInstanceAs (equiv.functor ⋙ smoothSpec).Faithful

attribute [local instance] small_full small_faithful

private theorem small_dense : small.IsCoverDense J := by
  constructor
  intro Y
  refine (J).superset_covering ?_ (smoothSpec.is_cover_of_isCoverDense J Y)
  rintro Z f ⟨⟨a, b, g, rfl⟩⟩
  let e := smoothSpec.mapIso (equiv.counitIso.app a)
  exact ⟨⟨equiv.inverse.obj a, b ≫ e.inv, e.hom ≫ g,
    (Category.assoc b e.inv (e.hom ≫ g)).trans (by rw [Iso.inv_hom_id_assoc])⟩⟩

attribute [local instance] small_dense

private theorem small_topology : SmallCharts.etaleTopology = small.inducedTopology J := by
  have : smoothSchemes.ι.LocallyCoverDense Scheme.etaleTopology := by
    constructor
    intro Z T
    obtain ⟨L, hL⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mp T.property
    refine (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr ⟨L, ?_⟩
    rintro _ _ ⟨j⟩
    let g : (⟨L.X j, smooth_source Z (L.f j) (L.map_prop j)⟩ : SmSch) ⟶ Z :=
      ObjectProperty.homMk (L.f j)
    exact Sieve.image_mem_functorPushforward smoothSchemes.ι _ (f := g) (hL _ _ ⟨j⟩)
  ext X S
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Functor.mem_restrictedTopology_iff,
    ← Sieve.functorPushforward_comp]
  exact functorPushforward_mem_etaleTopology_iff.symm

private theorem small_continuous : small.IsContinuous SmallCharts.etaleTopology J := by
  rw [small_topology]
  infer_instance

attribute [local instance] small_continuous

private theorem small_equivalence :
    (small.sheafPushforwardContinuous Mod SmallCharts.etaleTopology J).IsEquivalence := by
  have (X : SmSchᵒᵖ) : HasLimitsOfShape (StructuredArrow X small.op) Mod :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  suffices ∀ (L : GrothendieckTopology C) (_ : L = small.inducedTopology J)
      [small.IsContinuous L J], (small.sheafPushforwardContinuous Mod L J).IsEquivalence from
    this _ small_topology
  rintro _ rfl _
  infer_instance

end SmallBasis

section Resolution

open SmallCharts DerivedCategory

attribute [local instance] small_continuous small_equivalence
  chart_additive chart_exact chart_injective IsGrothendieckAbelian.enoughInjectives
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem eval_single {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    [EnoughInjectives E] (V : D ⥤ E) [V.Additive] [V.PreservesHomology]
    [V.PreservesInjectiveObjects] (G : E ⥤ Mod) [G.Additive]
    {S : D} {K : CochainComplex D ℤ} (φ : (CochainComplex.singleFunctor D 0).obj S ⟶ K)
    [QuasiIso φ] [K.IsStrictlyGE 0] (hK : ∀ n, Injective (K.X n))
    (h : G.rightAcyclic (V.obj S)) :
    QuasiIso (((V ⋙ G).mapHomologicalComplex (.up ℤ)).map φ) := by
  let F := V.mapHomologicalComplex (ComplexShape.up ℤ)
  refine G.quasiIso_mapHomologicalComplex_of_rightAcyclic (F.map φ)
    ⟨0, inferInstance⟩ ⟨0, inferInstance⟩ ?_ (fun n => ?_)
  · intro n
    by_cases hn : n = 0
    · subst n
      exact G.rightAcyclic.prop_of_iso (V.mapIso (singleObjXSelf (.up ℤ) 0 S).symm) h
    · have := (V.map_isZero (isZero_single_obj_X (.up ℤ) 0 S n hn)).injective
      exact G.rightAcyclic_of_injective (V.obj _)
  · have := V.injective_obj_of_injective (hK n)
    exact G.rightAcyclic_of_injective (V.obj (K.X n))

private theorem eval_etale (Y : SmSch) (U : Y.obj.Etale)
    {S : Sheaf J Mod} {K : CochainComplex (Sheaf J Mod) ℤ}
    (φ : (CochainComplex.singleFunctor _ 0).obj S ⟶ K)
    [QuasiIso φ] [K.IsStrictlyGE 0] (hK : ∀ n, Injective (K.X n)) :
    let V := (SmoothSite.forget Y).sheafPushforwardContinuous Mod Y.obj.smallEtaleTopology J
    let G := sheafToPresheaf Y.obj.smallEtaleTopology Mod ⋙ (evaluation _ Mod).obj (op U)
    G.rightAcyclic (V.obj S) → QuasiIso (((V ⋙ G).mapHomologicalComplex (.up ℤ)).map φ) := by
  intro V G h
  exact eval_single R V G φ hK h

private theorem eval_chart (j : ℕ) (S : Sheaf J Mod) (e : row R j ≅ Sp ⋙ S.obj)
    {K : CochainComplex (Sheaf J Mod) ℤ} (φ : (CochainComplex.singleFunctor _ 0).obj S ⟶ K)
    [QuasiIso φ] [K.IsStrictlyGE 0] (hK : ∀ n, Injective (K.X n)) (a : Sm) :
    let F := sheafToPresheaf J Mod ⋙ (evaluation _ Mod).obj ((Sp).obj a)
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map φ) := by
  let Y := smoothSpec.obj (op a)
  let V := (SmoothSite.forget Y).sheafPushforwardContinuous Mod Y.obj.smallEtaleTopology J
  let U := Scheme.Etale.mk (𝟙 (Spec a.obj))
  exact eval_etale R Y U φ hK
    (acyclic_row R a j (V.obj S) (Functor.isoWhiskerLeft (chartRings Y) e.symm))

/-- The injective resolution of the scalar-extended differential forms on
the smooth site remains a resolution of presheaves on smooth affines. -/
public theorem exists_resolution (j : ℕ) :
    ∃ L : CochainComplex.Plus (Sheaf SmallCharts.etaleTopology Mod),
      (∀ n : ℤ, Injective (L.obj.X n)) ∧
      Nonempty (Plus.Q.obj ((sheafToPresheaf SmallCharts.etaleTopology Mod).mapCochainComplexPlus.obj L) ≅
        (Plus.singleFunctor _ 0).obj (equiv.functor.leftOp ⋙
          deRham ⋙ (extR).mapHomologicalComplex (.up ℕ) ⋙ HomologicalComplex.eval _ _ j)) := by
  have : EnoughInjectives (Sheaf J Mod) := (AffineRestriction.sheaf_category J smoothSpec).2
  obtain ⟨S, ⟨e⟩⟩ := smoothForms R j
  obtain ⟨K, φ, hφ, hK, hge⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((CochainComplex.singleFunctor _ 0).obj S) 0
  let G := small.sheafPushforwardContinuous Mod SmallCharts.etaleTopology J
  have : G.Additive := ⟨by intros; rfl⟩
  let F := G ⋙ sheafToPresheaf SmallCharts.etaleTopology Mod
  let ψ := (F.mapHomologicalComplex (.up ℤ)).map φ
  have : QuasiIso ψ := by
    rw [quasiIso_iff_evaluation]
    intro t
    exact eval_chart R j S e φ hK (equiv.functor.leftOp.obj t)
  let L : CochainComplex.Plus (Sheaf J Mod) := ⟨K, 0, hge⟩
  refine ⟨G.mapCochainComplexPlus.obj L, fun n => G.injective_obj_of_injective (hK n), ⟨?_⟩⟩
  let z := Functor.isoWhiskerLeft equiv.functor.leftOp e
  let u := (singleMapHomologicalComplex F (.up ℤ) 0).app S ≪≫
    (CochainComplex.singleFunctor _ 0).mapIso z.symm
  exact Plus.ι.preimageIso ((asIso (DerivedCategory.Q.map ψ)).symm ≪≫ DerivedCategory.Q.mapIso u)

/-- A sheaf on the small smooth affine charts restricts to a sheaf on
the affine étale charts over any smooth scheme. -/
public theorem restrict_sheaf (Y : SmSch) (I : Sheaf SmallCharts.etaleTopology Mod) :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology Y.obj)
      (chartRings Y ⋙ equiv.leftOp.inverse ⋙ I.obj) := by
  let G := small.sheafPushforwardContinuous Mod SmallCharts.etaleTopology J
  let F := G.asEquivalence.inverse.obj I
  let e : equiv.functor.leftOp ⋙ Sp ⋙ F.obj ≅ I.obj :=
    (sheafToPresheaf _ _).mapIso (G.asEquivalence.counitIso.app I)
  let z : Sp ⋙ F.obj ≅ equiv.leftOp.inverse ⋙ I.obj :=
    Functor.isoWhiskerRight equiv.leftOp.counitIso.symm (Sp ⋙ F.obj) ≪≫
      Functor.isoWhiskerLeft equiv.leftOp.inverse e
  apply (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (chartRings Y) z)).mp
  exact ((Scheme.AffineEtale.sheafEquiv Y.obj Mod).inverse.obj
    (((SmoothSite.forget Y).sheafPushforwardContinuous Mod Y.obj.smallEtaleTopology J).obj F)).property

end Resolution

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.FormResolution
