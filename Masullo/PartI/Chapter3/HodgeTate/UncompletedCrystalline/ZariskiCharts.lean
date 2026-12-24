module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.EtaleCharts
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SmoothSheaves
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ZariskiSite
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ZariskiCharts_Imports

/-! # The maps from the chart diagram to Zariski and étale sections

The affine opens form a basis. A single monic Zariski resolution on
smooth schemes therefore computes all the Zariski models. The topology
comparison lifts to a map into an étale resolution. After passage to
sections the lift is independent of the choice by injectivity. For the
first arrow we compare all resolutions with a single diagram resolution
on the affine étale charts of each scheme.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.SmoothSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "ModH" => (ModuleCat Habiro : Type 1)
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation "O(" Y ")" => (Functor.op (openChart Y))
local notation "upZ" => ComplexShape.up ℤ
local notation "CxH" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "R(" Y ")" => (Descent.chartRings Y ⋙ Sp)

/- Adapted from the restriction argument in Globalisation/ThreeValues. -/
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

private def chartComparison (Y : SmSch) :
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

private theorem zariskiInduced (Y : SmSch) :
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

private theorem restrictSheafInjective (Y : SmSch)
    (E : Sheaf (Scheme.AffineEtale.topology Y.obj) ModH) (hE : Injective E) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((openChart Y).op ⋙ E.obj),
      Injective (⟨(openChart Y).op ⋙ E.obj, h⟩ : Sheaf (zariski Y) ModH) := by
  rw [zariskiInduced]
  let := (affineOpensFullyFaithful Y).full
  let := (affineOpensFullyFaithful Y).faithful
  let := affineOpensCoverDense Y
  let O := Opens.grothendieckTopology Y.obj
  let J := (affineOpens Y).inducedTopology O
  let s := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let z := (affineOpens Y).sheafInducedTopologyEquivOfIsCoverDense O ModH
  let u := opensToEtale Y.obj
  let P := u.sheafPushforwardContinuous ModH O Y.obj.smallEtaleTopology
  let L := Functor.sheafPullbackConstruction.sheafPullback u ModH O Y.obj.smallEtaleTopology
  let adj : L ⊣ P := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
  let : PreservesFiniteLimits (u.op.lan : (_ ⥤ ModH) ⥤ (_ ⥤ ModH)) :=
    Stacks.Topology.lan_preservesFiniteLimits_of_flat u (fun W => by
      have : IsFiltered (CostructuredArrow u.op W) :=
        IsFiltered.of_equivalence (structuredArrowOpEquivalence u (unop W))
      infer_instance)
  let : PreservesFiniteLimits L := by
    change PreservesFiniteLimits (sheafToPresheaf O ModH ⋙ u.op.lan ⋙
      presheafToSheaf Y.obj.smallEtaleTopology ModH)
    infer_instance
  let F := s.functor.obj E
  have hF := s.functor.injective_obj_of_injective hE
  have hP := adj.map_injective F hF
  have hZ := z.inverse.injective_obj_of_injective hP
  let e₁ : (Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj ≅ E.obj :=
    (sheafToPresheaf _ _).mapIso (s.unitIso.app E).symm
  let e₂ : (openChart Y).op ⋙ ((Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj) ≅
      (z.inverse.obj (P.obj F)).obj :=
    Functor.isoWhiskerRight (NatIso.op (chartComparison Y)).symm F.obj
  let e := e₂.symm ≪≫ Functor.isoWhiskerLeft (openChart Y).op e₁
  let h := (Presheaf.isSheaf_of_iso_iff (J := J) e).1 (z.inverse.obj (P.obj F)).property
  refine ⟨h, ?_⟩
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf J ModH).preimageIso
    (X := z.inverse.obj (P.obj F)) (Y := (⟨_, h⟩ : Sheaf J ModH)) e) hZ

variable {Y : SmSch}

private def openTerms (T : ThreeValues Y) : HyperModel (zariski Y) (O(Y) ⋙ T.et.val) where
  val := O(Y) ⋙ T.et.val
  unit := 𝟙 _
  isLocal n := ObjectProperty.isLocal_of_isIso _ _
  bounded := by
    obtain ⟨m, hm⟩ := T.et.bounded
    exact ⟨m, fun n hn U => hm n hn ((O(Y)).obj U)⟩
  isSheaf n := (restrictSheafInjective Y ⟨_, T.et.isSheaf n⟩ (T.et.injective n)).choose
  injective n := (restrictSheafInjective Y ⟨_, T.et.isSheaf n⟩ (T.et.injective n)).choose_spec

private theorem zar_sheafify (Y : SmSch) : HasSheafify (zariski Y) ModH :=
  hasSheafifyEssentiallySmallSite.{0} _ _

attribute [local instance] zar_sheafify

/-- A strict morphism over the affine rule recovers the unreduced second
arrow of (I.2.3.1.3) on any choice of the three models. -/
public theorem second_arrow {P B E : SmSchᵒᵖ ⥤ CxH} (T : ThreeValues Y)
    (e : habiroCohomologyComplex ≅ Sp ⋙ P)
    (a : P ⟶ B) (u : P ⟶ E) (m : B ⟶ E) (hm : a ≫ m = u)
    (ha : IsLocalQuasiIso (zariski Y) (Functor.whiskerLeft (O(Y) ⋙ R(Y)) a))
    (b : (O(Y) ⋙ R(Y)) ⋙ B ⟶ T.zar.val) (w : B.obj (op Y) ⟶ limit T.zar.val)
    (hb : Functor.whiskerLeft (O(Y) ⋙ Descent.chartRings Y)
        (e.hom ≫ Functor.whiskerLeft Sp a) ≫ b = T.zar.unit)
    (hw : ∀ U, w ≫ limit.π T.zar.val U =
      B.map (chartMap Y ((openChart Y).obj U.unop)).op ≫ b.app U)
    (c : R(Y) ⋙ E ⟶ T.et.val) (v : E.obj (op Y) ⟶ limit T.et.val)
    (hc : Functor.whiskerLeft (Descent.chartRings Y)
        (e.hom ≫ Functor.whiskerLeft Sp u) ≫ c = T.et.unit)
    (hv : ∀ U, v ≫ limit.π T.et.val (op U) = E.map (chartMap Y U).op ≫ c.app (op U)) :
    Q.map (m.app (op Y)) ≫ Q.map v = Q.map w ≫ T.zariskiToEtale := by
  let r := O(Y) ⋙ R(Y)
  let d : openRule Y ≅ r ⋙ P := Functor.isoWhiskerLeft (O(Y) ⋙ Descent.chartRings Y) e
  let g := Functor.whiskerLeft r m ≫ Functor.whiskerLeft O(Y) c
  have eq : Functor.whiskerLeft r a ≫ g =
      Functor.whiskerLeft r a ≫ (b ≫ T.zarEt) := by
    apply (cancel_epi d.hom).mp
    dsimp only [g]
    rw [← Category.assoc (Functor.whiskerLeft r a), ← Functor.whiskerLeft_comp, hm,
      ← Category.assoc d.hom _ (b ≫ _), Category.assoc d.hom _ (b ≫ _),
      ← Category.assoc _ b, ← Category.assoc d.hom _ T.zarEt]
    rw [Functor.whiskerLeft_comp, Category.assoc] at hb hc
    have eb : d.hom ≫ Functor.whiskerLeft r a ≫ b = T.zar.unit := hb
    rw [eb, T.unit_zarEt, ← hc]
    rfl
  have eq' : Q.map (limMap g) = Q.map (limMap (b ≫ T.zarEt)) :=
    ChartResolution.agree_sections _ ha (openTerms T) _ _ eq
  let t : B.obj (op Y) ⟶ limit (r ⋙ B) :=
    limit.lift _ ((ChartResolution.charts Y B).whisker O(Y))
  have ht : t ≫ limMap b = w := by
    apply limit.hom_ext
    intro U
    dsimp only [t]
    erw [Category.assoc, limMap_π, limit.lift_π_assoc, hw]
    rfl
  have hs : m.app (op Y) ≫ v ≫ limit.pre T.et.val O(Y) = t ≫ limMap g := by
    apply limit.hom_ext
    intro U
    dsimp only [t]
    erw [Category.assoc, Category.assoc, limit.pre_π, hv, Category.assoc, limMap_π,
      limit.lift_π_assoc, ← Category.assoc, ← m.naturality, Category.assoc]
  erw [ThreeValues.zariskiToEtale, ← Category.assoc, Iso.eq_comp_inv]
  change (_ ≫ _) ≫ Q.map (limit.pre T.et.val O(Y)) = _ ≫ Q.map (limMap T.zarEt)
  have eqb : limMap (b ≫ T.zarEt) = limMap b ≫ limMap T.zarEt := lim.map_comp b T.zarEt
  erw [Category.assoc, ← Q.map_comp, ← Q.map_comp, hs, Q.map_comp, eq', ← ht,
    eqb, Q.map_comp, Q.map_comp, Category.assoc]

/- The limit comparison is the dense basis argument of Globalisation/ThreeValues. -/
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

local notation "Zar" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.zariskiTopology)
local notation "BigEt" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.etaleTopology)

/-- Sheafification exists on the smooth Zariski site. -/
public theorem sheafifyZar : HasSheafify Zar ModH := Zariski.sheaf_category.1
/-- Sheafification exists on the smooth étale site. -/
public theorem sheafifyEt : HasSheafify BigEt ModH := site.1

attribute [local instance] sheafifyZar sheafifyEt Zariski.continuous Zariski.lift_cover
  affineOpensCoverDense

section
variable (Y : SmSch)
local notation "F" => (affineOpens Y)
local notation "U" => (opensToEtale Y.obj ⋙ SmoothSite.forget Y)
local notation "K" => (Opens.grothendieckTopology Y.obj)
local notation "P" => (openChart Y ⋙ Scheme.AffineEtale.Spec Y.obj ⋙ SmoothSite.forget Y)

private theorem chartFull : (F).Full := (affineOpensFullyFaithful Y).full
private theorem chartFaithful : (F).Faithful := (affineOpensFullyFaithful Y).faithful

attribute [local instance] chartFull chartFaithful

private def openIso : P ≅ F ⋙ U := Functor.isoWhiskerRight (chartComparison Y) (SmoothSite.forget Y)

private theorem chartContinuous : (P).IsContinuous (zariski Y) Zar := by
  rw [zariskiInduced]
  have : (F ⋙ U).IsContinuous ((F).inducedTopology K) Zar :=
    Functor.isContinuous_comp _ _ _ K _
  exact Functor.isContinuous_of_iso (openIso Y).symm _ _

private theorem chartCocontinuous : (P).IsCocontinuous (zariski Y) Zar := by
  rw [zariskiInduced, ← Functor.restrictedTopology_eq_inducedTopology]
  have : (F ⋙ U).IsCocontinuous ((F).restrictedTopology K) Zar :=
    isCocontinuous_comp _ _ _ K
  exact Functor.IsCocontinuous.of_iso (openIso Y).symm

attribute [local instance] chartContinuous chartCocontinuous

private theorem on_opens {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z) (h : (Zar).W f) :
    (zariski Y).W (Functor.whiskerLeft (O(Y) ⋙ R(Y)) f) := by
  have (D : (AffOpens Y)ᵒᵖ ⥤ ModH) : (P).op.HasPointwiseRightKanExtension D := by
    intro j
    infer_instance
  let e := (P).pushforwardContinuousSheafificationCompatibility ModH (zariski Y) Zar
  rw [GrothendieckTopology.W_iff] at h ⊢
  exact (NatIso.isIso_map_iff e f).mpr
    (Functor.map_isIso ((P).sheafPushforwardContinuous ModH (zariski Y) Zar)
      ((presheafToSheaf Zar ModH).map f))

private theorem on_injectives (I : Sheaf Zar ModH) (hi : Injective I) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((O(Y) ⋙ R(Y)) ⋙ I.obj),
      Injective (⟨_, h⟩ : Sheaf (zariski Y) ModH) := by
  rw [zariskiInduced]
  let e := (F).sheafInducedTopologyEquivOfIsCoverDense K ModH
  let D := ((U).sheafPushforwardContinuous ModH K Zar).obj I
  let E := e.inverse.obj D
  let b : E.obj ≅ (O(Y) ⋙ R(Y)) ⋙ I.obj :=
    Functor.isoWhiskerRight (NatIso.op (openIso Y)) I.obj
  have h := (Presheaf.isSheaf_of_iso_iff (J := (F).inducedTopology K) b).mp E.property
  refine ⟨h, ?_⟩
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf _ ModH).preimageIso
    (X := E) (Y := (⟨_, h⟩ : Sheaf _ ModH)) b)
    (e.inverse.injective_obj_of_injective (Zariski.opens_injective Y I hi))

/-- The restriction cone on all affine opens computes sections of a smooth Zariski sheaf. -/
public theorem on_sections (I : Sheaf Zar ModH) :
    IsIso (limit.lift _ ((ChartResolution.charts Y I.obj).whisker O(Y))) := by
  let H := (U).op ⋙ I.obj
  let e : (O(Y) ⋙ R(Y)) ⋙ I.obj ≅ (F).op ⋙ H :=
    Functor.isoWhiskerRight (NatIso.op (openIso Y)).symm I.obj
  let t := limit.lift _ ((ChartResolution.charts Y I.obj).whisker O(Y))
  let g : (U).obj ⊤ ⟶ Y := ObjectProperty.homMk Y.obj.topIso.hom
  have : IsIso (Descent.smoothSchemes.ι.map g) := Y.obj.topIso.isIso_hom
  have : IsIso g := isIso_of_reflects_iso g Descent.smoothSchemes.ι
  have ht : IsIso (limit.π H (op ⊤)) := (limit.isLimit H).isIso_π_app_of_isInitial _ isTerminalTop.op
  have hu : IsIso (limit.pre H (F).op) :=
    isIso_limitPre_dense K _ H (((U).sheafPushforwardContinuous ModH K Zar).obj I).property
  let a := I.obj.map g.op ≫ inv (limit.π H (op ⊤))
  have ha : t ≫ limMap e.hom = a ≫ limit.pre H (F).op := by
    apply limit.hom_ext
    intro V
    let p : V.unop.val ⟶ (⊤ : Y.obj.Opens) := homOfLE le_top
    have hp : a ≫ limit.π H ((F).op.obj V) = I.obj.map (((U).map p) ≫ g).op := by
      have h := limit.w H p.op
      change a ≫ limit.π H (op V.unop.val) = _
      have he : a ≫ limit.π H (op ⊤) = I.obj.map g.op := by
        dsimp only [a]
        erw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      erw [← h, ← Category.assoc, he]
      exact (I.obj.map_comp _ _).symm
    dsimp only [t]
    erw [Category.assoc, limMap_π, limit.lift_π_assoc, Category.assoc,
      limit.pre_π, hp]
    change I.obj.map _ ≫ I.obj.map (((openIso Y).inv.app V.unop).op) = _
    erw [← I.obj.map_comp]
    apply congrArg I.obj.map
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact V.unop.property.isoSpec_hom_fromSpec.trans (Y.obj.homOfLE_ι p.le).symm
  have : IsIso (limMap e.hom) := lim.map_isIso e.hom
  change IsIso t
  rw [← isIso_comp_right_iff t (limMap e.hom), ha]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' (I.obj.map_isIso g.op)
    (show IsIso (inv (limit.π H (op ⊤))) by infer_instance)) hu

end

private theorem mono_lift {C : Type*} [Category.{0} C] (K : GrothendieckTopology C)
    [HasSheafify K ModH] (V : Cᵒᵖ ⥤ SmSchᵒᵖ)
    (test : ∀ {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z), (Zar).W f → K.W (Functor.whiskerLeft V f))
    {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z) (h : Mono ((presheafToSheaf Zar ModH).map f)) :
    Mono ((presheafToSheaf K ModH).map (Functor.whiskerLeft V f)) := by
  let L := presheafToSheaf Zar ModH
  let W := (Functor.whiskeringLeft _ _ ModH).obj V
  let T := presheafToSheaf K ModH
  have hz := ((Preadditive.mono_iff_isZero_kernel _).mp h).of_iso (PreservesKernel.iso L f)
  have ht : (Zar).W (0 : kernel f ⟶ kernel f) := by
    rw [GrothendieckTopology.W_iff, Functor.map_zero, isIsoZero_iff_source_target_isZero]
    exact ⟨hz, hz⟩
  have hw : IsIso (T.map (W.map (0 : kernel f ⟶ kernel f))) :=
    (GrothendieckTopology.W_iff _ _).mp (test _ ht)
  rw [W.map_zero, T.map_zero, isIsoZero_iff_source_target_isZero] at hw
  change Mono (T.map (W.map f))
  rw [Preadditive.mono_iff_isZero_kernel]
  exact hw.1.of_iso ((PreservesKernel.iso T (W.map f)).symm ≪≫
    T.mapIso (PreservesKernel.iso W f).symm)

private theorem zar_etale {X Z : SmSchᵒᵖ ⥤ ModH} (f : X ⟶ Z) (h : (Zar).W f) :
    (BigEt).W f := fun D hd => h D (hd.of_le Zariski.le_etale)

section
variable {P : SmSchᵒᵖ ⥤ CxH} (B : HyperModel Zar P)

/-- A monic resolution for the Zariski topology maps strictly under the
input into any étale injective resolution. -/
public theorem change_topology
    (hb : ∀ n, Mono ((presheafToSheaf Zar ModH).map
      (Functor.whiskerRight B.unit (HomologicalComplex.eval _ _ n))))
    (E : HyperModel BigEt P) :
    ∃ m : B.val ⟶ E.val, B.unit ≫ m = E.unit := by
  refine ChartResolution.factor_mono _ (fun n => zar_etale _ (B.isLocal n)) ?_ E
  intro n
  exact mono_lift BigEt (𝟭 _) (fun f h => zar_etale f h) _ (hb n)

private def openResolution (Y : SmSch) :
    HyperModel (zariski Y) ((O(Y) ⋙ R(Y)) ⋙ P) where
  val := (O(Y) ⋙ R(Y)) ⋙ B.val
  unit := Functor.whiskerLeft (O(Y) ⋙ R(Y)) B.unit
  isLocal n := on_opens Y _ (B.isLocal n)
  isSheaf n := (on_injectives Y ⟨_, B.isSheaf n⟩ (B.injective n)).choose
  injective n := (on_injectives Y ⟨_, B.isSheaf n⟩ (B.injective n)).choose_spec
  bounded := by
    obtain ⟨d, hd⟩ := B.bounded
    exact ⟨d, fun n hn V => hd n hn ((O(Y) ⋙ R(Y)).obj V)⟩

private theorem section_iso (Y : SmSch) :
    IsIso (limit.lift _ ((ChartResolution.charts Y B.val).whisker O(Y))) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let L := (O(Y) ⋙ R(Y)) ⋙ B.val
  let A := HomologicalComplex.eval ModH upZ n
  let e := preservesLimitIso A L
  let I : Sheaf Zar ModH := ⟨_, B.isSheaf n⟩
  let f := limit.lift _ ((ChartResolution.charts Y B.val).whisker O(Y))
  have he : A.map f ≫ e.hom =
      limit.lift _ ((ChartResolution.charts Y I.obj).whisker O(Y)) := by
    apply limit.hom_ext
    intro V
    dsimp only [f]
    erw [Category.assoc, preservesLimitIso_hom_π, ← A.map_comp, limit.lift_π, limit.lift_π]
    rfl
  change IsIso (A.map f)
  rw [← isIso_comp_right_iff _ e.hom, he]
  exact on_sections Y I

/-- Strict comparison with any model on affine opens, under the given
affine rule and with quasi-isomorphisms on opens and on sections. -/
public theorem open_comparison_pointwise
    (hb : ∀ n, Mono ((presheafToSheaf Zar ModH).map
      (Functor.whiskerRight B.unit (HomologicalComplex.eval _ _ n))))
    (e : habiroCohomologyComplex ≅ Sp ⋙ P)
    (Y : SmSch) (M : HyperModel (zariski Y) (openRule Y)) :
    ∃ (b : (O(Y) ⋙ R(Y)) ⋙ B.val ⟶ M.val) (w : B.val.obj (op Y) ⟶ limit M.val),
      Functor.whiskerLeft (O(Y) ⋙ Descent.chartRings Y)
        (e.hom ≫ Functor.whiskerLeft Sp B.unit) ≫ b = M.unit ∧ QuasiIso w ∧ (∀ V, QuasiIso (b.app V)) ∧
      ∀ V, w ≫ limit.π M.val V =
        B.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V := by
  let r := O(Y) ⋙ R(Y)
  let d : openRule Y ≅ r ⋙ P := Functor.isoWhiskerLeft (O(Y) ⋙ Descent.chartRings Y) e
  let N : HyperModel (zariski Y) (r ⋙ P) := {
    val := M.val
    isSheaf := M.isSheaf
    injective := M.injective
    bounded := M.bounded
    unit := d.inv ≫ M.unit
    isLocal := fun n => by
      rw [Functor.whiskerRight_comp]
      exact (zariski Y).W.comp_mem _ _ (ObjectProperty.isLocal_of_isIso _ _) (M.isLocal n) }
  have hm (n : ℤ) : Mono ((presheafToSheaf (zariski Y) ModH).map
      (Functor.whiskerRight (openResolution B Y).unit (HomologicalComplex.eval _ _ n))) :=
    mono_lift (zariski Y) r (on_opens Y) _ (hb n)
  obtain ⟨b, he, hbq, hq⟩ := ChartResolution.strict_comparison (openResolution B Y) N hm
  let a : B.val.obj (op Y) ⟶ limit (openResolution B Y).val :=
    limit.lift _ ((ChartResolution.charts Y B.val).whisker O(Y))
  have : IsIso a := section_iso B Y
  refine ⟨b, a ≫ limMap b, ?_, ?_, hbq, ?_⟩
  · erw [Functor.whiskerLeft_comp, Category.assoc]
    change d.hom ≫ (openResolution B Y).unit ≫ b = M.unit
    rw [he]
    exact d.hom_inv_id_assoc M.unit
  · exact inferInstanceAs (QuasiIso (a ≫ limMap b))
  · intro V
    dsimp only [a]
    erw [Category.assoc, limMap_π, limit.lift_π_assoc]
    rfl

/-- Strict comparison with any model on affine opens, under the given
affine rule and with the actual restriction maps on sections. -/
public theorem open_comparison
    (hb : ∀ n, Mono ((presheafToSheaf Zar ModH).map
      (Functor.whiskerRight B.unit (HomologicalComplex.eval _ _ n))))
    (e : habiroCohomologyComplex ≅ Sp ⋙ P)
    (Y : SmSch) (M : HyperModel (zariski Y) (openRule Y)) :
    ∃ (b : (O(Y) ⋙ R(Y)) ⋙ B.val ⟶ M.val) (w : B.val.obj (op Y) ⟶ limit M.val),
      Functor.whiskerLeft (O(Y) ⋙ Descent.chartRings Y)
        (e.hom ≫ Functor.whiskerLeft Sp B.unit) ≫ b = M.unit ∧ QuasiIso w ∧
      ∀ V, w ≫ limit.π M.val V =
        B.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V := by
  obtain ⟨b,w,hu,hw,_,hπ⟩ := open_comparison_pointwise B hb e Y M
  exact ⟨b,w,hu,hw,hπ⟩

/-- The Zariski unit remains a local quasi-isomorphism on the affine opens. -/
public theorem local_open (Y : SmSch) : IsLocalQuasiIso (zariski Y)
    (Functor.whiskerLeft (O(Y) ⋙ R(Y)) B.unit) := (openResolution B Y).isLocal

end

section Raw

local notation "Sm" => smoothRings.FullSubcategory
local notation "Raw(" Y ")" => HyperModel ⊥ (chartRule Y)

private theorem bottom_iso (M : Raw(Y)) (V : Y.obj.AffineEtaleᵒᵖ) :
    IsIso (Q.map (M.unit.app V)) := by
  rw [isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH upZ n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (M.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).mp h V

private def terminalChart (A : Sm) (e : Y.obj ≅ Spec A.obj) :
    IsTerminal (Scheme.AffineEtale.mk e.inv) := by
  refine IsTerminal.ofUniqueHom (fun V =>
    MorphismProperty.CostructuredArrow.homMk (Scheme.Spec.preimage (V.hom ≫ e.hom))
      trivial ?_) ?_
  · erw [Functor.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro V f
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Scheme.Spec.map_injective
    have h : Scheme.Spec.map f.left ≫ e.inv = V.hom := f.w
    exact ((cancel_mono e.inv).mp (h.trans (by
      erw [Functor.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id])))

/-- Evaluate a diagram resolution at the terminal chart of an affine scheme. -/
public def affine_value (M : Raw(Y)) (A : Sm) (e : Y.obj ≅ Spec A.obj) :
    M.sections ≅ Q.obj (habiroCohomologyComplex.obj A) :=
  let V := op (Scheme.AffineEtale.mk e.inv)
  have : IsIso (limit.π M.val V) := (limit.isLimit M.val).isIso_π_app_of_isInitial _
    (terminalChart A e).op
  @asIso _ _ _ _ _ (Q.map_isIso (limit.π M.val V)) ≪≫
    (@asIso _ _ _ _ _ (bottom_iso M V)).symm

private theorem raw_local (M : Raw(Y)) :
    IsLocalQuasiIso (zariski Y) (Functor.whiskerLeft O(Y) M.unit) := by
  intro n
  have : IsIso (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH upZ n)) :=
    (ObjectProperty.isLocal_iff_isIso _ _ (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp
      (M.isLocal n)
  have : IsIso (Functor.whiskerRight (Functor.whiskerLeft O(Y) M.unit)
      (HomologicalComplex.homologyFunctor ModH upZ n)) :=
    inferInstanceAs (IsIso (Functor.whiskerLeft O(Y)
      (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH upZ n))))
  exact ObjectProperty.isLocal_of_isIso _ _

private theorem bottom_mono {C : Type 1} [Category.{0} C]
    [HasSheafify (⊥ : GrothendieckTopology C) ModH] {X Z : Cᵒᵖ ⥤ ModH} (f : X ⟶ Z)
    (h : Mono ((presheafToSheaf ⊥ ModH).map f)) : Mono f := by
  let u := (sheafificationAdjunction (⊥ : GrothendieckTopology C) ModH).unit
  have : IsIso (u.app X) := isIso_toSheafify _ (Presheaf.isSheaf_bot _)
  have h' : Mono (f ≫ u.app Z) := by
    rw [← Functor.id_map f, u.naturality]
    have : Mono ((sheafToPresheaf (⊥ : GrothendieckTopology C) ModH).map
        ((presheafToSheaf ⊥ ModH).map f)) := inferInstance
    exact mono_comp (u.app X) ((sheafToPresheaf ⊥ ModH).map ((presheafToSheaf ⊥ ModH).map f))
  exact mono_of_mono f (u.app Z)

private theorem raw_has (Y : SmSch) :
    ∃ M : Raw(Y), ∀ n, Mono (Functor.whiskerRight M.unit (HomologicalComplex.eval _ _ n)) := by
  let L : GrothendieckTopology Y.obj.AffineEtale := ⊥
  have : HasSheafify L ModH := hasSheafifyEssentiallySmallSite.{0} _ _
  have : IsGrothendieckAbelian.{0} (Sheaf L ModH) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall L ModH
  have h (n : ℤ) (hn : n < -1) (V : Y.obj.AffineEtaleᵒᵖ) :
      IsZero (((chartRule Y).obj V).X n) := by
    let K := (totalComplex habiroData ((Descent.chartRings Y).obj V)).extend
      ComplexShape.embeddingUpNat
    have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) :=
      cyclotomicCompletionComplex_isStrictlyGE K 0
    exact (cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn
  obtain ⟨M, hM⟩ := ChartResolution.resolve_mono L (chartRule Y) (-1) h
  exact ⟨M, fun n => bottom_mono _ (hM n)⟩

private theorem raw_compare (M : Raw(Y))
    (h : ∀ n, Mono (Functor.whiskerRight M.unit (HomologicalComplex.eval _ _ n)))
    (T : ThreeValues Y) :
    ∃ (c : M.val ⟶ T.site.val) (i : M.sections ≅ T.site.sections),
      M.unit ≫ c = T.site.unit ∧ i.hom = sectionsMap c ∧
      ∀ (A : Sm) (e : Y.obj ≅ Spec A.obj), let V := op (Scheme.AffineEtale.mk e.inv)
      (affine_value M A e).hom ≫ Q.map (T.site.unit.app V) =
        i.hom ≫ Q.map (limit.π T.site.val V) := by
  have : HasSheafify (⊥ : GrothendieckTopology Y.obj.AffineEtale) ModH :=
    hasSheafifyEssentiallySmallSite.{0} _ _
  have : HasLimitsOfShape Y.obj.AffineEtaleᵒᵖ ModH :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  obtain ⟨c, hc,_, hq⟩ := ChartResolution.strict_comparison M T.site
    (fun n => by have := h n; infer_instance)
  have hi : IsIso (Q.map (limMap c)) := (isIso_Q_map_iff_quasiIso _ _).mpr hq
  refine ⟨c, @asIso _ _ _ _ _ hi, hc, rfl, ?_⟩
  intro A e V
  have := bottom_iso M V
  change (Q.map (limit.π M.val V) ≫ inv (Q.map (M.unit.app V))) ≫
    Q.map (T.site.unit.app V) = Q.map (limMap c) ≫ Q.map (limit.π T.site.val V)
  rw [← hc, NatTrans.comp_app, Q.map_comp, Category.assoc, IsIso.inv_hom_id_assoc,
    ← Q.map_comp, ← Q.map_comp, limMap_π]

private theorem raw_lift {P : SmSchᵒᵖ ⥤ CxH} (B : HyperModel Zar P)
    (e : habiroCohomologyComplex ≅ Sp ⋙ P) (M : Raw(Y))
    (h : ∀ n, Mono (Functor.whiskerRight M.unit (HomologicalComplex.eval _ _ n))) :
    ∃ a : O(Y) ⋙ M.val ⟶ (O(Y) ⋙ R(Y)) ⋙ B.val,
      Functor.whiskerLeft O(Y) M.unit ≫ a =
        Functor.whiskerLeft (O(Y) ⋙ Descent.chartRings Y)
          (e.hom ≫ Functor.whiskerLeft Sp B.unit) := by
  let d : openRule Y ≅ (O(Y) ⋙ R(Y)) ⋙ P :=
    Functor.isoWhiskerLeft (O(Y) ⋙ Descent.chartRings Y) e
  let N := openResolution B Y
  let D : HyperModel (zariski Y) (openRule Y) := {
    val := N.val
    isSheaf := N.isSheaf
    injective := N.injective
    bounded := N.bounded
    unit := d.hom ≫ N.unit
    isLocal := fun n => by
      rw [Functor.whiskerRight_comp]
      exact (zariski Y).W.comp_mem _ _ (ObjectProperty.isLocal_of_isIso _ _) (N.isLocal n) }
  rw [Functor.whiskerLeft_comp]
  refine ChartResolution.factor_mono _ (raw_local M) ?_ D
  intro n
  have := h n
  let t := Functor.whiskerRight M.unit (HomologicalComplex.eval _ _ n)
  have : Mono (Functor.whiskerLeft O(Y) t) :=
    (NatTrans.mono_iff_mono_app _).mpr fun V => (NatTrans.mono_iff_mono_app t).mp (h n) _
  exact (presheafToSheaf (zariski Y) ModH).map_mono (Functor.whiskerLeft O(Y) t)

/-- At a fixed scheme the raw value is computed by a single diagram
resolution. Its map to the global Zariski model is independent of the
chosen three models, also under evaluation at terminal affine charts. -/
public theorem first_arrow {P : SmSchᵒᵖ ⥤ CxH} (B : HyperModel Zar P)
    (e : habiroCohomologyComplex ≅ Sp ⋙ P) (Y : SmSch) :
    ∃ (M : Raw(Y)) (v : M.sections ⟶ Q.obj (B.val.obj (op Y))),
    ∀ (T : ThreeValues Y)
      (b : (O(Y) ⋙ R(Y)) ⋙ B.val ⟶ T.zar.val) (w : B.val.obj (op Y) ⟶ limit T.zar.val),
      Functor.whiskerLeft (O(Y) ⋙ Descent.chartRings Y)
        (e.hom ≫ Functor.whiskerLeft Sp B.unit) ≫ b = T.zar.unit →
      (∀ V, w ≫ limit.π T.zar.val V =
        B.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V) →
      ∃ i : M.sections ≅ T.site.sections, v ≫ Q.map w = i.hom ≫ T.siteToZariski ∧
        ∀ (A : Sm) (d : Y.obj ≅ Spec A.obj), let V := op (Scheme.AffineEtale.mk d.inv)
        (affine_value M A d).hom ≫ Q.map (T.site.unit.app V) =
          i.hom ≫ Q.map (limit.π T.site.val V) := by
  obtain ⟨M, hM⟩ := raw_has Y
  obtain ⟨a, ha⟩ := raw_lift B e M hM
  let t := limit.lift _ ((ChartResolution.charts Y B.val).whisker O(Y))
  have : IsIso t := section_iso B Y
  let v := sectionsRestrict (openChart Y) M.val ≫ sectionsMap a ≫ Q.map (inv t)
  refine ⟨M, v, ?_⟩
  intro T b w hb hw
  obtain ⟨c, hc, hu, hi, he⟩ := raw_compare M hM T
  refine ⟨hc, ?_, he⟩
  let k := Functor.whiskerLeft O(Y) c
  have eq : Functor.whiskerLeft O(Y) M.unit ≫ (a ≫ b) =
      Functor.whiskerLeft O(Y) M.unit ≫ (k ≫ T.siteZar) := by
    erw [← Category.assoc, ha, hb, ← Category.assoc]
    dsimp only [k]
    erw [← Functor.whiskerLeft_comp, hu, T.unit_siteZar]
  have eq' : sectionsMap (a ≫ b) = sectionsMap (k ≫ T.siteZar) :=
    ChartResolution.agree_sections _ (raw_local M) T.zar _ _ eq
  have ht : t ≫ limMap b = w := by
    apply limit.hom_ext
    intro V
    dsimp only [t]
    erw [Category.assoc, limMap_π, limit.lift_π_assoc, hw]
    rfl
  have hl : limMap c ≫ limit.pre T.site.val O(Y) = limit.pre M.val O(Y) ≫ limMap k := by
    apply limit.hom_ext
    intro V
    rw [Category.assoc, limit.pre_π, limMap_π, Category.assoc, limMap_π, limit.pre_π_assoc]
    rfl
  have hk : Q.map (limMap a ≫ limMap b) = Q.map (limMap k ≫ limMap T.siteZar) := by
    have el : limMap (a ≫ b) = limMap a ≫ limMap b := lim.map_comp a b
    have er : limMap (k ≫ T.siteZar) = limMap k ≫ limMap T.siteZar := lim.map_comp k T.siteZar
    rw [← el, ← er]
    exact eq'
  rw [hi]
  change (Q.map (limit.pre M.val O(Y)) ≫ Q.map (limMap a) ≫ Q.map (inv t)) ≫ Q.map w =
    Q.map (limMap c) ≫ Q.map (limit.pre T.site.val O(Y)) ≫ Q.map (limMap T.siteZar)
  erw [Category.assoc, Category.assoc, ← Q.map_comp, ← ht, IsIso.inv_hom_id_assoc,
    ← Q.map_comp, hk, ← Category.assoc (Q.map (limMap c)), ← Q.map_comp (limMap c), hl,
    Q.map_comp, Q.map_comp, Category.assoc]

end Raw
end Masullo.Complete.UncompletedCrystalline.SmoothSite
