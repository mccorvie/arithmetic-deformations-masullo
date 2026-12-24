module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ZariskiCharts
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.RawSite_Imports

/-! # Pullbacks on the first term of (I.2.3.1.3)

Composition with a scheme map can take an étale chart outside the chart
category. Use the global algebra on all smooth schemes and the Chapter 2
comparison with the raw limit. Its map to a fixed Zariski resolution
extends from the smooth affine basis by density.

To identify that map with the specified arrow, use a triple whose Zariski
model is the restriction of the fixed resolution. After restriction to
opens the two lifts agree up to homotopy. Transport along the resulting
isomorphisms gives the pullbacks and their affine evaluation formula.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.RawSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation DerivedCategory
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.Complete.CrystallineSite.Comparison

attribute [local instance] HasDerivedCategory.standard SmoothSite.sheafifyZar SmoothSite.sheafifyEt
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "O(" Y ")" => (Functor.op (openChart Y))
local notation "upZ" => ComplexShape.up ℤ
local notation "CxH" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "R(" Y ")" => (Descent.chartRings Y ⋙ Sp)
local notation "Zar" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.zariskiTopology)
local notation "BigEt" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.etaleTopology)
local notation "Rule(" Y ")" => (Functor.op (openChart Y) ⋙ Descent.chartRings Y)
local notation "Raw(" Y ")" => HyperModel ⊥ (chartRule Y)
open Masullo.ADII.Scholze Masullo.ADII.Higher
open Replacement (asComplex)
local notation "HabC" => habiroCohomologyComplex
local notation "ι" => Descent.smoothSchemes.ι
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Global" => (Functor.op ι ⋙ globalAlgebra ⋙ Ev)
local notation "Common" => (Hab.commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro ⋙ Ev)

private def fromAffine : Common ⟶ Sp ⋙ Global :=
  Functor.whiskerRight affineMap Ev

private def toAffine : Common ⟶ HabC :=
  Functor.whiskerLeft (Hab.commonFunctor habiroData) (RelativeAlgebra.toAlternating Habiro) ≫
    habiroCohomologyComplexUnit

private theorem from_weak (A : Sm) : QuasiIso (fromAffine.app A) := affineMap_weak A

private theorem to_weak (A : Sm) : QuasiIso (toAffine.app A) :=
  quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_toAlternating_app Habiro _)
    (hφ' := actual_unit A)

section Lifting

private def ff : smoothSpec.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := Descent.smoothSchemes.ι)
    (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)

private theorem full : smoothSpec.Full := ff.full
private theorem faithful : smoothSpec.Faithful := ff.faithful

attribute [local instance] full faithful Flabby.dense

private theorem affine_terms (I : Sheaf Zar ModH) (hi : Injective I) :
    Injective (Sp ⋙ I.obj) := by
  let G := ModuleCat.uliftFunctor.{1,0} Habiro
  let V := (Functor.whiskeringRight Sm _ _).obj G
  have h := AffineRestriction.dense_local smoothSpec Zar G I hi
  apply V.injective_of_map_injective
  exact (opOpEquivalence Sm).congrLeft.functor.injective_obj_of_injective h.injective

private theorem extend_map {G : SmSchᵒᵖ ⥤ CxH} {P : SmSchᵒᵖ ⥤ CxH}
    (B : HyperModel Zar P) (f : Sp ⋙ G ⟶ Sp ⋙ B.val) :
    ∃ a : G ⟶ B.val, Functor.whiskerLeft Sp a = f := by
  choose g hg using fun n : ℤ => (Flabby.affine_maps _ (B.isSheaf n)
    (G ⋙ HomologicalComplex.eval _ _ n)).surjective ((asComplex.map f).f n)
  let t : asComplex.obj G ⟶ asComplex.obj B.val := {
    f := g
    comm' i j _ := by
      apply (Flabby.affine_maps _ (B.isSheaf j) _).injective
      erw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, hg, hg]
      exact (asComplex.map f).comm i j }
  refine ⟨HomologicalComplex.complexOfFunctorsToFunctorToComplex.map t, ?_⟩
  exact NatTrans.ext (funext fun A => HomologicalComplex.hom_ext _ _ fun n =>
    NatTrans.congr_app (hg n) A)

private theorem lift {J : Type 1} [Category.{0} J] {D E K : J ⥤ CxH}
    (a : D ⟶ E) (ha : ∀ x, QuasiIso (a.app x)) (b : D ⟶ K)
    (h : (asComplex.obj K).IsKInjective) :
    ∃ f : E ⟶ K, Nonempty (Homotopy (asComplex.map a ≫ asComplex.map f) (asComplex.map b)) := by
  have : QuasiIso (asComplex.map a) := (HomologicalComplex.quasiIso_iff_evaluation _).mpr ha
  obtain ⟨g,hg⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (asComplex.map a) (asComplex.map b)).1
  exact ⟨HomologicalComplex.complexOfFunctorsToFunctorToComplex.map g, hg⟩

variable {P : SmSchᵒᵖ ⥤ CxH} (e : HabC ≅ Sp ⋙ P) (B : HyperModel Zar P)

local notation "unitB" => (e.hom ≫ Functor.whiskerLeft Sp B.unit)

private theorem global_lift :
    ∃ a : Global ⟶ B.val, Nonempty (Homotopy
      (asComplex.map fromAffine ≫ asComplex.map (Functor.whiskerLeft Sp a))
      (asComplex.map (toAffine ≫ unitB))) := by
  obtain ⟨b,hb⟩ := B.bounded
  have hi := Replacement.kInjective (Sp ⋙ B.val) b (fun n hn x => hb n hn _)
    (fun n => affine_terms ⟨_, B.isSheaf n⟩ (B.injective n))
  obtain ⟨f,hf⟩ := lift fromAffine from_weak (toAffine ≫ unitB) hi
  obtain ⟨a, ha⟩ := extend_map (G := Global) B f
  exact ⟨a, by rw [ha]; exact hf⟩

end Lifting

section Models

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
attribute [local instance] affineOpensCoverDense SmoothSite.Zariski.continuous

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
    (e.inverse.injective_obj_of_injective (SmoothSite.Zariski.opens_injective Y I hi))

private theorem on_sections (I : Sheaf Zar ModH) :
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
variable {P : SmSchᵒᵖ ⥤ CxH} (B : HyperModel Zar P)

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

variable (e : HabC ≅ Sp ⋙ P) (Y : SmSch)
local notation "unitB" => (e.hom ≫ Functor.whiskerLeft Sp B.unit)

private def openModel : HyperModel (zariski Y) (openRule Y) where
  val := (O(Y) ⋙ R(Y)) ⋙ B.val
  unit := Functor.whiskerLeft Rule(Y) unitB
  isLocal n := by
    erw [Functor.whiskerLeft_comp, Functor.whiskerRight_comp]
    let d : openRule Y ≅ (O(Y) ⋙ R(Y)) ⋙ P := Functor.isoWhiskerLeft Rule(Y) e
    exact (zariski Y).W.comp_mem _ _ (ObjectProperty.isLocal_of_isIso _ (Functor.whiskerRight d.hom _))
      (SmoothSite.local_open B Y n)
  isSheaf n := (on_injectives Y ⟨_, B.isSheaf n⟩ (B.injective n)).choose
  injective n := (on_injectives Y ⟨_, B.isSheaf n⟩ (B.injective n)).choose_spec
  bounded := by
    obtain ⟨d, hd⟩ := B.bounded
    exact ⟨d, fun n hn V => hd n hn ((O(Y) ⋙ R(Y)).obj V)⟩

private theorem etale_model :
    ∃ (E : HyperModel Et(Y) (chartRule Y)) (v : (openModel B e Y).val ⟶ O(Y) ⋙ E.val),
      (openModel B e Y).unit ≫ v = Functor.whiskerLeft O(Y) E.unit := by
  obtain ⟨d, hd⟩ := B.bounded
  let K := R(Y) ⋙ B.val
  have : HasSheafify Et(Y) ModH := hasSheafifyEssentiallySmallSite.{0} _ _
  have : IsGrothendieckAbelian.{0} (Sheaf Et(Y) ModH) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  obtain ⟨E, _⟩ := ChartResolution.resolve_mono Et(Y) K d (fun n hn U => hd n hn _)
  let c := Functor.whiskerLeft (Descent.chartRings Y) unitB
  have hc : IsLocalQuasiIso Et(Y) c := by
    intro n
    dsimp only [c]
    rw [Functor.whiskerLeft_comp, Functor.whiskerRight_comp]
    refine Et(Y).W.comp_mem _ _ (ObjectProperty.isLocal_of_isIso _ _) ?_
    have hl : (BigEt).W (Functor.whiskerRight B.unit
        (HomologicalComplex.homologyFunctor ModH upZ n)) :=
      fun D hD => B.isLocal n D (hD.of_le SmoothSite.Zariski.le_etale)
    exact (SmoothSite.site.2.2.detect _).mp hl Y
  let M : HyperModel Et(Y) (chartRule Y) := {
    val := E.val
    unit := c ≫ E.unit
    isSheaf := E.isSheaf
    injective := E.injective
    bounded := E.bounded
    isLocal := fun n => by
      erw [Functor.whiskerRight_comp]
      exact Et(Y).W.comp_mem _ _ (hc n) (E.isLocal n) }
  exact ⟨M, Functor.whiskerLeft O(Y) E.unit, (Functor.whiskerLeft_comp O(Y) c E.unit).symm⟩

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

private theorem unit_weak (M : Raw(Y)) (x : Y.obj.AffineEtaleᵒᵖ) : QuasiIso (M.unit.app x) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH upZ n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (M.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).mp h x

/-- A triple with a strict comparison under the affine rule, for which
the section map of the chosen Zariski resolution is an isomorphism. -/
private theorem model :
    ∃ (T : ThreeValues Y) (b : (Rule(Y) ⋙ Sp) ⋙ B.val ⟶ T.zar.val)
      (w : B.val.obj (op Y) ⟶ limit T.zar.val),
      Functor.whiskerLeft Rule(Y) unitB ≫ b = T.zar.unit ∧
      (∀ V, w ≫ limit.π T.zar.val V =
        B.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V) ∧
      IsIso w := by
  obtain ⟨E, v, hv⟩ := etale_model B e Y
  obtain ⟨M, hm⟩ := raw_has Y
  let Z := openModel B e Y
  let u := Functor.whiskerLeft O(Y) M.unit
  have hu : IsLocalQuasiIso (zariski Y) u := by
    intro n
    have : IsIso (Functor.whiskerRight u (HomologicalComplex.homologyFunctor ModH upZ n)) :=
      (NatTrans.isIso_iff_isIso_app _).mpr fun x =>
        (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp
          (unit_weak Y M ((O(Y)).obj x)) n)
    exact ObjectProperty.isLocal_of_isIso _ _
  have : HasSheafify (zariski Y) ModH := hasSheafifyEssentiallySmallSite.{0} _ _
  have h (n : ℤ) : Mono (Functor.whiskerRight u (HomologicalComplex.eval _ _ n)) :=
    (NatTrans.mono_iff_mono_app _).mpr fun V =>
      (NatTrans.mono_iff_mono_app _).mp (hm n) ((O(Y)).obj V)
  obtain ⟨a, ha⟩ := ChartResolution.factor_mono u hu
    (fun n => (presheafToSheaf (zariski Y) ModH).map_mono _) Z
  let T : ThreeValues Y := ⟨M, Z, E, a, ha, v, hv⟩
  let w := limit.lift _ ((ChartResolution.charts Y B.val).whisker O(Y))
  refine ⟨T, 𝟙 _, w, Category.comp_id _, fun V => ?_, section_iso B Y⟩
  exact (limit.lift_π ((ChartResolution.charts Y B.val).whisker O(Y)) V).trans (Category.comp_id _).symm

end Models

section Compare

private theorem sections_eq {J : Type} [Category.{0} J] [HasLimitsOfShape J ModH]
    [HasLimitsOfShape J CxH] {F G : J ⥤ CxH} {f g : F ⟶ G}
    (h : Homotopy (asComplex.map f) (asComplex.map g)) :
    Q.map (limMap f) = Q.map (limMap g) := by
  let L : (J ⥤ ModH) ⥤ ModH := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let E := L.mapHomologicalComplex upZ
  let e (K : J ⥤ CxH) : limit K ≅ E.obj (asComplex.obj K) :=
    (limit.isLimit K).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval K)
  have hn (v : F ⟶ G) :
      limMap v ≫ (e G).hom = (e F).hom ≫ E.map (asComplex.map v) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH upZ n)).hom.naturality v
  rw [← cancel_mono (Q.map (e G).hom), ← Q.map_comp, ← Q.map_comp, hn, hn, Q.map_comp,
    Q.map_comp, Q_map_eq_of_homotopy _ (L.mapHomotopy h)]

private def whisker {J : Type 1} {K : Type} [Category.{0} J] [Category.{0} K] (u : K ⥤ J)
    {F G : J ⥤ CxH} {f g : F ⟶ G} (h : Homotopy (asComplex.map f) (asComplex.map g)) :
    Homotopy (asComplex.map (Functor.whiskerLeft u f)) (asComplex.map (Functor.whiskerLeft u g)) :=
  ((Functor.whiskeringLeft _ _ ModH).obj u).mapHomotopy h

private theorem unit_eq {J : Type 1} [Category.{0} J] {F G K : J ⥤ CxH}
    {a : F ⟶ G} {f : G ⟶ K} {g : F ⟶ K}
    (h : Homotopy (asComplex.map a ≫ asComplex.map f) (asComplex.map g)) (x : J) :
    Q.map (a.app x) ≫ Q.map (f.app x) = Q.map (g.app x) := by
  rw [← Q.map_comp]
  exact Q_map_eq_of_homotopy _ (((evaluation J ModH).obj x).mapHomotopy h)

variable (Y : SmSch) (T : ThreeValues Y)
local notation "A₁" => Functor.whiskerLeft (Descent.chartRings Y) fromAffine
local notation "A₂" => Functor.whiskerLeft (Descent.chartRings Y) toAffine
local notation "S₀" => (R(Y) ⋙ Global)
local notation "ob" => (op Y)

private theorem site_inj (n : ℤ) : Injective (T.site.val ⋙ HomologicalComplex.eval _ _ n) :=
  (sheafBotEquivalence (C := Y.obj.AffineEtale) ModH).functor.injective_obj_of_injective
    (T.site.injective n)

private theorem chart_lift :
    ∃ z : S₀ ⟶ T.site.val, Nonempty (Homotopy
      (asComplex.map (A₁) ≫ asComplex.map z) (asComplex.map (A₂ ≫ T.site.unit))) := by
  obtain ⟨b,hb⟩ := T.site.bounded
  exact lift (A₁) (fun x => from_weak _) (A₂ ≫ T.site.unit)
    (Replacement.kInjective _ b hb (site_inj Y T))

private def toSections (z : S₀ ⟶ T.site.val) : (Global).obj ob ⟶ limit T.site.val :=
  limit.lift T.site.val ⟨(Global).obj ob, (ChartResolution.charts Y (Global)).π ≫ z⟩

private theorem proj (z : S₀ ⟶ T.site.val) (x : Y.obj.AffineEtaleᵒᵖ) :
    toSections Y T z ≫ limit.π T.site.val x =
      (Global).map (chartMap Y x.unop).op ≫ z.app x := limit.lift_π _ _

/-- The comparison with the global algebra applies to any lift of the
affine zigzag through the raw injective resolution. -/
private theorem toSections_weak (z : S₀ ⟶ T.site.val)
    (h : Homotopy (asComplex.map (A₁) ≫ asComplex.map z) (asComplex.map (A₂ ≫ T.site.unit))) :
    QuasiIso (toSections Y T z) := by
  have hz (x) : QuasiIso (z.app x) := by
    have hq : QuasiIso ((A₂ ≫ T.site.unit).app x) :=
      quasiIso_comp _ _ (hφ := to_weak _) (hφ' := unit_weak Y T.site x)
    have : QuasiIso ((A₁).app x) := from_weak _
    rw [← quasiIso_iff_comp_left ((A₁).app x), ← isIso_Q_map_iff_quasiIso ModH,
      Q.map_comp, unit_eq h x]
    exact (isIso_Q_map_iff_quasiIso _ _).mpr hq
  obtain ⟨b,hb⟩ := T.site.bounded
  exact (Replacement.injective_iff (equivSmallModel.{0} Y.obj.AffineEtale).symm.op
    (restrict globalAlgebra Y) z hz b hb (site_inj Y T) _ (limit.isLimit T.site.val)
    (toSections Y T z) (proj Y T z)).mp (chart_descent Y)

variable {P : SmSchᵒᵖ ⥤ CxH} (e : HabC ≅ Sp ⋙ P) (B : HyperModel Zar P)
    (a : Global ⟶ B.val)
local notation "unitB" => (e.hom ≫ Functor.whiskerLeft Sp B.unit)
local notation "resA" => Functor.whiskerLeft (Rule(Y) ⋙ Sp) a

/-- On opens, precomposition with the common affine model identifies the
two lifts. K-injectivity gives a homotopy before taking limits. -/
private theorem agree (z : S₀ ⟶ T.site.val) (b : (Rule(Y) ⋙ Sp) ⋙ B.val ⟶ T.zar.val)
    (hb : Functor.whiskerLeft Rule(Y) unitB ≫ b = T.zar.unit)
    (ha : Homotopy (asComplex.map fromAffine ≫ asComplex.map (Functor.whiskerLeft Sp a))
      (asComplex.map (toAffine ≫ unitB)))
    (hz : Homotopy (asComplex.map (A₁) ≫ asComplex.map z) (asComplex.map (A₂ ≫ T.site.unit))) :
    Q.map (limMap (resA ≫ b)) =
      Q.map (limMap (Functor.whiskerLeft O(Y) z ≫ T.siteZar)) := by
  let d := Functor.whiskerLeft Rule(Y) fromAffine
  let c := Functor.whiskerLeft Rule(Y) toAffine
  let f := resA ≫ b
  let g := Functor.whiskerLeft O(Y) z ≫ T.siteZar
  have hf : Homotopy (asComplex.map d ≫ asComplex.map f) (asComplex.map (c ≫ T.zar.unit)) := by
    have h := (whisker Rule(Y) (f := fromAffine ≫ Functor.whiskerLeft Sp a)
      (g := toAffine ≫ unitB) ha).compRight (asComplex.map b)
    erw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, asComplex.map_comp,
      asComplex.map_comp, Category.assoc, Category.assoc, ← asComplex.map_comp _ b,
      ← asComplex.map_comp _ b, hb, ← asComplex.map_comp] at h
    exact h
  have hg : Homotopy (asComplex.map d ≫ asComplex.map g) (asComplex.map (c ≫ T.zar.unit)) := by
    have h := (whisker O(Y) (f := A₁ ≫ z) (g := A₂ ≫ T.site.unit) hz).compRight
      (asComplex.map T.siteZar)
    erw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, asComplex.map_comp,
      asComplex.map_comp, Category.assoc, Category.assoc, ← asComplex.map_comp _ T.siteZar,
      ← asComplex.map_comp _ T.siteZar, T.unit_siteZar, ← asComplex.map_comp] at h
    exact h
  have : QuasiIso (asComplex.map d) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun x => from_weak _
  have : HasSheafify (zariski Y) ModH := hasSheafifyEssentiallySmallSite.{0} _ _
  obtain ⟨m,hm⟩ := T.zar.bounded
  have hi := Replacement.kInjective T.zar.val m hm (fun n =>
    (sheafificationAdjunction (zariski Y) ModH).map_injective _ (T.zar.injective n))
  obtain ⟨k⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (asComplex.map d) (hf.trans hg.symm)
  exact sections_eq (f := f) (g := g) k

private theorem first (z : S₀ ⟶ T.site.val) (b : (Rule(Y) ⋙ Sp) ⋙ B.val ⟶ T.zar.val)
    (w : B.val.obj ob ⟶ limit T.zar.val)
    (hw : ∀ V, w ≫ limit.π T.zar.val V =
        B.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V)
    (he : Q.map (limMap (resA ≫ b)) =
      Q.map (limMap (Functor.whiskerLeft O(Y) z ≫ T.siteZar))) :
    Q.map (a.app ob) ≫ Q.map w = Q.map (toSections Y T z) ≫ T.siteToZariski := by
  let l := limit.lift _ ((ChartResolution.charts Y (Global)).whisker O(Y))
  have h₁ : a.app ob ≫ w = l ≫ limMap (resA ≫ b) := by
    apply limit.hom_ext
    intro V
    dsimp only [l]
    erw [Category.assoc, hw, ← Category.assoc, ← a.naturality,
      Category.assoc, Category.assoc (limit.lift _ _), limMap_π, limit.lift_π_assoc]
    rfl
  have h₂ : toSections Y T z ≫ limit.pre T.site.val O(Y) ≫ limMap T.siteZar =
      l ≫ limMap (Functor.whiskerLeft O(Y) z ≫ T.siteZar) := by
    apply limit.hom_ext
    intro V
    dsimp only [l]
    erw [Category.assoc, Category.assoc, limMap_π, limit.pre_π_assoc, ← Category.assoc,
      proj, Category.assoc, Category.assoc (limit.lift _ _), limMap_π, limit.lift_π_assoc]
    rfl
  change _ = _ ≫ Q.map (limit.pre T.site.val O(Y)) ≫ Q.map (limMap T.siteZar)
  erw [← Q.map_comp, ← Q.map_comp (limit.pre _ _), ← Q.map_comp, h₁, h₂,
    Q.map_comp, Q.map_comp, he]

end Compare

section Transport

private theorem affine_iso :
    ∃ d : Sp ⋙ (Global ⋙ Q) ≅ HabC ⋙ Q,
      ∀ A, Q.map (fromAffine.app A) ≫ d.hom.app A = Q.map (toAffine.app A) := by
  let f := Functor.whiskerRight fromAffine Q
  let g := Functor.whiskerRight toAffine Q
  have : IsIso f := (NatTrans.isIso_iff_isIso_app _).mpr fun x =>
    (isIso_Q_map_iff_quasiIso _ _).mpr (from_weak x)
  have : IsIso g := (NatTrans.isIso_iff_isIso_app _).mpr fun x =>
    (isIso_Q_map_iff_quasiIso _ _).mpr (to_weak x)
  exact ⟨(asIso f).symm ≪≫ asIso g, fun A => (asIso f).hom_inv_id_app_assoc A (g.app A)⟩

private theorem unit_affine (Y : SmSch) (T : ThreeValues Y)
    (z : R(Y) ⋙ Global ⟶ T.site.val)
    (hz : Homotopy
      (asComplex.map (Functor.whiskerLeft (Descent.chartRings Y) fromAffine) ≫ asComplex.map z)
      (asComplex.map (Functor.whiskerLeft (Descent.chartRings Y) toAffine ≫ T.site.unit)))
    (d : Sp ⋙ (Global ⋙ Q) ≅ HabC ⋙ Q)
    (hd : ∀ A, Q.map (fromAffine.app A) ≫ d.hom.app A = Q.map (toAffine.app A))
    (V : Y.obj.AffineEtaleᵒᵖ) :
    Q.map (z.app V) = d.hom.app ((Descent.chartRings Y).obj V) ≫ Q.map (T.site.unit.app V) := by
  let A := (Descent.chartRings Y).obj V
  have : IsIso (Q.map (fromAffine.app A)) := (isIso_Q_map_iff_quasiIso _ _).mpr (from_weak A)
  erw [← cancel_epi (Q.map (fromAffine.app A)), ← Category.assoc _ (d.hom.app _), hd,
    ← Q.map_comp (toAffine.app _)]
  exact unit_eq hz V

private theorem chart_square (X Y : SmSch) (R S : Sm)
    (c : X.obj ≅ Spec R.obj) (d : Y.obj ≅ Spec S.obj)
    (g : Y ⟶ X) (f : R ⟶ S) (h : g.hom ≫ c.hom = d.hom ≫ Spec.map f.hom) :
    g.op ≫ (chartMap Y (Scheme.AffineEtale.mk d.inv)).op =
      (chartMap X (Scheme.AffineEtale.mk c.inv)).op ≫ (Sp).map f := by
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  change d.inv ≫ g.hom = Spec.map f.hom ≫ c.inv
  rw [← cancel_mono c.hom, Category.assoc, h, d.inv_hom_id_assoc,
    Category.assoc, c.inv_hom_id, Category.comp_id]

private theorem transport (A : SmSchᵒᵖ ⥤ DerivedCategory ModH) {P : SmSchᵒᵖ ⥤ CxH}
    (B : HyperModel Zar P) (a : A ⟶ B.val ⋙ Q) (d : Sp ⋙ A ≅ HabC ⋙ Q)
    (M : ∀ Y : SmSch, Raw(Y))
    (u : ∀ Y : SmSch, (M Y).sections ⟶ Q.obj (B.val.obj (op Y)))
    (l : ∀ Y : SmSch, A.obj (op Y) ≅ (M Y).sections)
    (hl : ∀ Y, (l Y).hom ≫ u Y = a.app (op Y))
    (hv : ∀ (Y : SmSch) (R : Sm) (c : Y.obj ≅ Spec R.obj),
      (l Y).hom ≫ (SmoothSite.affine_value (M Y) R c).hom =
        A.map (chartMap Y (Scheme.AffineEtale.mk c.inv)).op ≫ d.hom.app R) :
    ∃ p : ∀ {X Y : SmSch}, (Y ⟶ X) → ((M X).sections ⟶ (M Y).sections),
      (∀ X, p (𝟙 X) = 𝟙 _) ∧
      (∀ {X Y Z : SmSch} (f : Y ⟶ X) (g : Z ⟶ Y), p (g ≫ f) = p f ≫ p g) ∧
      (∀ {X Y : SmSch} (f : Y ⟶ X), p f ≫ u Y = u X ≫ Q.map (B.val.map f.op)) ∧
      ∀ (X Y : SmSch) (R S : Sm) (c : X.obj ≅ Spec R.obj) (d : Y.obj ≅ Spec S.obj)
        (g : Y ⟶ X) (f : R ⟶ S), g.hom ≫ c.hom = d.hom ≫ Spec.map f.hom →
        p g ≫ (SmoothSite.affine_value (M Y) S d).hom =
          (SmoothSite.affine_value (M X) R c).hom ≫ Q.map (habiroCohomologyComplex.map f) := by
  refine ⟨fun {X Y} f => (l X).inv ≫ A.map f.op ≫ (l Y).hom, ?_, ?_, ?_, ?_⟩
  · intro X
    dsimp only
    rw [op_id, A.map_id, Category.id_comp, (l X).inv_hom_id]
  · intro X Y Z f g
    dsimp only
    rw [op_comp, A.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  · intro X Y f
    rw [Category.assoc, Category.assoc, hl, a.naturality, ← hl,
      Category.assoc (l X).hom, Iso.inv_hom_id_assoc]
    rfl
  · intro X Y R S c e g f h
    erw [← cancel_epi (l X).hom, Category.assoc (l X).inv, Iso.hom_inv_id_assoc, Category.assoc, hv,
      ← Category.assoc (l X).hom, hv, ← Category.assoc, ← A.map_comp, chart_square X Y R S c e g f h,
      A.map_comp, Category.assoc, Category.assoc]
    exact congrArg (A.map _ ≫ ·) (d.hom.naturality f)

/-- Paper: Complete §I.2.3.1, p. 63, (I.2.3.1.3). Transport pullbacks along
the comparison with the global algebra on all smooth schemes. On the
Zariski side the comparison is determined by its restriction to affines. -/
public theorem pullbacks {P : SmSchᵒᵖ ⥤ CxH}
    (e : HabC ≅ Sp ⋙ P) (B : HyperModel Zar P)
    (M : ∀ Y : SmSch, Raw(Y))
    (u : ∀ Y : SmSch, (M Y).sections ⟶ Q.obj (B.val.obj (op Y)))
    (hc : ∀ (Y : SmSch) (T : ThreeValues Y)
      (b : (Rule(Y) ⋙ Sp) ⋙ B.val ⟶ T.zar.val) (w : B.val.obj (op Y) ⟶ limit T.zar.val),
    Functor.whiskerLeft Rule(Y) (e.hom ≫ Functor.whiskerLeft Sp B.unit) ≫ b = T.zar.unit →
    (∀ V, w ≫ limit.π T.zar.val V =
      B.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V) →
    ∃ i : (M Y).sections ≅ T.site.sections, u Y ≫ Q.map w = i.hom ≫ T.siteToZariski ∧
      ∀ (A : Sm) (d : Y.obj ≅ Spec A.obj), let V := op (Scheme.AffineEtale.mk d.inv)
      (SmoothSite.affine_value (M Y) A d).hom ≫ Q.map (T.site.unit.app V) =
        i.hom ≫ Q.map (limit.π T.site.val V)) :
    ∃ p : ∀ {X Y : SmSch}, (Y ⟶ X) → ((M X).sections ⟶ (M Y).sections),
      (∀ X, p (𝟙 X) = 𝟙 _) ∧
      (∀ {X Y Z : SmSch} (f : Y ⟶ X) (g : Z ⟶ Y), p (g ≫ f) = p f ≫ p g) ∧
      (∀ {X Y : SmSch} (f : Y ⟶ X), p f ≫ u Y = u X ≫ Q.map (B.val.map f.op)) ∧
      ∀ (X Y : SmSch) (R S : Sm) (c : X.obj ≅ Spec R.obj) (d : Y.obj ≅ Spec S.obj)
        (g : Y ⟶ X) (f : R ⟶ S), g.hom ≫ c.hom = d.hom ≫ Spec.map f.hom →
        p g ≫ (SmoothSite.affine_value (M Y) S d).hom =
          (SmoothSite.affine_value (M X) R c).hom ≫ Q.map (habiroCohomologyComplex.map f) := by
  obtain ⟨a, ⟨ha⟩⟩ := global_lift e B
  obtain ⟨d, hd⟩ := affine_iso
  have per (Y : SmSch) :
      ∃ l : (Global ⋙ Q).obj (op Y) ≅ (M Y).sections,
        l.hom ≫ u Y = Q.map (a.app (op Y)) ∧
        ∀ (R : Sm) (c : Y.obj ≅ Spec R.obj),
          l.hom ≫ (SmoothSite.affine_value (M Y) R c).hom =
            Q.map ((Global).map (chartMap Y (Scheme.AffineEtale.mk c.inv)).op) ≫ d.hom.app R := by
    obtain ⟨T, b, w, hb, hw, hi⟩ := model B e Y
    obtain ⟨i, hu, hv⟩ := hc Y T b w hb hw
    obtain ⟨z, ⟨hz⟩⟩ := chart_lift Y T
    have : IsIso (Q.map (toSections Y T z)) :=
      (isIso_Q_map_iff_quasiIso _ _).mpr (toSections_weak Y T z hz)
    refine ⟨asIso (Q.map (toSections Y T z)) ≪≫ i.symm, ?_, ?_⟩
    · have h := agree Y T e B a z b hb ha hz
      change (Q.map (toSections Y T z) ≫ i.inv) ≫ u Y = _
      erw [← cancel_mono (Q.map w), Category.assoc, Category.assoc, hu, Iso.inv_hom_id_assoc]
      exact (first Y T B a z b w hw h).symm
    · intro R c
      let V := op (Scheme.AffineEtale.mk c.inv)
      have : IsIso (Q.map (T.site.unit.app V)) :=
        (isIso_Q_map_iff_quasiIso _ _).mpr (unit_weak Y T.site V)
      change (Q.map (toSections Y T z) ≫ i.inv) ≫ (SmoothSite.affine_value (M Y) R c).hom = _
      erw [← cancel_mono (Q.map (T.site.unit.app V)), Category.assoc, Category.assoc, hv R c,
        Iso.inv_hom_id_assoc, ← Q.map_comp, proj, Q.map_comp, unit_affine Y T z hz d hd,
        Category.assoc]
      rfl
  choose l hl hv using per
  exact transport (Global ⋙ Q) B (Functor.whiskerRight a Q) d M u l hl hv

end Transport

end Masullo.Complete.UncompletedCrystalline.RawSite
