module

public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Charts
import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Models_Imports

/-!
# Étale models and comparison of the two restrictions on sections
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.PairedSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

/-! ### The pullback over `ℋ` -/

section
open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Sites.LowerShriek
variable (X : Scheme.{0})
local notation "sp" => Scheme.AffineEtale.Spec X
local notation "toSch" => (Scheme.Etale.forget X ⋙ Over.forget X)

private def psn1967_ringProj : X.AffineEtale ⥤ CommRingCat.{0}ᵒᵖ where
  obj U := U.left
  map f := f.left

@[instance_reducible] private def psn1967_creates {J : Type} [SmallCategory J]
    [HasLimitsOfShape J X.Etale] [PreservesLimitsOfShape J toSch] (D : J ⥤ X.AffineEtale) :
    CreatesLimit D (sp) := by
  let L := limit (D ⋙ sp)
  let R := limit (D ⋙ psn1967_ringProj X)
  let e : Spec R.unop ≅ L.left := preservesLimitIso Scheme.Spec (D ⋙ psn1967_ringProj X) ≪≫
    (preservesLimitIso toSch (D ⋙ sp)).symm
  have : Etale L.hom := L.prop
  have : Etale (e.hom ≫ L.hom) := inferInstance
  exact createsLimitOfFullyFaithfulOfIso (Scheme.AffineEtale.mk (e.hom ≫ L.hom))
    (MorphismProperty.Over.isoMk e rfl)

/-- The affine étale basis preserves limits computed on the underlying schemes. -/
theorem affineEtale_preserves {J : Type} [SmallCategory J]
    [HasLimitsOfShape J X.Etale] [PreservesLimitsOfShape J toSch] : PreservesLimitsOfShape J (sp) := by
  constructor
  intro D
  let := psn1967_creates X D
  infer_instance

private local instance psn1967_colimits {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [EssentiallySmall.{0} C] (u : C ⥤ D) (Y : D) (k : Type) [CommRing k] :
    HasColimitsOfShape (CostructuredArrow u Y) (ModuleCat.{0} k) :=
  hasColimitsOfShape_of_essentiallySmall.{0} _ _

private theorem psn1967_lan {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [EssentiallySmall.{0} C] (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u] (k : Type) [CommRing k] :
    PreservesFiniteLimits (u.op.lan : (Cᵒᵖ ⥤ ModuleCat.{0} k) ⥤ (Dᵒᵖ ⥤ ModuleCat.{0} k)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro Y
  let e := equivSmallModel.{0} (StructuredArrow Y.unop u)ᵒᵖ
  have h := structuredArrow_op_span_and_parallelPair_completion u Y.unop
  have : HasExactColimitsOfShape (SmallModel.{0} (StructuredArrow Y.unop u)ᵒᵖ) (ModuleCat.{0} k) :=
    hasExactColimitsOfShape_of_span_and_coequalizer (hasSpanCocone_of_equivalence e h.1)
      (hasCoequalizingHom_of_equivalence e h.2)
  have : HasExactColimitsOfShape (CostructuredArrow u.op Y) (ModuleCat.{0} k) :=
    HasExactColimitsOfShape.of_domain_equivalence _
      (e.symm.trans (structuredArrowOpEquivalence u Y.unop))
  exact preservesLimitsOfShape_of_natIso (Stacks.Sites.LowerShriek.lanEvaluationIsoColim _ _ _).symm

/-- Equalizers on the affine étale basis are created on the small étale site. -/
private theorem affineEtale_hasEqualizers : HasEqualizers X.AffineEtale := by
  constructor
  intro D
  let := psn1967_creates X D
  exact hasLimit_of_created D (sp)

/-- Restriction along a functor from the affine étale basis preserving pullbacks and
equalizers preserves injectives. Its left adjoint is left exact by the comma category test. -/
theorem affineEtale_injective {C : Type 1} [Category.{0} C]
    (u : X.AffineEtale ⥤ C) [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u] (k : Type) [CommRing k]
    (P : Cᵒᵖ ⥤ ModuleCat.{0} k) (hP : Injective P) : Injective (u.op ⋙ P) := by
  have := affineEtale_hasEqualizers X
  have := psn1967_lan u k
  exact (u.op.lanAdjunction (ModuleCat.{0} k)).map_injective _ hP

private theorem psn1967_mono {A B : Type*} [Category* A] [Category* B] (e : A ≌ B) :
    e.inverse.PreservesMonomorphisms := by infer_instance

/-- Direct image on the small étale sites preserves injective module sheaves. -/
private theorem psn1967_pushforward_injective {Z : Scheme.{0}} (p : Z ⟶ X) (k : Type) [CommRing k]
    (I : Sheaf Z.smallEtaleTopology (ModuleCat.{0} k)) [Injective I] :
    Injective (((smallEtaleBaseChange p).sheafPushforwardContinuous (ModuleCat.{0} k)
      X.smallEtaleTopology Z.smallEtaleTopology).obj I) := by
  have := affineEtale_hasEqualizers X
  have := affineEtale_preserves X (J := WalkingCospan)
  have := affineEtale_preserves X (J := WalkingParallelPair)
  let u := sp ⋙ smallEtaleBaseChange p
  have := psn1967_lan u k
  have := psn1967_mono (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} k))
  apply (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} k)).inverse.injective_of_map_injective
  apply (sheafToPresheaf _ _).injective_of_map_injective
  exact (u.op.lanAdjunction (ModuleCat.{0} k)).map_injective _
    ((sheafificationAdjunction _ _).map_injective I inferInstance)

end

section Models

local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ
local notation "D" => DerivedCategory (ModuleCat Habiro)

variable {X Y : SmSch} (f : X ⟶ Y)

section

local notation "ModH" => (ModuleCat Habiro : Type 1)

-- Apply the same sheafification adjunction as in Globalisation.ThreeValues
-- to the affine rule itself, with a degreewise monic resolution.
private def psn1967_asComplex {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) :
    CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  X := termPresheaf F
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
  shape i j h := NatTrans.ext (funext fun U => (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)

private def psn1967_asComplexMap {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    psn1967_asComplex F ⟶ psn1967_asComplex G where
  f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

private def psn1967_diagramHomologyIso {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n) ≅
      (psn1967_asComplex F).homology n :=
  NatIso.ofComponents
    (fun U => ((psn1967_asComplex F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (psn1967_asComplex F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem psn1967_localIff {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (psn1967_asComplexMap f)) := by
  unfold IsLocalQuasiIso
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let Z₀ := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) (ComplexShape.up ℤ) n
  let φ := sc.map (psn1967_asComplexMap f)
  have hn : (Functor.whiskerRight f Z₀) ≫ (psn1967_diagramHomologyIso G n).hom =
      (psn1967_diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  have h : a.map (Functor.whiskerRight f Z₀) ≫ a.map (psn1967_diagramHomologyIso G n).hom =
      a.map (psn1967_diagramHomologyIso F n).hom ≫ a.map (ShortComplex.homologyMap φ) := by
    rw [← a.map_comp, ← a.map_comp, hn]
  have h' := ShortComplex.mapHomologyIso_hom_naturality φ a
  change IsIso (a.map (Functor.whiskerRight f Z₀)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  let x := a.map (Functor.whiskerRight f Z₀)
  let y := a.map (ShortComplex.homologyMap φ)
  let eF := a.map (psn1967_diagramHomologyIso F n).hom
  let eG := a.map (psn1967_diagramHomologyIso G n).hom
  let bF := (((psn1967_asComplex F).sc n).mapHomologyIso a).hom
  let bG := (((psn1967_asComplex G).sc n).mapHomologyIso a).hom
  let z := ShortComplex.homologyMap (a.mapShortComplex.map φ)
  have hxy : x ≫ eG = eF ≫ y := h
  have hzy : z ≫ bG = bF ≫ y := h'
  exact (isIso_comp_right_iff x eG).symm.trans
    (( (congrArg IsIso hxy).to_iff.trans (isIso_comp_left_iff eF y)).trans
      ((isIso_comp_left_iff bF y).symm.trans
        ((congrArg IsIso hzy).symm.to_iff.trans (isIso_comp_right_iff z bG))))

private def psn1967_sheafComplex {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] (F : Cᵒᵖ ⥤ Cx) (hF : ∀ n, Presheaf.IsSheaf J (termPresheaf F n)) :
    CochainComplex (Sheaf J ModH) ℤ where
  X n := ⟨termPresheaf F n, hF n⟩
  d i j := ⟨(psn1967_asComplex F).d i j⟩
  shape i j hij := Sheaf.hom_ext ((psn1967_asComplex F).shape i j hij)
  d_comp_d' i j k _ _ := Sheaf.hom_ext ((psn1967_asComplex F).d_comp_d i j k)

private theorem psn1967_injectiveComplex {A : Type*} [Category* A] [Abelian A]
    (I : CochainComplex A ℤ) (hi : ∀ n, Injective (I.X n))
    (hb : ∃ m : ℤ, ∀ n < m, IsZero (I.X n)) : I.IsKInjective := by
  obtain ⟨m, hm⟩ := hb
  have : I.IsStrictlyGE m := (CochainComplex.isStrictlyGE_iff _ _).2 hm
  exact CochainComplex.isKInjective_of_injective I m

private def psn1967_modelAdjunction {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] :=
  (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

private theorem psn1967_isIsoComplexCounit {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] (K : CochainComplex (Sheaf J ModH) ℤ) :
    IsIso ((psn1967_modelAdjunction J).counit.app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  change IsIso ((sheafificationAdjunction J ModH).counit.app (K.X n))
  infer_instance

private theorem psn1967_resolveModel {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] [EnoughInjectives (Sheaf J ModH)]
    (F : Cᵒᵖ ⥤ Cx) (hf : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((F.obj U).X n)) :
    ∃ M : HyperModel J F, ∀ n, Mono
      ((presheafToSheaf J ModH).map ((psn1967_asComplexMap M.unit).f n)) := by
  let P := psn1967_asComplex F
  let L := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L ⊣ R := psn1967_modelAdjunction J
  obtain ⟨m, hm⟩ := hf
  have hzero (n : ℤ) (hn : n < m) : IsZero (P.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext U
    exact (hm n hn U).eq_of_src _ _
  have hbound : CochainComplex.IsStrictlyGE (L.obj P) m :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn =>
      (presheafToSheaf J ModH).map_isZero (hzero n hn)
  obtain ⟨I, hmono, hI⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE m (L.obj P)
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Cᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  let V := B.obj (R.obj I.cocomplex)
  let f := A.homEquiv P I.cocomplex I.ι
  let u : F ⟶ V := B.map f
  have hc := psn1967_isIsoComplexCounit J I.cocomplex
  have hf' : L.map f ≫ A.counit.app I.cocomplex = I.ι :=
    (A.homEquiv_counit P I.cocomplex f).symm.trans ((A.homEquiv P I.cocomplex).symm_apply_apply _)
  have hloc : IsLocalQuasiIso J u := (psn1967_localIff J u).2 (by
    change QuasiIso (L.map f)
    rw [← quasiIso_iff_comp_right _ (A.counit.app I.cocomplex), hf']
    exact I.quasiIso)
  refine ⟨⟨V, (fun n => (I.cocomplex.X n).property), I.injective, ?_, u, hloc⟩, ?_⟩
  · exact ⟨m, fun n hn U =>
      ((evaluation _ ModH).obj U).map_isZero
        ((sheafToPresheaf J ModH).map_isZero (I.cocomplex.isZero_of_isStrictlyGE m n hn))⟩
  · intro n
    change Mono ((L.map f).f n)
    have he := HomologicalComplex.congr_hom hf' n
    have : Mono (I.ι.f n) := hmono hbound n
    exact mono_of_mono_fac he

/-- Existence of a bounded below injective model, without choosing a specific resolution. -/
theorem bounded_injective_model {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] [EnoughInjectives (Sheaf J ModH)]
    (F : Cᵒᵖ ⥤ Cx) (hf : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((F.obj U).X n)) :
    Nonempty (HyperModel J F) := by
  obtain ⟨P,-⟩ := psn1967_resolveModel J F hf
  exact ⟨P⟩

private theorem psn1967_factorStrict {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] {F G Z₀ : Cᵒᵖ ⥤ Cx} (a : F ⟶ G) (g : F ⟶ Z₀)
    (ha : IsLocalQuasiIso J a) (hm : ∀ n, Mono
      ((presheafToSheaf J ModH).map ((psn1967_asComplexMap a).f n)))
    (hH : ∀ n, Presheaf.IsSheaf J (termPresheaf Z₀ n))
    (hi : ∀ n, Injective (⟨termPresheaf Z₀ n, hH n⟩ : Sheaf J ModH))
    (hb : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((Z₀.obj U).X n)) :
    ∃ f : G ⟶ Z₀, a ≫ f = g := by
  let L := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L ⊣ R := psn1967_modelAdjunction J
  let I := psn1967_sheafComplex Z₀ hH
  obtain ⟨m, hm'⟩ := hb
  have hzero (n : ℤ) (hn : n < m) : IsZero (I.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (hm' n hn U).eq_of_src _ _
  have := psn1967_injectiveComplex I hi ⟨m, hzero⟩
  have : QuasiIso (L.map (psn1967_asComplexMap a)) := (psn1967_localIff J a).mp ha
  let : ∀ n : ℤ, Injective (I.X n) := hi
  let : ∀ n : ℤ, Mono ((L.map (psn1967_asComplexMap a)).f n) := hm
  let gg : psn1967_asComplex F ⟶ R.obj I := psn1967_asComplexMap g
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (L.map (psn1967_asComplexMap a)) ((A.homEquiv (psn1967_asComplex F) I).symm gg)).2
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Cᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  refine ⟨B.map ((A.homEquiv (psn1967_asComplex G) I) f), ?_⟩
  have hh := congrArg (A.homEquiv (psn1967_asComplex F) I) hf
  rw [A.homEquiv_naturality_left, Equiv.apply_symm_apply] at hh
  exact congrArg B.map hh

private theorem psn1967_chartBounded (Y : SmSch) :
    ∃ m : ℤ, ∀ n < m, ∀ U, IsZero (((chartRule Y).obj U).X n) := by
  refine ⟨-1, fun n hn U => ?_⟩
  let K := (totalComplex habiroData ((Descent.chartRings Y).obj U)).extend
    ComplexShape.embeddingUpNat
  have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) := by
    simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE K 0
  exact ((cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn)

end

section

open Stacks.EtaleCohomology

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "sp" X => Scheme.AffineEtale.Spec X
local notation "J₀" X => Scheme.AffineEtale.topology X

-- Extend a model from affine objects to the small étale site.
private structure psn1967_Extension (X : SmSch)
    (M : HyperModel (J₀ X.obj) (chartRule X)) where
  val : X.obj.Etaleᵒᵖ ⥤ Cx
  iso : M.val ≅ (sp X.obj).op ⋙ val
  sheaf : ∀ n, Presheaf.IsSheaf X.obj.smallEtaleTopology (termPresheaf val n)
  inj : ∀ n, Injective (⟨_, sheaf n⟩ : Sheaf X.obj.smallEtaleTopology ModH)
  bounded : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((val.obj U).X n)

private theorem psn1967_zero {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (E : A ≌ B) : E.functor.PreservesZeroMorphisms :=
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  inferInstance

private theorem psn1967_extension (X : SmSch) (M : HyperModel (J₀ X.obj) (chartRule X)) :
    Nonempty (psn1967_Extension X M) := by
  let E := Scheme.AffineEtale.sheafEquiv X.obj ModH
  have := psn1967_zero E
  have : E.inverse.PreservesZeroMorphisms := psn1967_zero E.symm
  let I := psn1967_sheafComplex M.val M.isSheaf
  let K := (E.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let V := ((sheafToPresheaf X.obj.smallEtaleTopology ModH).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  let G := V.asFunctor
  let e : I ≅ (E.inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents (fun n => E.unitIso.app (I.X n))
      (fun i j _ => (E.unitIso.hom.naturality (I.d i j)).symm)
  let W := (sheafToPresheaf (J₀ X.obj) ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := X.obj.AffineEtaleᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  refine ⟨⟨G, B.mapIso (W.mapIso e), fun n => (K.X n).property,
    fun n => E.functor.injective_obj_of_injective (M.injective n), ?_⟩⟩
  obtain ⟨m, hm⟩ := M.bounded
  refine ⟨m, fun n hn U => ?_⟩
  have hz : IsZero (I.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext A
    exact (hm n hn A).eq_of_src _ _
  exact ((evaluation _ ModH).obj U).map_isZero ((sheafToPresheaf _ _).map_isZero
    (E.functor.map_isZero hz))

variable {M : HyperModel (J₀ X.obj) (chartRule X)}

private def psn1967_push (P : psn1967_Extension X M) : Y.obj.AffineEtaleᵒᵖ ⥤ Cx :=
  (sp Y.obj).op ⋙ (smallEtaleBaseChange f.hom).op ⋙ P.val

private theorem psn1967_push_inj (P : psn1967_Extension X M) (n : ℤ) :
    ∃ h : Presheaf.IsSheaf (J₀ Y.obj) (termPresheaf (psn1967_push f P) n),
      Injective (⟨_, h⟩ : Sheaf (J₀ Y.obj) ModH) := by
  let I : Sheaf X.obj.smallEtaleTopology ModH := ⟨_, P.sheaf n⟩
  have : Injective I := P.inj n
  let E := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let F := (smallEtaleBaseChange f.hom).sheafPushforwardContinuous ModH
    Y.obj.smallEtaleTopology X.obj.smallEtaleTopology
  have h : Injective (F.obj I) := psn1967_pushforward_injective Y.obj f.hom Habiro I
  exact ⟨(E.inverse.obj (F.obj I)).property, E.inverse.injective_obj_of_injective h⟩

private theorem psn1967_sheaf (P : psn1967_Extension X M) : Presheaf.IsSheaf X.obj.smallEtaleTopology P.val := by
  refine (Presheaf.isSheaf_iff_isLimit _ _).mpr fun U S hS => ?_
  refine ⟨HomologicalComplex.isLimitOfEval _ _ fun n => ?_⟩
  exact ((Presheaf.isSheaf_iff_isLimit _ _).mp (P.sheaf n) S hS).some

-- Yoneda and density express sections over any étale object as compatible
-- families over the affine objects mapping to it.
private theorem psn1967_glue {A B T : Type*} [Category.{0} A] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology B) (u : A ⥤ B) [u.IsCoverDense J] [u.IsLocallyFull J]
    (G : Bᵒᵖ ⥤ T) (hG : Presheaf.IsSheaf J G) (W : B) (L : T)
    (a : ∀ V, (u.obj V ⟶ W) → (L ⟶ G.obj (op (u.obj V))))
    (ha : ∀ {V V'} (g : V' ⟶ V) (k : u.obj V ⟶ W),
      a V k ≫ G.map (u.map g).op = a V' (u.map g ≫ k)) :
    ∃! t : L ⟶ G.obj (op W), ∀ V (k : u.obj V ⟶ W), t ≫ G.map k.op = a V k := by
  let Q := G ⋙ coyoneda.obj (op L)
  have hQ : Presheaf.IsSheaf J Q := (isSheaf_iff_isSheaf_of_type _ _).mpr (hG L)
  let e := yonedaEquiv (X := W) (F := Q)
  let b : u.op ⋙ yoneda.obj W ⟶ u.op ⋙ Q :=
    { app := fun V => TypeCat.ofHom (a V.unop)
      naturality := fun V V' g => ConcreteCategory.hom_ext _ _ fun k => (ha g.unop k).symm }
  have hb := Functor.whiskerLeft_obj_map_bijective_of_isCoverDense J u (yoneda.obj W) Q hQ
  obtain ⟨z, hz⟩ := hb.surjective b
  refine ⟨e z, ?_, ?_⟩
  · intro V k
    have h : e.symm (e z) = z := e.symm_apply_apply _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (Functor.whiskerLeft u.op) h).trans hz) (op V)) k
  · intro t ht
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    apply hb.injective
    rw [hz]
    exact NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun k => ht V.unop k)

private def psn1967_bc := (sp Y.obj) ⋙ smallEtaleBaseChange f.hom

private theorem psn1967_glue_nat (P : psn1967_Extension X M) (A : Y.obj.AffineEtaleᵒᵖ ⥤ Cx)
    (a : ∀ U V, ((sp X.obj).obj V ⟶ (psn1967_bc f).obj U) →
      (A.obj (op U) ⟶ P.val.obj (op ((sp X.obj).obj V))))
    (ha : ∀ U {V V'} (g : V' ⟶ V) (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U),
      a U V k ≫ P.val.map ((sp X.obj).map g).op = a U V' ((sp X.obj).map g ≫ k))
    (hb : ∀ {U U'} (g : U' ⟶ U) V (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U'),
      A.map g.op ≫ a U' V k = a U V (k ≫ (psn1967_bc f).map g)) :
    ∃ t : A ⟶ psn1967_push f P, ∀ U V (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U),
      t.app (op U) ≫ P.val.map k.op = a U V k := by
  have w (U) := psn1967_glue X.obj.smallEtaleTopology (sp X.obj) P.val (psn1967_sheaf P)
    ((psn1967_bc f).obj U) (A.obj (op U)) (a U) (ha U)
  choose t ht using fun U => (w U).exists
  refine ⟨{ app := fun U => t U.unop, naturality := ?_ }, ht⟩
  intro U U' g
  let b := (psn1967_bc f).map g.unop
  let a' := fun V (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U'.unop) =>
    a U.unop V (k ≫ b)
  have he := psn1967_glue X.obj.smallEtaleTopology (sp X.obj) P.val (psn1967_sheaf P)
    ((psn1967_bc f).obj U'.unop) (A.obj U) a' (fun {_ _} i k =>
      (ha U.unop i (k ≫ b)).trans (congrArg (a U.unop _) (Category.assoc _ _ _).symm))
  refine he.unique (y₁ := A.map g ≫ t U'.unop) (y₂ := t U.unop ≫ P.val.map b.op) ?_ ?_
  · intro V k
    exact (Category.assoc _ _ _).trans ((congrArg (A.map g ≫ ·) (ht _ V k)).trans
      (hb g.unop V k))
  · intro V k
    exact (Category.assoc _ _ _).trans ((congrArg (t U.unop ≫ ·)
      (P.val.map_comp b.op k.op).symm).trans (ht _ V (k ≫ b)))

private def psn1967_proj (U : Y.obj.AffineEtale) :
    ((psn1967_bc f).obj U).left ⟶ Spec U.left.unop :=
  pullback.fst U.hom f.hom

private theorem psn1967_proj_nat {U U' : Y.obj.AffineEtale} (g : U' ⟶ U) :
    ((psn1967_bc f).map g).left ≫ psn1967_proj f U =
      psn1967_proj f U' ≫ Spec.map g.left.unop :=
  pullback.lift_fst _ _ _

private def psn1967_ring {U : Y.obj.AffineEtale} {V : X.obj.AffineEtale}
    (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U) :
    (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op V) :=
  ObjectProperty.homMk (Spec.preimage (k.left ≫ psn1967_proj f U))

private theorem psn1967_ring_spec {U : Y.obj.AffineEtale} {V : X.obj.AffineEtale}
    (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U) :
    Spec.map (psn1967_ring f k).hom = k.left ≫ psn1967_proj f U :=
  Spec.map_preimage _

private theorem psn1967_ring_src {U : Y.obj.AffineEtale} {V V' : X.obj.AffineEtale}
    (g : V' ⟶ V) (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U) :
    psn1967_ring f k ≫ (Descent.chartRings X).map g.op =
      psn1967_ring f ((sp X.obj).map g ≫ k) := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  exact (Spec.map_comp (psn1967_ring f k).hom g.left.unop).trans
    ((congrArg (Spec.map g.left.unop ≫ ·) (psn1967_ring_spec f k)).trans
      ((Category.assoc _ _ _).symm.trans
        (psn1967_ring_spec f ((sp X.obj).map g ≫ k)).symm))

private theorem psn1967_ring_tgt {U U' : Y.obj.AffineEtale} (g : U' ⟶ U)
    {V : X.obj.AffineEtale} (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U') :
    (Descent.chartRings Y).map g.op ≫ psn1967_ring f k =
      psn1967_ring f (k ≫ (psn1967_bc f).map g) := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  exact (Spec.map_comp g.left.unop (psn1967_ring f k).hom).trans
    ((congrArg (· ≫ Spec.map g.left.unop) (psn1967_ring_spec f k)).trans
      ((Category.assoc _ _ _).trans ((congrArg (k.left ≫ ·) (psn1967_proj_nat f g).symm).trans
        ((Category.assoc _ _ _).symm.trans
          (psn1967_ring_spec f (k ≫ (psn1967_bc f).map g)).symm))))

private theorem psn1967_ring_inj {U : Y.obj.AffineEtale} {V : X.obj.AffineEtale}
    {i j : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U}
    (he : psn1967_ring f i = psn1967_ring f j) : i = j := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext (f := U.hom) (g := f.hom) ?_ ?_)
  · exact (psn1967_ring_spec f i).symm.trans ((congrArg (fun t => Spec.map t.hom) he).trans
      (psn1967_ring_spec f j))
  · exact (MorphismProperty.Over.w i).trans (MorphismProperty.Over.w j).symm

private theorem psn1967_rule_pull (P : psn1967_Extension X M) :
    ∃ t : chartRule Y ⟶ psn1967_push f P,
      ∀ U V (k : (sp X.obj).obj V ⟶ (psn1967_bc f).obj U),
        t.app (op U) ≫ P.val.map k.op =
          habiroCohomologyComplex.map (psn1967_ring f k) ≫
            M.unit.app (op V) ≫ P.iso.hom.app (op V) := by
  let η := M.unit ≫ P.iso.hom
  refine psn1967_glue_nat f P (chartRule Y)
    (fun _ V k => habiroCohomologyComplex.map (psn1967_ring f k) ≫ η.app (op V)) ?_ ?_
  · intro U V V' g k
    let i := (Descent.chartRings X).map g.op
    have hn : η.app (op V) ≫ P.val.map ((sp X.obj).map g).op =
        habiroCohomologyComplex.map i ≫ η.app (op V') := (η.naturality g.op).symm
    have he := (habiroCohomologyComplex.map_comp (psn1967_ring f k) i).symm.trans
      (congrArg habiroCohomologyComplex.map (psn1967_ring_src f g k))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.app (op V')) he)))
  · intro U U' g V k
    have he := (habiroCohomologyComplex.map_comp ((Descent.chartRings Y).map g.op)
      (psn1967_ring f k)).symm.trans
      (congrArg habiroCohomologyComplex.map (psn1967_ring_tgt f g k))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.app (op V)) he)

private def psn1967_pairProj (p : ChartPairs f) :
    (sp X.obj).obj ((pairSource f).obj p).unop ⟶
      (psn1967_bc f).obj ((pairTarget f).obj p).unop :=
  MorphismProperty.Over.homMk (pullback.lift (pairArrow f p)
    ((pairSource f).obj p).unop.hom (pairArrow_over f p))
    (pullback.lift_snd _ _ _) trivial

private theorem psn1967_pairProj_ring (p : ChartPairs f) :
    psn1967_ring f (psn1967_pairProj f p) = (pairRingMap f).app p := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  exact (psn1967_ring_spec f (psn1967_pairProj f p)).trans
    (pullback.lift_fst _ _ (pairArrow_over f p))

private def psn1967_pairNat :
    pairTarget f ⋙ (psn1967_bc f).op ⟶ pairSource f ⋙ (sp X.obj).op where
  app p := (psn1967_pairProj f p).op
  naturality p q g := by
    apply Quiver.Hom.unop_inj
    refine psn1967_ring_inj f (U := ((pairTarget f).obj p).unop)
      (V := ((pairSource f).obj q).unop) ?_
    have ht := psn1967_ring_tgt f ((pairTarget f).map g).unop (psn1967_pairProj f q)
    have hs := psn1967_ring_src f ((pairSource f).map g).unop (psn1967_pairProj f p)
    exact ht.symm.trans ((congrArg (_ ≫ ·) (psn1967_pairProj_ring f q)).trans
      (((pairRingMap f).naturality g).trans
        ((congrArg (· ≫ _) (psn1967_pairProj_ring f p).symm).trans hs)))

private theorem psn1967_pull (P : psn1967_Extension X M) (B : HyperModel (J₀ Y.obj) (chartRule Y))
    (hm : ∀ n, Mono ((presheafToSheaf (J₀ Y.obj) ModH).map ((psn1967_asComplexMap B.unit).f n))) :
    ∃ t : pairTarget f ⋙ B.val ⟶ pairSource f ⋙ M.val,
      Functor.whiskerLeft (pairTarget f) B.unit ≫ t =
        pairRule f ≫ Functor.whiskerLeft (pairSource f) M.unit := by
  obtain ⟨a, ha⟩ := psn1967_rule_pull f P
  obtain ⟨m, hb⟩ := P.bounded
  obtain ⟨b, h⟩ := psn1967_factorStrict B.unit a B.isLocal hm
    (fun n => (psn1967_push_inj f P n).choose) (fun n => (psn1967_push_inj f P n).choose_spec)
    ⟨m, fun n hn U => hb n hn (op ((psn1967_bc f).obj U.unop))⟩
  let c : pairTarget f ⋙ psn1967_push f P ⟶ pairSource f ⋙ M.val :=
    Functor.whiskerRight (psn1967_pairNat f) P.val ≫ Functor.whiskerLeft (pairSource f) P.iso.inv
  refine ⟨Functor.whiskerLeft (pairTarget f) b ≫ c, ?_⟩
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, h]
  refine NatTrans.ext (funext fun p => ?_)
  let U := ((pairTarget f).obj p).unop
  let V := ((pairSource f).obj p).unop
  have he := ha U V (psn1967_pairProj f p)
  rw [psn1967_pairProj_ring] at he
  have hz : (M.unit.app (op V) ≫ P.iso.hom.app (op V)) ≫ P.iso.inv.app (op V) =
      M.unit.app (op V) :=
    (Category.assoc _ _ _).trans ((congrArg (M.unit.app (op V) ≫ ·)
      (P.iso.hom_inv_id_app (op V))).trans (Category.comp_id _))
  exact (Category.assoc (a.app (op U)) (P.val.map (psn1967_pairProj f p).op)
    (P.iso.inv.app (op V))).symm.trans ((congrArg (· ≫ P.iso.inv.app (op V)) he).trans
      ((Category.assoc _ _ _).trans
        (congrArg (habiroCohomologyComplex.map ((pairRingMap f).app p) ≫ ·) hz)))

end

/-- Paper: Complete §I.2.3.1, p. 63. The étale models with their pullbacks exist: choose the models
with injective maps from the sheafified affine rules, and extend the maps `C_ℋ(u^*)` along them to
the direct image of the complex of injective sheaves on `X`. -/
theorem nonempty_habiroModel : Nonempty HabiroModel := by
  choose M hM using fun X : SmSch =>
    psn1967_resolveModel (Scheme.AffineEtale.topology X.obj) (chartRule X) (psn1967_chartBounded X)
  let P (X : SmSch) := (psn1967_extension X (M X)).some
  have hp {X Y : SmSch} (f : X ⟶ Y) := psn1967_pull f (P X) (M Y) (hM Y)
  exact ⟨⟨M, fun f => (hp f).choose, fun f => (hp f).choose_spec⟩⟩

end Models

section
local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ
variable (M : HabiroModel) {X Y Z : SmSch}

section

local notation "ModH" => (ModuleCat Habiro : Type 1)

private def psn1967_limitComplexIso {C : Type*} [Category* C]
    [HasLimitsOfShape Cᵒᵖ (CochainComplex ModH ℤ)] [HasLimitsOfShape Cᵒᵖ ModH] (F : Cᵒᵖ ⥤ (CochainComplex ModH ℤ)) :
    limit F ≅ ((lim : (Cᵒᵖ ⥤ ModH) ⥤ ModH).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (psn1967_asComplex F) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => preservesLimitIso (HomologicalComplex.eval _ _ n) F) (by
      intro i j _
      apply limit.hom_ext
      intro U
      let ei := HomologicalComplex.eval ModH (ComplexShape.up ℤ) i
      let ej := HomologicalComplex.eval ModH (ComplexShape.up ℤ) j
      let d := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
      change ((preservesLimitIso ei F).hom ≫ lim.map d) ≫ limit.π (F ⋙ ej) U =
        ((limit F).d i j ≫ (preservesLimitIso ej F).hom) ≫ limit.π (F ⋙ ej) U
      rw [Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc,
        Category.assoc, preservesLimitIso_hom_π]
      exact (limit.π F U).comm i j)

private theorem psn1967_sectionsMap_homotopy {C : Type*} [Category* C]
    [HasLimitsOfShape Cᵒᵖ (CochainComplex ModH ℤ)] [HasLimitsOfShape Cᵒᵖ ModH] {F G : Cᵒᵖ ⥤ (CochainComplex ModH ℤ)} {f g : F ⟶ G}
    (h : Homotopy (psn1967_asComplexMap f) (psn1967_asComplexMap g)) :
    sectionsMap f = sectionsMap g := by
  let l : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  let : l.Additive := Functor.additive_of_preserves_binary_products l
  let eF := psn1967_limitComplexIso F
  let eG := psn1967_limitComplexIso G
  have hn (p : F ⟶ G) : limMap p ≫ eG.hom =
      eF.hom ≫ (l.mapHomologicalComplex (ComplexShape.up ℤ)).map (psn1967_asComplexMap p) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ((preservesLimitNatIso (HomologicalComplex.eval ModH _ n)).hom.naturality p)
  have hh := DerivedCategory.Q_map_eq_of_homotopy ModH (l.mapHomotopy h)
  change DerivedCategory.Q.map (limMap f) = DerivedCategory.Q.map (limMap g)
  rw [← cancel_mono (DerivedCategory.Q.map eG.hom),
    ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, hn, hn,
    DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, hh]

private theorem psn1967_cancelLocal {C : Type*} [Category* C] [HasLimitsOfShape Cᵒᵖ (CochainComplex ModH ℤ)]
    [HasLimitsOfShape Cᵒᵖ ModH] {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F G Z₀ : Cᵒᵖ ⥤ (CochainComplex ModH ℤ)} (a : F ⟶ G) (ha : IsLocalQuasiIso J a)
    (hH : ∀ n, Presheaf.IsSheaf J (termPresheaf Z₀ n))
    (hi : ∀ n, Injective (⟨termPresheaf Z₀ n, hH n⟩ : Sheaf J ModH))
    (hb : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((Z₀.obj U).X n))
    {f g : G ⟶ Z₀}
    (h : Homotopy (psn1967_asComplexMap a ≫ psn1967_asComplexMap f)
      (psn1967_asComplexMap a ≫ psn1967_asComplexMap g)) :
    sectionsMap f = sectionsMap g := by
  let L := presheafToSheaf J ModH
  let R := sheafToPresheaf J ModH
  let LL := L.mapHomologicalComplex (ComplexShape.up ℤ)
  let RR := R.mapHomologicalComplex (ComplexShape.up ℤ)
  let A : LL ⊣ RR := psn1967_modelAdjunction J
  let I := psn1967_sheafComplex Z₀ hH
  let ff := LL.map (psn1967_asComplexMap f) ≫ A.counit.app I
  let gg := LL.map (psn1967_asComplexMap g) ≫ A.counit.app I
  obtain ⟨m, hm⟩ := hb
  have hzero (n : ℤ) (hn : n < m) : IsZero (I.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (hm n hn U).eq_of_src _ _
  have hI : I.IsKInjective := psn1967_injectiveComplex I hi ⟨m, hzero⟩
  have := (psn1967_localIff J a).mp ha
  have hh := (L.mapHomotopy h).compRight (A.counit.app I)
  change Homotopy (LL.map (psn1967_asComplexMap a ≫ psn1967_asComplexMap f) ≫ A.counit.app I)
    (LL.map (psn1967_asComplexMap a ≫ psn1967_asComplexMap g) ≫ A.counit.app I) at hh
  simp only [LL.map_comp] at hh
  have hh' : Homotopy (LL.map (psn1967_asComplexMap a) ≫ ff)
      (LL.map (psn1967_asComplexMap a) ≫ gg) := hh
  obtain ⟨h'⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (I := I) (LL.map (psn1967_asComplexMap a)) hh'
  have hn (p : G ⟶ Z₀) :
      A.unit.app (psn1967_asComplex G) ≫ RR.map
          (LL.map (psn1967_asComplexMap p) ≫ A.counit.app I) = psn1967_asComplexMap p := by
    let pp : psn1967_asComplex G ⟶ RR.obj I := psn1967_asComplexMap p
    exact (A.homEquiv_unit _ _ _).symm.trans
      ((congrArg (A.homEquiv _ I) (A.homEquiv_counit _ _ pp).symm).trans
        ((A.homEquiv _ I).apply_symm_apply pp))
  have hp := (R.mapHomotopy h').compLeft (A.unit.app (psn1967_asComplex G))
  change Homotopy (A.unit.app (psn1967_asComplex G) ≫ RR.map ff)
    (A.unit.app (psn1967_asComplex G) ≫ RR.map gg) at hp
  dsimp only [ff, gg] at hp
  rw [hn f, hn g] at hp
  exact psn1967_sectionsMap_homotopy hp

private def psn1967_diagonal (X : SmSch) : Chart X ⥤ ChartPairs (𝟙 X) where
  obj i := { left := i, right := i, hom := 𝟙 _ }
  map g := { left := g, right := g, w := (Category.comp_id _).trans (Category.id_comp _).symm }

end

/-- The pullback over `ℋ` of the identity is the identity of `C_ℋ^ét(X)`. -/
theorem HabiroModel.pullback_id : M.pullback (𝟙 X) = 𝟙 (M.sections X) := by
  let G := (M.model X).val
  let E := chartScheme X
  let W := (Functor.whiskeringLeft _ _ Cx).obj E
  have hE : E.IsEquivalence := inferInstanceAs
    (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  let a : G ⟶ G := W.preimage (Functor.whiskerLeft (psn1967_diagonal X) (M.pull (𝟙 X)))
  have happ (i : Chart X) : a.app (E.obj i) = (M.pull (𝟙 X)).app ((psn1967_diagonal X).obj i) :=
    NatTrans.congr_app (W.map_preimage _) i
  have hunit : (M.model X).unit ≫ a = (M.model X).unit := by
    apply W.map_injective
    refine NatTrans.ext (funext fun i => ?_)
    have h := M.unit_pull_app (𝟙 X) ((psn1967_diagonal X).obj i)
    exact (congrArg ((M.model X).unit.app (E.obj i) ≫ ·) (happ i)).trans
      (h.trans ((congrArg (· ≫ _) (habiroCohomologyComplex.map_id _)).trans (Category.id_comp _)))
  have hlim : M.pullbackComplex (𝟙 X) = limMap a := by
    have hpre : IsIso (limit.pre G E) := Functor.Initial.limit_pre_isIso E
    apply (cancel_mono (limit.pre G E)).mp
    apply limit.hom_ext
    intro i
    rw [Category.assoc, limit.pre_π, Category.assoc, limit.pre_π, limMap_π, happ]
    exact M.pullbackComplex_π (𝟙 X) ((psn1967_diagonal X).obj i)
  have he : (M.model X).unit ≫ a = (M.model X).unit ≫ 𝟙 G :=
    hunit.trans (Category.comp_id _).symm
  have h := psn1967_cancelLocal (M.model X).unit (M.model X).isLocal
    (M.model X).isSheaf (M.model X).injective (M.model X).bounded (f := a) (g := 𝟙 G)
    (Homotopy.ofEq (congrArg psn1967_asComplexMap he))
  have hid : limMap (𝟙 G) = 𝟙 (limit G) := (lim : (X.obj.AffineEtaleᵒᵖ ⥤ Cx) ⥤ Cx).map_id G
  exact (congrArg DerivedCategory.Q.map hlim).trans (h.trans
    ((congrArg DerivedCategory.Q.map hid).trans (DerivedCategory.Q.map_id _)))

section
open Stacks.EtaleCohomology

local notation "sp" X => Scheme.AffineEtale.Spec X
local notation "ModH" => (ModuleCat Habiro : Type 1)
variable {X Y Z : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z)

private def psn1967_small (X : SmSch) := (chartScheme X).leftOp ⋙ sp X.obj

private theorem psn1967_small_dense (X : SmSch) :
    (psn1967_small X).IsCoverDense X.obj.smallEtaleTopology where
  is_cover U := by
    have : (chartScheme X).IsEquivalence := inferInstanceAs
      (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
    refine X.obj.smallEtaleTopology.superset_covering ?_
      ((sp X.obj).is_cover_of_isCoverDense _ U)
    rintro V u ⟨⟨i, a, b, e⟩⟩
    let E := (chartScheme X).leftOp
    let z := (sp X.obj).mapIso (E.objObjPreimageIso i)
    exact ⟨⟨E.objPreimage i, a ≫ z.inv, z.hom ≫ b, (Category.assoc a z.inv _).trans ((congrArg (a ≫ ·) (z.inv_hom_id_assoc b)).trans e)⟩⟩

private def psn1967_cross (j : Chart Y) (i : Chart X)
    (k : (psn1967_small X).obj (op i) ⟶ (psn1967_bc f).obj ((chartScheme Y).obj j).unop) :
    ChartPairs f := by
  let V := ((chartScheme X).obj i).unop
  let U := ((chartScheme Y).obj j).unop
  have hw : Spec.map (psn1967_ring f k).hom ≫ U.hom = V.hom ≫ f.hom := by
    refine (congrArg (· ≫ U.hom) (psn1967_ring_spec f k)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (k.left ≫ ·) (pullback.condition (f := U.hom) (g := f.hom))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom) (MorphismProperty.Over.w k)))
  exact ⟨j, i, (CostructuredArrow.homMk (psn1967_ring f k).op
    (ObjectProperty.hom_ext _ ((congrArg (Spec.map (psn1967_ring f k).hom ≫ ·)
      (Category.comp_id U.hom)).trans hw))).op⟩

private theorem psn1967_pull_nat (M : HabiroModel) (p q : ChartPairs f)
    (a : p.left ⟶ q.left) (b : p.right ⟶ q.right)
    (h : (etaleRings Y).map a ≫ (pairRingMap f).app q =
      (pairRingMap f).app p ≫ (etaleRings X).map b) :
    (M.model Y).val.map ((chartScheme Y).map a) ≫ (M.pull f).app q =
      (M.pull f).app p ≫ (M.model X).val.map ((chartScheme X).map b) := by
  have e : (chartsAlong (𝟙 Y)).map a ≫ q.hom = p.hom ≫ (chartsAlong f).map b := by
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    exact h
  exact (M.pull f).naturality (show p ⟶ q from ⟨a, b, e⟩)

private def psn1967_iter (q : ChartPairs g) (p : ChartPairs f) (e : q.right = p.left) :
    ChartPairs (f ≫ g) := by
  obtain ⟨a,b,u⟩ := q
  obtain ⟨c,d,v⟩ := p
  change b = c at e
  subst c
  let r := (pairRingMap g).app ⟨a,b,u⟩ ≫ (pairRingMap f).app ⟨b,d,v⟩
  have h₁ := pairArrow_over g ⟨a,b,u⟩
  have h₂ := pairArrow_over f ⟨b,d,v⟩
  have hw : Spec.map r.hom ≫ ((chartScheme Z).obj a).unop.hom =
      ((chartScheme X).obj d).unop.hom ≫ (f ≫ g).hom := by
    refine (congrArg (· ≫ _) (Spec.map_comp ((pairRingMap g).app ⟨a,b,u⟩).hom
      ((pairRingMap f).app ⟨b,d,v⟩).hom)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.hom) h₂).trans (Category.assoc _ _ _))))
  exact ⟨a, d, (CostructuredArrow.homMk r.op (ObjectProperty.hom_ext _
    ((congrArg (Spec.map r.hom ≫ ·) (Category.comp_id _)).trans hw))).op⟩

private theorem psn1967_small_full (X : SmSch) : (psn1967_small X).Full := by
  have : (chartScheme X).IsEquivalence := inferInstanceAs
    (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  exact inferInstanceAs ((chartScheme X).leftOp ⋙ sp X.obj).Full

private def psn1967_base := chartScheme Y ⋙ (psn1967_bc f).op

private theorem psn1967_probe (P : X.obj.Etaleᵒᵖ ⥤ (CochainComplex ModH ℤ))
    (hP : Presheaf.IsSheaf X.obj.smallEtaleTopology P)
    (j : Chart Y) {L : (CochainComplex ModH ℤ)} {a b : L ⟶ P.obj ((psn1967_base f).obj j)}
    (h : ∀ i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop),
      a ≫ P.map k.op = b ≫ P.map k.op) : a = b := by
  have := psn1967_small_dense X
  have := psn1967_small_full X
  let w := ((psn1967_base f).obj j).unop
  have s := psn1967_glue _ (psn1967_small X) P hP w L
    (fun _ k => b ≫ P.map k.op) (fun {_ _} u k =>
      (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (P.map_comp _ _).symm))
  exact s.unique (fun i => h i.unop) (fun _ _ => rfl)

private theorem psn1967_package (P : X.obj.Etaleᵒᵖ ⥤ (CochainComplex ModH ℤ))
    (hP : Presheaf.IsSheaf X.obj.smallEtaleTopology P)
    {J : Type} [SmallCategory J] (U : J ⥤ Chart Y) (A : J ⥤ (CochainComplex ModH ℤ))
    (a : ∀ q i, ((psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj (U.obj q)).unop) →
      (A.obj q ⟶ P.obj (op ((psn1967_small X).obj (op i)))))
    (ha : ∀ {q q'} (e : q ⟶ q') {i i'} (b : i ⟶ i') k k',
      (etaleRings Y).map (U.map e) ≫ psn1967_ring f (U := ((chartScheme Y).obj (U.obj q')).unop)
        (V := ((chartScheme X).obj i').unop) k' =
        psn1967_ring f (U := ((chartScheme Y).obj (U.obj q)).unop)
          (V := ((chartScheme X).obj i).unop) k ≫ (etaleRings X).map b →
      A.map e ≫ a q' i' k' = a q i k ≫ P.map ((psn1967_small X).map b.op).op) :
    ∃ t : A ⟶ U ⋙ psn1967_base f ⋙ P,
      ∀ q i k, t.app q ≫ P.map k.op = a q i k := by
  have := psn1967_small_dense X
  have := psn1967_small_full X
  have h (q : J) := psn1967_glue _ (psn1967_small X) P hP
    ((psn1967_base f).obj (U.obj q)).unop (A.obj q) (fun i => a q i.unop) (by
      intro i i' b k
      have hs := psn1967_ring_src f ((chartScheme X).map b.unop).unop k
      have hh := ha (𝟙 q) b.unop k ((psn1967_small X).map b ≫ k) (by
        have h₁ := (congrArg (etaleRings Y).map (U.map_id q)).trans
          ((etaleRings Y).map_id (U.obj q))
        exact (congrArg (· ≫ _) h₁).trans ((Category.id_comp _).trans hs.symm))
      rw [A.map_id, Category.id_comp] at hh
      exact hh.symm)
  choose t ht using fun q => (h q).exists
  refine ⟨{ app := t, naturality := ?_ }, fun q i => ht q (op i)⟩
  intro q q' e
  apply psn1967_probe f P hP (U.obj q')
  intro i k
  let v := ((psn1967_base f).map (U.map e)).unop
  have hh := ha e (𝟙 i) (k ≫ v) k (by
    exact (psn1967_ring_tgt f ((chartScheme Y).map (U.map e)).unop k).trans
      (((congrArg (_ ≫ ·) ((etaleRings X).map_id i)).trans (Category.comp_id _)).symm))
  have hi := (chartScheme X ⋙ (sp X.obj).op ⋙ P).map_id i
  have hh := hh.trans ((congrArg (a q i (k ≫ v) ≫ ·) hi).trans (Category.comp_id _))
  exact (Category.assoc _ _ _).trans ((congrArg (A.map e ≫ ·) (ht q' (op i) k)).trans
    (hh.trans (((Category.assoc (t q) (P.map v.op) _).trans
      ((congrArg (t q ≫ ·) (P.map_comp v.op k.op).symm).trans
        (ht q (op i) (k ≫ v)))).symm)))

private def psn1967_outer := Comma.snd (chartsAlong (𝟙 Z)) (chartsAlong g)
private def psn1967_twice (P : X.obj.Etaleᵒᵖ ⥤ CochainComplex ModH ℤ) :=
  (psn1967_bc g).op ⋙ (smallEtaleBaseChange f.hom).op ⋙ P

private theorem psn1967_outer_lift (P : X.obj.Etaleᵒᵖ ⥤ CochainComplex ModH ℤ)
    (hP : Presheaf.IsSheaf Y.obj.smallEtaleTopology ((smallEtaleBaseChange f.hom).op ⋙ P))
    (A : Z.obj.AffineEtaleᵒᵖ ⥤ CochainComplex ModH ℤ)
    (s : pairTarget g ⋙ A ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P) :
    ∃ t : A ⟶ psn1967_twice f g P, ∀ j i k, t.app ((chartScheme Z).obj j) ≫
      ((smallEtaleBaseChange f.hom).op ⋙ P).map k.op = s.app (psn1967_cross g j i k) := by
  let F := (smallEtaleBaseChange f.hom).op ⋙ P
  have ht := psn1967_package g F hP (𝟭 (Chart Z)) (chartScheme Z ⋙ A)
    (fun j i k => s.app (psn1967_cross g j i k)) (by
      intro j j' a i i' b k k' h
      let p := psn1967_cross g j i k
      let q := psn1967_cross g j' i' k'
      have e : (chartsAlong (𝟙 Z)).map a ≫ q.hom = p.hom ≫ (chartsAlong g).map b := by
        apply Quiver.Hom.unop_inj
        apply CostructuredArrow.hom_ext
        apply Quiver.Hom.unop_inj
        exact h
      exact s.naturality (show p ⟶ q from ⟨a, b, e⟩))
  obtain ⟨b, hb⟩ := ht
  have : (chartScheme Z).IsEquivalence := inferInstanceAs
    (equivSmallModel.{0} (Z.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  let W := (Functor.whiskeringLeft _ _ (CochainComplex ModH ℤ)).obj (chartScheme Z)
  let a : A ⟶ psn1967_twice f g P := W.preimage b
  refine ⟨a, fun j i k => ?_⟩
  have he : a.app ((chartScheme Z).obj j) = b.app j := NatTrans.congr_app (W.map_preimage _) j
  exact (congrArg (· ≫ F.map k.op) he).trans (hb j i k)

private theorem psn1967_restrict (P : X.obj.Etaleᵒᵖ ⥤ CochainComplex ModH ℤ)
    (hP : Presheaf.IsSheaf X.obj.smallEtaleTopology P) :
    ∃ a : limit ((psn1967_bc f).op ⋙ P) ⟶ limit ((sp X.obj).op ⋙ P), ∀ p : ChartPairs f,
      a ≫ limit.π ((sp X.obj).op ⋙ P) ((pairSource f).obj p) =
        limit.π ((psn1967_bc f).op ⋙ P) ((pairTarget f).obj p) ≫ P.map (psn1967_pairProj f p).op := by
  let A := (sp X.obj).op ⋙ P
  let B := (psn1967_bc f).op ⋙ P
  have hA := (sp X.obj).op_comp_isSheaf_of_isSheaf (Scheme.AffineEtale.topology X.obj)
    X.obj.smallEtaleTopology _ hP
  have hpre := pairSource_limit_isIso f A hA
  let t : pairTarget f ⋙ B ⟶ pairSource f ⋙ A := Functor.whiskerRight (psn1967_pairNat f) P
  refine ⟨limit.pre B (pairTarget f) ≫ limMap t ≫ inv (limit.pre A (pairSource f)), fun p => ?_⟩
  have h1 : inv (limit.pre A (pairSource f)) ≫ limit.π A ((pairSource f).obj p) =
      limit.π (pairSource f ⋙ A) p := (IsIso.inv_comp_eq _).mpr (limit.pre_π _ _ _).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (limMap t ≫ ·) h1).trans (limMap_π t p)))).trans (limit.pre_π_assoc _ _ _ _))

private def psn1967_path (q : ChartPairs g) (i : Chart X)
    (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj q.right).unop) :=
  psn1967_iter f g q (psn1967_cross f q.right i k) rfl

variable (M : HabiroModel)
private theorem psn1967_inner (P : psn1967_Extension X (M.model X))
    (a : ∀ (q : ChartPairs g) i, ((psn1967_small X).obj (op i) ⟶
      ((psn1967_base f).obj q.right).unop) →
      ((M.model Z).val.obj ((pairTarget g).obj q) ⟶
        (M.model X).val.obj ((chartScheme X).obj i)))
    (ha : ∀ {q q' : ChartPairs g} (e : q ⟶ q') {i i'} (b : i ⟶ i') k k',
      (etaleRings Y).map e.right ≫ psn1967_ring f (U := ((chartScheme Y).obj q'.right).unop)
        (V := ((chartScheme X).obj i').unop) k' =
        psn1967_ring f (U := ((chartScheme Y).obj q.right).unop)
          (V := ((chartScheme X).obj i).unop) k ≫ (etaleRings X).map b →
      (M.model Z).val.map ((pairTarget g).map e) ≫ a q' i' k' =
        a q i k ≫ (M.model X).val.map ((chartScheme X).map b)) :
    ∃ s : pairTarget g ⋙ (M.model Z).val ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P.val,
      ∀ q i k, s.app q ≫ P.val.map k.op =
        a q i k ≫ P.iso.hom.app ((chartScheme X).obj i) := by
  refine psn1967_package f P.val (psn1967_sheaf P) (psn1967_outer g)
    (pairTarget g ⋙ (M.model Z).val)
    (fun q i k => a q i k ≫ P.iso.hom.app ((chartScheme X).obj i)) ?_
  intro q q' e i i' b k k' h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.iso.hom.app ((chartScheme X).obj i'))
    (ha e b k k' h)).trans ((Category.assoc _ _ _).trans
      ((congrArg (a q i k ≫ ·) (P.iso.hom.naturality ((chartScheme X).map b))).trans
        (Category.assoc _ _ _).symm)))

private theorem psn1967_direct (P : psn1967_Extension X (M.model X)) :
    ∃ s : pairTarget g ⋙ (M.model Z).val ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P.val,
      ∀ q i k, s.app q ≫ P.val.map k.op =
        (M.pull (f ≫ g)).app (psn1967_path f g q i k) ≫
          P.iso.hom.app ((chartScheme X).obj i) := by
  refine psn1967_inner f g M P
    (fun q i k => (M.pull (f ≫ g)).app (psn1967_path f g q i k)) ?_
  intro q q' e i i' b k k' h
  refine psn1967_pull_nat (f ≫ g) M (psn1967_path f g q i k)
    (psn1967_path f g q' i' k') e.left b ?_
  have he : (etaleRings Z).map e.left ≫ (pairRingMap g).app q' =
      (pairRingMap g).app q ≫ (etaleRings Y).map e.right := (pairRingMap g).naturality e
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ psn1967_ring f k') he).trans
    ((Category.assoc _ _ _).trans ((congrArg ((pairRingMap g).app q ≫ ·) h).trans
      (Category.assoc _ _ _).symm)))

private theorem psn1967_successive (P : psn1967_Extension X (M.model X)) :
    ∃ s : pairTarget g ⋙ (M.model Z).val ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P.val,
      ∀ q i k, s.app q ≫ P.val.map k.op =
        ((M.pull g).app q ≫ (M.pull f).app (psn1967_cross f q.right i k)) ≫
          P.iso.hom.app ((chartScheme X).obj i) := by
  refine psn1967_inner f g M P
    (fun q i k => (M.pull g).app q ≫ (M.pull f).app (psn1967_cross f q.right i k)) ?_
  intro q q' e i i' b k k' h
  have ht := psn1967_pull_nat f M (psn1967_cross f q.right i k)
    (psn1967_cross f q'.right i' k') e.right b h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((M.pull g).naturality e)).trans
    ((Category.assoc _ _ _).trans ((congrArg ((M.pull g).app q ≫ ·) ht).trans
      (Category.assoc _ _ _).symm)))

private theorem psn1967_section_lift (P : psn1967_Extension X (M.model X)) :
    ∃ l : limit (M.model X).val ⟶ limit ((psn1967_bc f).op ⋙ P.val),
      (∀ j i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop),
        l ≫ limit.π _ ((chartScheme Y).obj j) ≫ P.val.map k.op =
          limit.π (M.model X).val ((chartScheme X).obj i) ≫ P.iso.hom.app ((chartScheme X).obj i)) ∧
      Mono (DerivedCategory.Q.map l) := by
  let A := (M.model X).val
  let B := (psn1967_bc f).op ⋙ P.val
  let C := (sp X.obj).op ⋙ P.val
  obtain ⟨z, hz⟩ := (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense
    X.obj.smallEtaleTopology (sp X.obj) ((Functor.const _).obj (limit A)) P.val
    (psn1967_sheaf P)).surjective ((limit.cone A).π ≫ P.iso.hom)
  let c : Cone B := ⟨limit A, Functor.whiskerLeft (psn1967_bc f).op z⟩
  let l := limit.lift B c
  have hl (j : Chart Y) (i : Chart X)
      (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop) :
      l ≫ limit.π B ((chartScheme Y).obj j) ≫ P.val.map k.op =
      limit.π A ((chartScheme X).obj i) ≫ P.iso.hom.app ((chartScheme X).obj i) := by
    have h := z.naturality k.op
    exact (limit.lift_π_assoc c _ _).trans (h.symm.trans
      ((Category.id_comp _).trans (NatTrans.congr_app hz ((chartScheme X).obj i))))
  refine ⟨l, hl, ?_⟩
  obtain ⟨r, hr⟩ := psn1967_restrict f P.val (psn1967_sheaf P)
  have he : l ≫ r = limMap P.iso.hom := by
    have : IsIso (limit.pre C (pairSource f)) := by
      have hC := (sp X.obj).op_comp_isSheaf_of_isSheaf (Scheme.AffineEtale.topology X.obj)
        X.obj.smallEtaleTopology _ (psn1967_sheaf P)
      exact pairSource_limit_isIso f C hC
    apply (cancel_mono (limit.pre C (pairSource f))).mp
    apply limit.hom_ext
    intro p
    rw [Category.assoc _ (limit.pre C _) _, limit.pre_π, Category.assoc _ (limit.pre C _) _, limit.pre_π]
    exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (hr p)).trans
      ((hl p.left p.right (psn1967_pairProj f p)).trans (limMap_π _ _).symm))
  have hi : IsIso (limMap P.iso.hom) :=
    inferInstanceAs (IsIso ((lim : (X.obj.AffineEtaleᵒᵖ ⥤ CochainComplex ModH ℤ) ⥤ _).map P.iso.hom))
  have : IsIso (DerivedCategory.Q.map l ≫ DerivedCategory.Q.map r) :=
    (congrArg IsIso ((DerivedCategory.Q.map_comp l r).symm.trans
      (congrArg DerivedCategory.Q.map he))).mpr (by infer_instance)
  exact mono_of_mono (DerivedCategory.Q.map l) (DerivedCategory.Q.map r)

private theorem psn1967_push_sheaf (P : psn1967_Extension X (M.model X)) :
    Presheaf.IsSheaf Y.obj.smallEtaleTopology ((smallEtaleBaseChange f.hom).op ⋙ P.val) :=
  (smallEtaleBaseChange f.hom).op_comp_isSheaf_of_isSheaf _ _ _ (psn1967_sheaf P)

private theorem psn1967_outer_eval (P : psn1967_Extension X (M.model X))
    (s : pairTarget g ⋙ (M.model Z).val ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P.val) :
    ∃ t : (M.model Z).val ⟶ psn1967_twice f g P.val, ∀ q : ChartPairs g,
      t.app ((pairTarget g).obj q) ≫ ((smallEtaleBaseChange f.hom).op ⋙ P.val).map
        (psn1967_pairProj g q).op = s.app q := by
  obtain ⟨t, ht⟩ := psn1967_outer_lift f g P.val (psn1967_push_sheaf f M P) (M.model Z).val s
  refine ⟨t, ?_⟩
  rintro ⟨j,i,k⟩
  let q : ChartPairs g := ⟨j,i,k⟩
  have e : (psn1967_cross g j i (psn1967_pairProj g q)).hom = k := by
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    exact psn1967_pairProj_ring g q
  let v : ((chartsAlong (𝟙 Z)).obj j ⟶ (chartsAlong g).obj i) →
      ((M.model Z).val.obj ((chartScheme Z).obj j) ⟶ P.val.obj ((psn1967_base f).obj i)) :=
    fun u => s.app ⟨j,i,u⟩
  exact (ht j i (psn1967_pairProj g q)).trans (congrArg v e)

private theorem psn1967_transfer (P : psn1967_Extension X (M.model X))
    (s : pairTarget g ⋙ (M.model Z).val ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P.val)
    (t : (M.model Z).val ⟶ psn1967_twice f g P.val)
    (ht : ∀ q : ChartPairs g, t.app ((pairTarget g).obj q) ≫
      ((smallEtaleBaseChange f.hom).op ⋙ P.val).map (psn1967_pairProj g q).op = s.app q)
    (r : limit (psn1967_twice f g P.val) ⟶ limit ((psn1967_bc f).op ⋙ P.val))
    (hr : ∀ q : ChartPairs g, r ≫ limit.π _ ((pairSource g).obj q) =
      limit.π (psn1967_twice f g P.val) ((pairTarget g).obj q) ≫
        ((smallEtaleBaseChange f.hom).op ⋙ P.val).map (psn1967_pairProj g q).op)
    (l : limit (M.model X).val ⟶ limit ((psn1967_bc f).op ⋙ P.val))
    (hl : ∀ j i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop),
      l ≫ limit.π _ ((chartScheme Y).obj j) ≫ P.val.map k.op =
        limit.π (M.model X).val ((chartScheme X).obj i) ≫ P.iso.hom.app ((chartScheme X).obj i))
    (a : limit (M.model Z).val ⟶ limit (M.model X).val)
    (ha : ∀ (q : ChartPairs g) i (k : (psn1967_small X).obj (op i) ⟶
      ((psn1967_base f).obj q.right).unop),
      limit.π (M.model Z).val ((pairTarget g).obj q) ≫ s.app q ≫ P.val.map k.op =
        a ≫ limit.π (M.model X).val ((chartScheme X).obj i) ≫ P.iso.hom.app ((chartScheme X).obj i)) :
    limMap t ≫ r = a ≫ l := by
  let B := (psn1967_bc f).op ⋙ P.val
  let F := (smallEtaleBaseChange f.hom).op ⋙ P.val
  have hB := (sp Y.obj).op_comp_isSheaf_of_isSheaf (Scheme.AffineEtale.topology Y.obj)
    Y.obj.smallEtaleTopology _ (psn1967_push_sheaf f M P)
  have := pairSource_limit_isIso g B hB
  apply (cancel_mono (limit.pre B (pairSource g))).mp
  apply limit.hom_ext
  intro q
  rw [Category.assoc _ (limit.pre B _) _, limit.pre_π, Category.assoc _ (limit.pre B _) _, limit.pre_π]
  apply psn1967_probe f P.val (psn1967_sheaf P) q.right
  intro i k
  have he : (limMap t ≫ r) ≫ limit.π B ((pairSource g).obj q) =
      limit.π (M.model Z).val ((pairTarget g).obj q) ≫ s.app q :=
    (Category.assoc _ _ _).trans ((congrArg (limMap t ≫ ·) (hr q)).trans
      ((limMap_π_assoc _ _ _).trans (congrArg (_ ≫ ·) (ht q))))
  exact (congrArg (· ≫ P.val.map k.op) he).trans ((Category.assoc _ _ _).trans
    ((ha q i k).trans (((Category.assoc (a ≫ l) _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (hl _ _ k)))).symm)))

private theorem psn1967_twice_inj (P : psn1967_Extension X (M.model X)) (n : ℤ) :
    ∃ h : Presheaf.IsSheaf (Scheme.AffineEtale.topology Z.obj)
      (termPresheaf (psn1967_twice f g P.val) n),
      Injective (⟨_, h⟩ : Sheaf (Scheme.AffineEtale.topology Z.obj) ModH) := by
  let I : Sheaf X.obj.smallEtaleTopology ModH := ⟨_, P.sheaf n⟩
  have : Injective I := P.inj n
  let E := Scheme.AffineEtale.sheafEquiv Z.obj ModH
  let F := (smallEtaleBaseChange f.hom).sheafPushforwardContinuous ModH
    Y.obj.smallEtaleTopology X.obj.smallEtaleTopology
  let G := (smallEtaleBaseChange g.hom).sheafPushforwardContinuous ModH
    Z.obj.smallEtaleTopology Y.obj.smallEtaleTopology
  have : Injective (F.obj I) := psn1967_pushforward_injective Y.obj f.hom Habiro I
  have h : Injective (G.obj (F.obj I)) :=
    psn1967_pushforward_injective Z.obj g.hom Habiro (F.obj I)
  exact ⟨(E.inverse.obj (G.obj (F.obj I))).property, E.inverse.injective_obj_of_injective h⟩

private theorem psn1967_twice_ext (P : psn1967_Extension X (M.model X))
    {s s' : pairTarget g ⋙ (M.model Z).val ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P.val}
    {t t' : (M.model Z).val ⟶ psn1967_twice f g P.val}
    (ht : ∀ q : ChartPairs g, t.app ((pairTarget g).obj q) ≫
      ((smallEtaleBaseChange f.hom).op ⋙ P.val).map (psn1967_pairProj g q).op = s.app q)
    (ht' : ∀ q : ChartPairs g, t'.app ((pairTarget g).obj q) ≫
      ((smallEtaleBaseChange f.hom).op ⋙ P.val).map (psn1967_pairProj g q).op = s'.app q)
    (hs : ∀ q, (M.model Z).unit.app ((pairTarget g).obj q) ≫ s.app q =
      (M.model Z).unit.app ((pairTarget g).obj q) ≫ s'.app q) :
    (M.model Z).unit ≫ t = (M.model Z).unit ≫ t' := by
    have : (chartScheme Z).IsEquivalence := inferInstanceAs
      (equivSmallModel.{0} (Z.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
    apply ((Functor.whiskeringLeft _ _ (CochainComplex ModH ℤ)).obj (chartScheme Z)).map_injective
    refine NatTrans.ext (funext fun j => ?_)
    let F := (smallEtaleBaseChange f.hom).op ⋙ P.val
    apply psn1967_probe g F (psn1967_push_sheaf f M P) j
    intro i k
    let q := psn1967_cross g j i k
    have hk : psn1967_pairProj g q = k := psn1967_ring_inj g (psn1967_pairProj_ring g q)
    let u := (M.model Z).unit.app ((pairTarget g).obj q)
    have h := (congrArg (u ≫ ·) (ht q)).trans ((hs q).trans (congrArg (u ≫ ·) (ht' q)).symm)
    let R (x : (psn1967_small Y).obj (op i) ⟶ ((psn1967_base g).obj j).unop) :=
      (u ≫ t.app ((pairTarget g).obj q)) ≫ F.map x.op =
        (u ≫ t'.app ((pairTarget g).obj q)) ≫ F.map x.op
    have hR : R (psn1967_pairProj g q) :=
      (Category.assoc u _ _).trans (h.trans (Category.assoc u _ _).symm)
    exact (congrArg R hk).mp hR

private theorem psn1967_cancel_twice (P : psn1967_Extension X (M.model X))
    {s s' : pairTarget g ⋙ (M.model Z).val ⟶ pairSource g ⋙ (psn1967_bc f).op ⋙ P.val}
    {t t' : (M.model Z).val ⟶ psn1967_twice f g P.val}
    (ht : ∀ q : ChartPairs g, t.app ((pairTarget g).obj q) ≫
      ((smallEtaleBaseChange f.hom).op ⋙ P.val).map (psn1967_pairProj g q).op = s.app q)
    (ht' : ∀ q : ChartPairs g, t'.app ((pairTarget g).obj q) ≫
      ((smallEtaleBaseChange f.hom).op ⋙ P.val).map (psn1967_pairProj g q).op = s'.app q)
    (hs : ∀ q, (M.model Z).unit.app ((pairTarget g).obj q) ≫ s.app q =
      (M.model Z).unit.app ((pairTarget g).obj q) ≫ s'.app q) :
    DerivedCategory.Q.map (limMap t) = DerivedCategory.Q.map (limMap t') := by
  have he := psn1967_twice_ext f g M P ht ht' hs
  obtain ⟨m, hm⟩ := P.bounded
  exact psn1967_cancelLocal (M.model Z).unit (M.model Z).isLocal
    (fun n => (psn1967_twice_inj f g M P n).choose)
    (fun n => (psn1967_twice_inj f g M P n).choose_spec)
    ⟨m, fun n hn U => hm n hn ((smallEtaleBaseChange f.hom).op.obj ((psn1967_bc g).op.obj U))⟩ (f := t) (g := t')
    (Homotopy.ofEq (congrArg psn1967_asComplexMap he))

private theorem psn1967_unit_path (q : ChartPairs g) (i : Chart X)
    (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj q.right).unop) :
    (M.model Z).unit.app ((pairTarget g).obj q) ≫
      (M.pull (f ≫ g)).app (psn1967_path f g q i k) =
    (M.model Z).unit.app ((pairTarget g).obj q) ≫ (M.pull g).app q ≫
      (M.pull f).app (psn1967_cross f q.right i k) := by
  let p := psn1967_cross f q.right i k
  let u := habiroCohomologyComplex.map ((pairRingMap g).app q)
  exact (M.unit_pull_app (f ≫ g) (psn1967_path f g q i k)).trans
    ((congrArg (· ≫ (M.model X).unit.app ((chartScheme X).obj i))
      (habiroCohomologyComplex.map_comp ((pairRingMap g).app q) ((pairRingMap f).app p))).trans
    ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (M.unit_pull_app f p).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (M.pull f).app p)
      (M.unit_pull_app g q).symm).trans (Category.assoc _ _ _))))))

end

/-- The pullbacks over `ℋ` compose. The maps `pull` of a model are unique up to homotopy under the
affine rule, so the composite of two of them is homotopic to the third. -/
theorem HabiroModel.pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    M.pullback (f ≫ g) = M.pullback g ≫ M.pullback f := by
  obtain ⟨P⟩ := psn1967_extension X (M.model X)
  obtain ⟨s, hs⟩ := psn1967_direct f g M P
  obtain ⟨s', hs'⟩ := psn1967_successive f g M P
  obtain ⟨a, ha⟩ := psn1967_outer_eval f g M P s
  obtain ⟨b, hb⟩ := psn1967_outer_eval f g M P s'
  have he := psn1967_cancel_twice f g M P ha hb (by
    intro q
    apply psn1967_probe f P.val (psn1967_sheaf P) q.right
    intro i k
    let u := (M.model Z).unit.app ((pairTarget g).obj q)
    exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (hs q i k)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.iso.hom.app ((chartScheme X).obj i))
        (psn1967_unit_path f g M q i k)).trans ((Category.assoc _ _ _).trans
          ((congrArg (u ≫ ·) (hs' q i k).symm).trans (Category.assoc _ _ _).symm))))))
  obtain ⟨r, hr⟩ := psn1967_restrict g _ (psn1967_push_sheaf f M P)
  let r₀ : limit (psn1967_twice f g P.val) ⟶ limit ((psn1967_bc f).op ⋙ P.val) := r
  obtain ⟨l, hl, hmono⟩ := psn1967_section_lift f M P
  have h₁ := psn1967_transfer f g M P s a ha r₀ hr l hl (M.pullbackComplex (f ≫ g)) (by
    intro q i k
    let z := limit.π (M.model Z).val ((pairTarget g).obj q)
    exact (congrArg (z ≫ ·) (hs q i k)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.iso.hom.app ((chartScheme X).obj i))
        (M.pullbackComplex_π _ (psn1967_path f g q i k)).symm).trans (Category.assoc _ _ _))))
  have h₂ := psn1967_transfer f g M P s' b hb r₀ hr l hl
      (M.pullbackComplex g ≫ M.pullbackComplex f) (by
    intro q i k
    let p := psn1967_cross f q.right i k
    let z := limit.π (M.model Z).val ((pairTarget g).obj q)
    have h := (Category.assoc (M.pullbackComplex g) (M.pullbackComplex f)
      (limit.π (M.model X).val ((pairSource f).obj p))).trans
        ((congrArg (M.pullbackComplex g ≫ ·) (M.pullbackComplex_π f p)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (M.pull f).app p)
            (M.pullbackComplex_π g q)).trans (Category.assoc _ _ _))))
    exact (congrArg (z ≫ ·) (hs' q i k)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.iso.hom.app ((chartScheme X).obj i)) h.symm).trans (Category.assoc _ _ _))))
  change DerivedCategory.Q.map (M.pullbackComplex (f ≫ g)) =
    DerivedCategory.Q.map (M.pullbackComplex g) ≫ DerivedCategory.Q.map (M.pullbackComplex f)
  apply (cancel_mono (DerivedCategory.Q.map l)).mp
  rw [← DerivedCategory.Q.map_comp, ← h₁, ← DerivedCategory.Q.map_comp,
    ← DerivedCategory.Q.map_comp, ← h₂, DerivedCategory.Q.map_comp, he, DerivedCategory.Q.map_comp]

end

end Masullo.Complete.CrystallineSite.PairedSite
end
end

/-! ### Compatibility on a joint resolution of the affine rule -/

noncomputable section
namespace Masullo.Complete.CrystallineSite.PairedSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

section
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
section
open CochainComplex
variable {C B : Type} [SmallCategory C] [SmallCategory B]

private structure JointResolution (R : C ⥤ SmoothZ) where
  val : C ⥤ Cx
  bounded : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((val.obj c).X n)
  inj : ∀ n, Injective ((diagramComplex val).X n)
  unit : R ⋙ habiroCohomologyComplex ⟶ val
  qi : QuasiIso (toDiagramComplex (K := diagramComplex (R ⋙ habiroCohomologyComplex)) unit)
  mono : ∀ n, Mono ((toDiagramComplex (K := diagramComplex (R ⋙ habiroCohomologyComplex)) unit).f n)

private theorem resolveJoint (R : C ⥤ SmoothZ) : Nonempty (JointResolution R) := by
  let F := R ⋙ habiroCohomologyComplex
  have hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((F.obj c).X n) := by
    refine ⟨-1, fun n hn U => ?_⟩
    let K := (totalComplex habiroData (R.obj U)).extend ComplexShape.embeddingUpNat
    have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) := by
      simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE K 0
    exact ((cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn)
  let K := diagramPlus F hb
  obtain ⟨m, hm⟩ := K.property
  obtain ⟨I, hi, hI⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE m K.obj
  let W := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := C) (V := ModH) (c := ComplexShape.up ℤ)
  exact ⟨⟨I.cocomplex.asFunctor, ⟨m, fun n hn U => ((evaluation _ ModH).obj U).map_isZero
    (I.cocomplex.isZero_of_isStrictlyGE m n hn)⟩, I.injective, W.map I.ι, I.quasiIso, hi hm⟩⟩

private theorem restrictQuasi {R : C ⥤ SmoothZ} (P : JointResolution R) (U : B ⥤ C) :
    QuasiIso (toDiagramComplex (K := diagramComplex (U ⋙ R ⋙ habiroCohomologyComplex))
      (Functor.whiskerLeft U P.unit)) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun b =>
    (HomologicalComplex.quasiIso_iff_evaluation _).mp P.qi (U.obj b)

private theorem factorJoint {R : C ⥤ SmoothZ} (P : JointResolution R) (U : B ⥤ C)
    (G : B ⥤ Cx) (i : (U ⋙ R) ⋙ habiroCohomologyComplex ⟶ G)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex G).X n)) :
    ∃ d : U ⋙ P.val ⟶ G, Functor.whiskerLeft U P.unit ≫ d = i := by
  let K := diagramComplex (U ⋙ R ⋙ habiroCohomologyComplex)
  let u := toDiagramComplex (K := K) (Functor.whiskerLeft U P.unit)
  have hq : QuasiIso u := restrictQuasi P U
  have hm : ∀ n, Mono (u.f n) := by
    intro n
    let W := (Functor.whiskeringLeft B C ModH).obj U
    have h := P.mono n
    exact inferInstanceAs (Mono (W.map ((toDiagramComplex
      (K := diagramComplex (R ⋙ habiroCohomologyComplex)) P.unit).f n)))
  obtain ⟨m, h⟩ := (diagramPlus G hb).property
  have : (diagramComplex G).IsStrictlyGE m := h
  have hK : (diagramComplex G).IsKInjective :=
    isKInjective_of_injective (diagramComplex G) m
  obtain ⟨d, hd⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso u
    (toDiagramComplex (K := K) i)).2
  let W := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := B) (V := ModH) (c := ComplexShape.up ℤ)
  exact ⟨W.map d, (W.map_comp u d).symm.trans (congrArg W.map hd)⟩

private theorem chartInj (X : SmSch) (G : X.obj.AffineEtaleᵒᵖ ⥤ Cx)
    (h : ∀ n, Presheaf.IsSheaf (Scheme.AffineEtale.topology X.obj) (termPresheaf G n))
    (hi : ∀ n, Injective (⟨_, h n⟩ : Sheaf _ ModH)) (n : ℤ) :
    Injective ((diagramComplex (chartScheme X ⋙ G)).X n) :=
  let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  (e.symm.toAdjunction.whiskerLeft ModH).map_injective _
    ((sheafificationAdjunction (Scheme.AffineEtale.topology X.obj) ModH).map_injective _ (hi n))

private theorem cancelJoint {R : C ⥤ SmoothZ} (P : JointResolution R) (U : B ⥤ C)
    (G : B ⥤ Cx) (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex G).X n))
    (a b : U ⋙ P.val ⟶ G) (he : Functor.whiskerLeft U P.unit ≫ a =
      Functor.whiskerLeft U P.unit ≫ b) :
    DerivedCategory.Q.map (limMap a) = DerivedCategory.Q.map (limMap b) := by
  let F := U ⋙ P.val
  let u := toDiagramComplex (K := diagramComplex (U ⋙ R ⋙ habiroCohomologyComplex))
    (Functor.whiskerLeft U P.unit)
  have hq : QuasiIso u := restrictQuasi P U
  let aa := toDiagramComplex (K := diagramComplex F) a
  let bb := toDiagramComplex (K := diagramComplex F) b
  have h : u ≫ aa = u ≫ bb := congrArg
    (toDiagramComplex (K := diagramComplex (U ⋙ R ⋙ habiroCohomologyComplex))) he
  obtain ⟨m, hm⟩ := (diagramPlus G hb).property
  have : (diagramComplex G).IsStrictlyGE m := hm
  have hK : (diagramComplex G).IsKInjective :=
    isKInjective_of_injective (diagramComplex G) m
  obtain ⟨hh⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (I := diagramComplex G) u (Homotopy.ofEq h)
  let L : (B ⥤ ModH) ⥤ ModH := lim
  have hn (p : F ⟶ G) : limMap p ≫ limitToLim G =
      limitToLim F ≫ (L.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (toDiagramComplex (K := diagramComplex F) p) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ((preservesLimitNatIso (HomologicalComplex.eval ModH _ n)).hom.naturality p)
  have hlim : IsIso (limitToLim G) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
    intro n
    exact inferInstanceAs
      (IsIso (limit.post G (HomologicalComplex.eval (ModuleCat.{0} Habiro) (.up ℤ) n)))
  have hh' := DerivedCategory.Q_map_eq_of_homotopy ModH (L.mapHomotopy hh)
  rw [← cancel_mono (DerivedCategory.Q.map (limitToLim G)),
    ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, hn, hn,
    DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  exact congrArg (DerivedCategory.Q.map (limitToLim F) ≫ ·) hh'
end

end

local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ
section
variable {X Y : SmSch} (M : HabiroModel) {C : Type} [SmallCategory C]
    {R : C ⥤ SmoothZ} (P : JointResolution R) (φ : Chart X ⥤ C)

private theorem resolveBranch (e : φ ⋙ R = etaleRings X) :
    ∃ (d : φ ⋙ P.val ⟶ chartScheme X ⋙ (M.model X).val)
      (s : limit P.val ⟶ limit (M.model X).val),
      (∀ c, HEq (P.unit.app (φ.obj c) ≫ d.app c)
        ((M.model X).unit.app ((chartScheme X).obj c))) ∧
      ∀ c, s ≫ limit.π (M.model X).val ((chartScheme X).obj c) =
        limit.π P.val (φ.obj c) ≫ d.app c := by
  let A := (M.model X).val
  let i : (φ ⋙ R) ⋙ habiroCohomologyComplex ⟶ chartScheme X ⋙ A :=
    eqToHom (congrArg (· ⋙ habiroCohomologyComplex) e) ≫
      Functor.whiskerLeft (chartScheme X) (M.model X).unit
  obtain ⟨d, hd⟩ := factorJoint P φ _ i
    ((M.model X).bounded.imp fun _ hb n hn c => hb n hn ((chartScheme X).obj c))
    (chartInj X A (M.model X).isSheaf (M.model X).injective)
  have : (chartScheme X).IsEquivalence :=
    inferInstanceAs (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  have : IsIso (limit.pre A (chartScheme X)) := Functor.Initial.limit_pre_isIso (chartScheme X)
  refine ⟨d, limit.pre P.val φ ≫ limMap d ≫ inv (limit.pre A (chartScheme X)), fun c => ?_, fun c => ?_⟩
  · have h : ∀ (S : Chart X ⥤ SmoothZ) (e : S = etaleRings X),
        HEq ((eqToHom (congrArg (· ⋙ habiroCohomologyComplex) e) ≫
          Functor.whiskerLeft (chartScheme X) (M.model X).unit).app c)
          ((M.model X).unit.app ((chartScheme X).obj c)) := by
      intro S e
      subst S
      exact heq_of_eq (Category.id_comp ((M.model X).unit.app ((chartScheme X).obj c)))
    exact (heq_of_eq (NatTrans.congr_app hd c)).trans (h _ e)
  · have he : inv (limit.pre A (chartScheme X)) ≫ limit.π A ((chartScheme X).obj c) =
        limit.π (chartScheme X ⋙ A) c :=
      (IsIso.inv_comp_eq _).mpr (limit.pre_π _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (limMap d ≫ ·) he).trans (limMap_π d c)))).trans (limit.pre_π_assoc _ _ _ _))

end
section
open Stacks.EtaleCohomology
variable {X Y : SmSch} (f : X ⟶ Y) (M : HabiroModel) (P : JointResolution (jointRings f))
local notation "TY" => targetCharts f
local notation "SX" => sourceCharts f
local notation "A" => (TY) ⋙ (JointResolution.val P)

private def crossHom (p : ChartPairs f) : (TY).obj p.left ⟶ (SX).obj p.right :=
  InducedCategory.homMk p.hom

private theorem crossNat (p q : ChartPairs f) (a : p.left ⟶ q.left) (b : p.right ⟶ q.right)
    (h : (etaleRings Y).map a ≫ (pairRingMap f).app q =
      (pairRingMap f).app p ≫ (etaleRings X).map b) :
    (A).map a ≫ P.val.map (crossHom f q) =
      P.val.map (crossHom f p) ≫ P.val.map ((SX).map b) := by
  have e : (chartsAlong (𝟙 Y)).map a ≫ q.hom = p.hom ≫ (chartsAlong f).map b := by
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    exact h
  exact (P.val.map_comp _ _).symm.trans ((congrArg P.val.map
    (InducedCategory.hom_ext e)).trans (P.val.map_comp _ _))

variable (Q : psn1967_Extension X (M.model X))

private theorem packageBranch (U : Chart Y ⥤ Cx)
    (u : ∀ p : ChartPairs f, U.obj p.left ⟶ (M.model X).val.obj ((chartScheme X).obj p.right))
    (hu : ∀ (p q : ChartPairs f) (a : p.left ⟶ q.left) (b : p.right ⟶ q.right),
      (etaleRings Y).map a ≫ (pairRingMap f).app q =
      (pairRingMap f).app p ≫ (etaleRings X).map b →
      U.map a ≫ u q = u p ≫ (M.model X).val.map ((chartScheme X).map b)) :
    ∃ t : U ⟶ psn1967_base f ⋙ Q.val, ∀ j i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop),
      t.app j ≫ Q.val.map k.op = u (psn1967_cross f j i k) ≫
        Q.iso.hom.app ((chartScheme X).obj i) := by
  refine psn1967_package f Q.val (psn1967_sheaf Q) (𝟭 (Chart Y)) U
    (fun j i k => u (psn1967_cross f j i k) ≫ Q.iso.hom.app ((chartScheme X).obj i)) ?_
  intro j j' a i i' b k k' h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hu (psn1967_cross f j i k) (psn1967_cross f j' i' k') a b h)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Q.iso.hom.naturality ((chartScheme X).map b))).trans
      (Category.assoc _ _ _).symm)))

private theorem branchEquality
    (u v : ∀ p : ChartPairs f, (A).obj p.left ⟶ (M.model X).val.obj ((chartScheme X).obj p.right))
    (a b : (A) ⟶ psn1967_base f ⋙ Q.val)
    (ha : ∀ j i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop), a.app j ≫ Q.val.map k.op =
      u (psn1967_cross f j i k) ≫ Q.iso.hom.app ((chartScheme X).obj i))
    (hb : ∀ j i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop), b.app j ≫ Q.val.map k.op =
      v (psn1967_cross f j i k) ≫ Q.iso.hom.app ((chartScheme X).obj i))
    (he : ∀ p : ChartPairs f, P.unit.app ((TY).obj p.left) ≫ u p =
      P.unit.app ((TY).obj p.left) ≫ v p) :
    DerivedCategory.Q.map (limMap a) = DerivedCategory.Q.map (limMap b) := by
  obtain ⟨m, hm⟩ := Q.bounded
  refine cancelJoint P (TY) _ ⟨m, fun n hn j => hm n hn ((psn1967_base f).obj j)⟩
    (chartInj Y (psn1967_push f Q) (fun n => (psn1967_push_inj f Q n).choose)
      (fun n => (psn1967_push_inj f Q n).choose_spec)) a b ?_
  refine NatTrans.ext (funext fun j => psn1967_probe f Q.val (psn1967_sheaf Q) j ?_)
  intro i k
  let r := P.unit.app ((TY).obj j)
  exact (Category.assoc r (a.app j) _).trans ((congrArg (r ≫ ·) (ha j i k)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (he (psn1967_cross f j i k))).trans
      ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (hb j i k).symm).trans
        (Category.assoc _ _ _).symm)))))

private theorem branchSection
    (u : ∀ p : ChartPairs f, (A).obj p.left ⟶ (M.model X).val.obj ((chartScheme X).obj p.right))
    (a : (A) ⟶ psn1967_base f ⋙ Q.val)
    (ha : ∀ j i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop), a.app j ≫ Q.val.map k.op =
      u (psn1967_cross f j i k) ≫ Q.iso.hom.app ((chartScheme X).obj i))
    (l : limit (M.model X).val ⟶ limit ((psn1967_bc f).op ⋙ Q.val))
    (hl : ∀ j i (k : (psn1967_small X).obj (op i) ⟶ ((psn1967_base f).obj j).unop), l ≫ limit.π _ ((chartScheme Y).obj j) ≫ Q.val.map k.op =
      limit.π (M.model X).val ((chartScheme X).obj i) ≫ Q.iso.hom.app ((chartScheme X).obj i))
    (s : limit P.val ⟶ limit (M.model X).val)
    (hs : ∀ p : ChartPairs f, limit.π P.val ((TY).obj p.left) ≫ u p =
      s ≫ limit.π (M.model X).val ((chartScheme X).obj p.right)) :
    limit.pre P.val (TY) ≫ limMap a =
      s ≫ l ≫ limit.pre ((psn1967_bc f).op ⋙ Q.val) (chartScheme Y) := by
  apply limit.hom_ext
  intro j
  apply psn1967_probe f Q.val (psn1967_sheaf Q) j
  intro i k
  have e : (limit.pre P.val (TY) ≫ limMap a) ≫ limit.π _ j =
      limit.π P.val ((TY).obj j) ≫ a.app j :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limMap_π a j)).trans
      (limit.pre_π_assoc _ _ _ _))
  have e' : (s ≫ l ≫ limit.pre ((psn1967_bc f).op ⋙ Q.val) (chartScheme Y)) ≫
      limit.π _ j = s ≫ l ≫ limit.π _ ((chartScheme Y).obj j) := by
    rw [Category.assoc, Category.assoc, limit.pre_π]
  exact (congrArg (· ≫ Q.val.map k.op) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (ha j i k)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hs (psn1967_cross f j i k))).trans ((Category.assoc _ _ _).trans
      ((congrArg (· ≫ Q.val.map k.op) e').trans ((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) ((Category.assoc _ _ _).trans (hl j i k))))).symm)))))

private theorem ordinaryBranches
    (dx : (SX) ⋙ P.val ⟶ chartScheme X ⋙ (M.model X).val)
    (dy : (TY) ⋙ P.val ⟶ chartScheme Y ⋙ (M.model Y).val)
    (sx : limit P.val ⟶ limit (M.model X).val)
    (sy : limit P.val ⟶ limit (M.model Y).val)
    (hx : ∀ i, P.unit.app ((SX).obj i) ≫ dx.app i = (M.model X).unit.app ((chartScheme X).obj i))
    (hy : ∀ j, P.unit.app ((TY).obj j) ≫ dy.app j = (M.model Y).unit.app ((chartScheme Y).obj j))
    (hsx : ∀ i, sx ≫ limit.π (M.model X).val ((chartScheme X).obj i) =
      limit.π P.val ((SX).obj i) ≫ dx.app i)
    (hsy : ∀ j, sy ≫ limit.π (M.model Y).val ((chartScheme Y).obj j) =
      limit.π P.val ((TY).obj j) ≫ dy.app j) :
    DerivedCategory.Q.map sx = DerivedCategory.Q.map sy ≫ DerivedCategory.Q.map (M.pullbackComplex f) := by
  let u (p : ChartPairs f) := P.val.map (crossHom f p) ≫ dx.app p.right
  let v (p : ChartPairs f) := dy.app p.left ≫ (M.pull f).app p
  obtain ⟨T⟩ := psn1967_extension X (M.model X)
  obtain ⟨a, ha⟩ := packageBranch f M T (A) u (by
    intro p q a b h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (crossNat f P p q a b h)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dx.naturality b)).trans
        (Category.assoc _ _ _).symm))))
  obtain ⟨b, hb⟩ := packageBranch f M T (A) v (by
    intro p q a b h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (dy.naturality a)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (psn1967_pull_nat f M p q a b h)).trans
        (Category.assoc _ _ _).symm))))
  have hh := branchEquality f M P T u v a b ha hb (by
    intro p
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (P.unit.naturality (crossHom f p)).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hx p.right)).trans
        ((M.unit_pull_app f p).symm.trans ((congrArg (· ≫ _) (hy p.left).symm).trans
          (Category.assoc _ _ _)))))))
  obtain ⟨l, hl, hmono⟩ := psn1967_section_lift f M T
  let B := (psn1967_bc f).op ⋙ T.val
  have : (chartScheme Y).IsEquivalence :=
    inferInstanceAs (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  have : IsIso (limit.pre B (chartScheme Y)) := Functor.Initial.limit_pre_isIso (chartScheme Y)
  let r := l ≫ limit.pre B (chartScheme Y)
  have : Mono (DerivedCategory.Q.map r) := by
    dsimp only [r]
    rw [DerivedCategory.Q.map_comp]
    infer_instance
  have h₁ := branchSection f M P T u a ha l hl sx (by
    intro p
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (limit.w P.val (crossHom f p))).trans
      (hsx p.right).symm))
  have h₂ := branchSection f M P T v b hb l hl (sy ≫ M.pullbackComplex f) (by
    intro p
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hsy p.left).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (sy ≫ ·) (M.pullbackComplex_π f p).symm).trans
        (Category.assoc _ _ _).symm))))
  apply (cancel_mono (DerivedCategory.Q.map r)).mp
  dsimp only [r, B]
  rw [← DerivedCategory.Q.map_comp, ← h₁, ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp,
    ← h₂]
  exact (DerivedCategory.Q.map_comp (limit.pre P.val (TY)) (limMap a)).trans
    ((congrArg (DerivedCategory.Q.map (limit.pre P.val (TY)) ≫ ·) hh).trans
      (DerivedCategory.Q.map_comp _ _).symm)

end

section
variable {X Y : SmSch} (f : X ⟶ Y) (M : HabiroModel)
local notation "TY" => targetCharts f
local notation "SX" => sourceCharts f

/-- Both model units extend to a single resolution on the joint diagram. On ordinary
limits the two extensions agree with the model pullback after passing to the derived
category. The resolution here is taken in presheaves, before étale sheafification. -/
public theorem jointResolution_branches :
    ∃ (P : JointChart f ⥤ Cx) (u : jointRings f ⋙ habiroCohomologyComplex ⟶ P)
      (dx : (SX) ⋙ P ⟶ chartScheme X ⋙ (M.model X).val)
      (dy : (TY) ⋙ P ⟶ chartScheme Y ⋙ (M.model Y).val)
      (sx : limit P ⟶ limit (M.model X).val)
      (sy : limit P ⟶ limit (M.model Y).val),
      (∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n)) ∧
      (∀ n, Injective ((diagramComplex P).X n)) ∧
      (∀ i, u.app ((SX).obj i) ≫ dx.app i = (M.model X).unit.app ((chartScheme X).obj i)) ∧
      (∀ j, u.app ((TY).obj j) ≫ dy.app j = (M.model Y).unit.app ((chartScheme Y).obj j)) ∧
      (∀ i, sx ≫ limit.π (M.model X).val ((chartScheme X).obj i) =
        limit.π P ((SX).obj i) ≫ dx.app i) ∧
      (∀ j, sy ≫ limit.π (M.model Y).val ((chartScheme Y).obj j) =
        limit.π P ((TY).obj j) ≫ dy.app j) ∧
      DerivedCategory.Q.map sx = DerivedCategory.Q.map sy ≫ M.pullback f := by
  obtain ⟨P⟩ := resolveJoint (jointRings f)
  obtain ⟨dx, sx, hx, hsx⟩ := resolveBranch M P (SX) (jointRings_charts f).2
  obtain ⟨dy, sy, hy, hsy⟩ := resolveBranch M P (TY) (jointRings_charts f).1
  refine ⟨P.val, P.unit, dx, dy, sx, sy, P.bounded, P.inj, fun i => eq_of_heq (hx i),
    fun j => eq_of_heq (hy j), hsx, hsy, ?_⟩
  exact ordinaryBranches f M P dx dy sx sy (fun i => eq_of_heq (hx i))
    (fun j => eq_of_heq (hy j)) hsx hsy
end

end Masullo.Complete.CrystallineSite.PairedSite
