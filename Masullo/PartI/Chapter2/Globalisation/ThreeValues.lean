module

public import Masullo.PartI.Chapter2.Globalisation.Hypersheaves
public import Masullo.PartI.Chapter2.Crystals
public import Masullo.PartI.Chapter2.Crystals.Charts
public import Masullo.PartI.Chapter2.Crystals.DerivedLimits
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Universal
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Masullo.PartI.Chapter2.Globalisation.ThreeValues_Imports

/-! # The three values of the affine rule (Complete §I.2.3.1, pp. 63–64)

For a smooth scheme `X` over `ℤ` we have the maps
`RΓ(Cris_q(X), 𝒪) ⟶ C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` of equation (I.2.3.1.3). The first value is the derived
limit of the affine rule over all affine étale charts of `X` (Theorem I.2.1.2.1), the other two
are the derived sections of its Zariski and étale hypersheafifications.

The maps are computed on a structure `ThreeValues X`, made of one model for each of the three
values and strict maps between them under the affine rule. A map between bounded below complexes
of injective sheaves under a given local quasi-isomorphism is unique up to homotopy, so
the maps in the derived category are determined by the models. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)

variable (Y : SmSch)

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.1). The affine rule `U ↦ C_ℋ(A_U)` on the affine
étale charts of `X`. -/
@[expose] def chartRule : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cx :=
  Descent.chartRings Y ⋙ habiroCohomologyComplex

/-- Paper: Complete §I.2.3.1, p. 63. The affine rule on the affine opens of `X`. -/
@[expose] def openRule : (AffOpens Y)ᵒᵖ ⥤ Cx := (openChart Y).op ⋙ chartRule Y

/-- Paper: Complete §I.2.3.2, p. 64. The affine rule on the basis `𝒰°` of nonempty connected affine
opens of `X`. -/
@[expose] def connRule : (ConnOpens Y)ᵒᵖ ⥤ Cx := (connIncl Y).op ⋙ openRule Y

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3). Models of the three values of the affine
rule on `X`, with the maps between them.

* `site` is an injective resolution of the affine rule as a diagram on all affine étale charts;
* `zar` is a model of the Zariski hypersheafification on the affine opens;
* `et` is a model of the étale hypersheafification on the affine étale charts;
* `siteZar` and `zarEt` are maps under the affine rule. -/
structure ThreeValues where
  site : HyperModel ⊥ (chartRule Y)
  zar : HyperModel (zariski Y) (openRule Y)
  et : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y)
  siteZar : (openChart Y).op ⋙ site.val ⟶ zar.val
  unit_siteZar : Functor.whiskerLeft (openChart Y).op site.unit ≫ siteZar = zar.unit
  zarEt : zar.val ⟶ (openChart Y).op ⋙ et.val
  unit_zarEt : zar.unit ≫ zarEt = Functor.whiskerLeft (openChart Y).op et.unit

section ModelConstruction

private def tv336_affineOpens (Y : SmSch) : AffOpens Y ⥤ Y.obj.Opens where
  obj U := U.1
  map f := homOfLE (leOfHom f)

private def tv336_affineOpensFullyFaithful (Y : SmSch) : (tv336_affineOpens Y).FullyFaithful where
  preimage f := homOfLE (leOfHom f)

private theorem tv336_affineOpensCoverDense (Y : SmSch) :
    (tv336_affineOpens Y).IsCoverDense (Opens.grothendieckTopology Y.obj) where
  is_cover U x hx := by
    obtain ⟨V, hV, hxV, hVU⟩ := affine_isOpenBasis Y x U hx
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, Category.id_comp _⟩, hxV⟩

private def tv336_chartComparison (Y : SmSch) :
    openChart Y ⋙ Scheme.AffineEtale.Spec Y.obj ≅ tv336_affineOpens Y ⋙ opensToEtale Y.obj :=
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

private theorem tv336_zariskiInduced (Y : SmSch) :
    zariski Y = (tv336_affineOpens Y).inducedTopology (Opens.grothendieckTopology Y.obj) := by
  let := (tv336_affineOpensFullyFaithful Y).full
  let := (tv336_affineOpensFullyFaithful Y).faithful
  let := tv336_affineOpensCoverDense Y
  ext U sieve
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  constructor
  · intro h x hx
    obtain ⟨V, f, hf, hxV⟩ := h x hx
    exact ⟨V.1, (tv336_affineOpens Y).map f, Sieve.image_mem_functorPushforward _ sieve hf, hxV⟩
  · intro h x hx
    obtain ⟨V, f, ⟨W, g, k, hk, rfl⟩, hxV⟩ := h x hx
    exact ⟨W, g, hk, (leOfHom k) hxV⟩

private theorem tv336_restrictSheafInjective (Y : SmSch)
    (E : Sheaf (Scheme.AffineEtale.topology Y.obj) ModH) (hE : Injective E) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((openChart Y).op ⋙ E.obj),
      Injective (⟨(openChart Y).op ⋙ E.obj, h⟩ : Sheaf (zariski Y) ModH) := by
  rw [tv336_zariskiInduced]
  let := (tv336_affineOpensFullyFaithful Y).full
  let := (tv336_affineOpensFullyFaithful Y).faithful
  let := tv336_affineOpensCoverDense Y
  let O := Opens.grothendieckTopology Y.obj
  let J := (tv336_affineOpens Y).inducedTopology O
  let s := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let z := (tv336_affineOpens Y).sheafInducedTopologyEquivOfIsCoverDense O ModH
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
    Functor.isoWhiskerRight (NatIso.op (tv336_chartComparison Y)).symm F.obj
  let e := e₂.symm ≪≫ Functor.isoWhiskerLeft (openChart Y).op e₁
  let h := (Presheaf.isSheaf_of_iso_iff (J := J) e).1 (z.inverse.obj (P.obj F)).property
  refine ⟨h, ?_⟩
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf J ModH).preimageIso
    (X := z.inverse.obj (P.obj F)) (Y := (⟨_, h⟩ : Sheaf J ModH)) e) hZ

private def tv336_asComplex {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) :
    CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  X := termPresheaf F
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
  shape i j h := NatTrans.ext (funext fun U => (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)

private def tv336_asComplexMap {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    tv336_asComplex F ⟶ tv336_asComplex G where
  f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

private theorem tv336_bottomQuasiIso {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cx}
    (f : F ⟶ G) (hf : IsLocalQuasiIso ⊥ f) (U : Cᵒᵖ) :
    QuasiIso (f.app U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight f (HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (hf n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

private def tv336_diagramHomologyIso {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n) ≅
      (tv336_asComplex F).homology n :=
  NatIso.ofComponents
    (fun U => ((tv336_asComplex F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (tv336_asComplex F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem tv336_localIff {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (tv336_asComplexMap f)) := by
  unfold IsLocalQuasiIso
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) (ComplexShape.up ℤ) n
  let φ := sc.map (tv336_asComplexMap f)
  have hn : (Functor.whiskerRight f H) ≫ (tv336_diagramHomologyIso G n).hom =
      (tv336_diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  have h : a.map (Functor.whiskerRight f H) ≫ a.map (tv336_diagramHomologyIso G n).hom =
      a.map (tv336_diagramHomologyIso F n).hom ≫ a.map (ShortComplex.homologyMap φ) := by
    rw [← a.map_comp, ← a.map_comp, hn]
  have h' := ShortComplex.mapHomologyIso_hom_naturality φ a
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  let x := a.map (Functor.whiskerRight f H)
  let y := a.map (ShortComplex.homologyMap φ)
  let eF := a.map (tv336_diagramHomologyIso F n).hom
  let eG := a.map (tv336_diagramHomologyIso G n).hom
  let bF := (((tv336_asComplex F).sc n).mapHomologyIso a).hom
  let bG := (((tv336_asComplex G).sc n).mapHomologyIso a).hom
  let z := ShortComplex.homologyMap (a.mapShortComplex.map φ)
  have hxy : x ≫ eG = eF ≫ y := h
  have hzy : z ≫ bG = bF ≫ y := h'
  exact (isIso_comp_right_iff x eG).symm.trans
    (( (congrArg IsIso hxy).to_iff.trans (isIso_comp_left_iff eF y)).trans
      ((isIso_comp_left_iff bF y).symm.trans
        ((congrArg IsIso hzy).symm.to_iff.trans (isIso_comp_right_iff z bG))))

private def tv336_sheafComplex {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] (F : Cᵒᵖ ⥤ Cx) (hF : ∀ n, Presheaf.IsSheaf J (termPresheaf F n)) :
    CochainComplex (Sheaf J ModH) ℤ where
  X n := ⟨termPresheaf F n, hF n⟩
  d i j := ⟨(tv336_asComplex F).d i j⟩
  shape i j hij := Sheaf.hom_ext ((tv336_asComplex F).shape i j hij)
  d_comp_d' i j k _ _ := Sheaf.hom_ext ((tv336_asComplex F).d_comp_d i j k)

private theorem tv336_injectiveComplex {A : Type*} [Category* A] [Abelian A]
    (I : CochainComplex A ℤ) (hi : ∀ n, Injective (I.X n))
    (hb : ∃ m : ℤ, ∀ n < m, IsZero (I.X n)) : I.IsKInjective := by
  obtain ⟨m, hm⟩ := hb
  have : I.IsStrictlyGE m := (CochainComplex.isStrictlyGE_iff _ _).2 hm
  exact CochainComplex.isKInjective_of_injective I m

private def tv336_modelAdjunction {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] :=
  (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

private theorem tv336_isIsoComplexCounit {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] (K : CochainComplex (Sheaf J ModH) ℤ) :
    IsIso ((tv336_modelAdjunction J).counit.app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  change IsIso ((sheafificationAdjunction J ModH).counit.app (K.X n))
  infer_instance

private theorem tv336_resolveModel {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] [EnoughInjectives (Sheaf J ModH)]
    (F : Cᵒᵖ ⥤ Cx) (hf : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((F.obj U).X n)) :
    ∃ M : HyperModel J F, ∀ n, Mono
      ((presheafToSheaf J ModH).map ((tv336_asComplexMap M.unit).f n)) := by
  let P := tv336_asComplex F
  let L := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L ⊣ R := tv336_modelAdjunction J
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
  have hc := tv336_isIsoComplexCounit J I.cocomplex
  have hf' : L.map f ≫ A.counit.app I.cocomplex = I.ι :=
    (A.homEquiv_counit P I.cocomplex f).symm.trans ((A.homEquiv P I.cocomplex).symm_apply_apply _)
  have hloc : IsLocalQuasiIso J u := (tv336_localIff J u).2 (by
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


private theorem tv336_factorStrict {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] {F G H : Cᵒᵖ ⥤ Cx} (a : F ⟶ G) (g : F ⟶ H)
    (ha : IsLocalQuasiIso J a) (hm : ∀ n, Mono
      ((presheafToSheaf J ModH).map ((tv336_asComplexMap a).f n)))
    (hH : ∀ n, Presheaf.IsSheaf J (termPresheaf H n))
    (hi : ∀ n, Injective (⟨termPresheaf H n, hH n⟩ : Sheaf J ModH))
    (hb : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((H.obj U).X n)) :
    ∃ f : G ⟶ H, a ≫ f = g := by
  let L := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L ⊣ R := tv336_modelAdjunction J
  let I := tv336_sheafComplex H hH
  obtain ⟨m, hm'⟩ := hb
  have hzero (n : ℤ) (hn : n < m) : IsZero (I.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (hm' n hn U).eq_of_src _ _
  have := tv336_injectiveComplex I hi ⟨m, hzero⟩
  have : QuasiIso (L.map (tv336_asComplexMap a)) := (tv336_localIff J a).mp ha
  let : ∀ n : ℤ, Injective (I.X n) := hi
  let : ∀ n : ℤ, Mono ((L.map (tv336_asComplexMap a)).f n) := hm
  let gg : tv336_asComplex F ⟶ R.obj I := tv336_asComplexMap g
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (L.map (tv336_asComplexMap a)) ((A.homEquiv (tv336_asComplex F) I).symm gg)).2
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Cᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  refine ⟨B.map ((A.homEquiv (tv336_asComplex G) I) f), ?_⟩
  have hh := congrArg (A.homEquiv (tv336_asComplex F) I) hf
  rw [A.homEquiv_naturality_left, Equiv.apply_symm_apply] at hh
  exact congrArg B.map hh

private theorem tv336_localComp {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {F G H : Cᵒᵖ ⥤ Cx} {a : F ⟶ G} {b : G ⟶ H}
    (ha : IsLocalQuasiIso J a) (hb : IsLocalQuasiIso J b) : IsLocalQuasiIso J (a ≫ b) := by
  intro n
  exact (Functor.whiskerRight_comp a b (HomologicalComplex.homologyFunctor _ _ n)).symm ▸
    J.W.comp_mem _ _ (ha n) (hb n)

private theorem tv336_restrictBottomLocal {C E : Type*} [Category* C] [Category* E]
    {F G : Cᵒᵖ ⥤ Cx} {f : F ⟶ G} (hf : IsLocalQuasiIso ⊥ f) (v : E ⥤ C)
    (J : GrothendieckTopology E) : IsLocalQuasiIso J (Functor.whiskerLeft v.op f) := by
  intro n
  have : IsIso (Functor.whiskerRight (Functor.whiskerLeft v.op f)
      (HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n)) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro U
    exact (quasiIsoAt_iff_isIso_homologyMap (f.app (v.op.obj U)) n).1
      ((tv336_bottomQuasiIso f hf (v.op.obj U)).quasiIsoAt n)
  exact ObjectProperty.isLocal_of_isIso _ _


private theorem tv336_chartBounded (Y : SmSch) :
    ∃ m : ℤ, ∀ n < m, ∀ U, IsZero (((chartRule Y).obj U).X n) := by
  refine ⟨-1, fun n hn U => ?_⟩
  let K := (totalComplex habiroData ((Descent.chartRings Y).obj U)).extend
    ComplexShape.embeddingUpNat
  have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) := by
    simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE K 0
  exact ((cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn)

private def tv336_modelUnder {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {F G : Cᵒᵖ ⥤ Cx} (a : F ⟶ G) (ha : IsLocalQuasiIso J a) (M : HyperModel J G) :
    HyperModel J F :=
  ⟨M.val, M.isSheaf, M.injective, M.bounded, a ≫ M.unit, tv336_localComp ha M.isLocal⟩

end ModelConstruction

/-- Paper: Complete §I.2.3.1, p. 63. The three models and the maps between them exist for every smooth
scheme over `ℤ`. -/
theorem exists_threeValues : Nonempty (ThreeValues Y) := by
  let J : GrothendieckTopology Y.obj.AffineEtale := ⊥
  let : IsGrothendieckAbelian.{0} (Sheaf J ModH) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J ModH
  obtain ⟨siteSource, -⟩ := tv336_resolveModel J (chartRule Y) (tv336_chartBounded Y)
  obtain ⟨E, -⟩ := tv336_resolveModel (Scheme.AffineEtale.topology Y.obj) siteSource.val siteSource.bounded
  let G := (openChart Y).op ⋙ siteSource.val
  obtain ⟨m, hm⟩ := siteSource.bounded
  obtain ⟨Z, hZ⟩ := tv336_resolveModel (zariski Y) G
    ⟨m, fun n hn U => hm n hn ((openChart Y).op.obj U)⟩
  let et : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y) :=
    tv336_modelUnder siteSource.unit (fun n T hT => siteSource.isLocal n T (hT.of_le bot_le)) E
  let r := Functor.whiskerLeft (openChart Y).op siteSource.unit
  let zar : HyperModel (zariski Y) (openRule Y) :=
    tv336_modelUnder r (tv336_restrictBottomLocal siteSource.isLocal (openChart Y) _) Z
  let hE (n : ℤ) := tv336_restrictSheafInjective Y
    ⟨termPresheaf E.val n, E.isSheaf n⟩ (E.injective n)
  obtain ⟨k, hk⟩ := E.bounded
  obtain ⟨f, hf⟩ := tv336_factorStrict Z.unit
    (Functor.whiskerLeft (openChart Y).op E.unit) Z.isLocal hZ
    (fun n => (hE n).choose) (fun n => (hE n).choose_spec)
    ⟨k, fun n hn U => hk n hn ((openChart Y).op.obj U)⟩
  refine ⟨⟨siteSource, zar, et, Z.unit, rfl, f, ?_⟩⟩
  change (r ≫ Z.unit) ≫ f = Functor.whiskerLeft (openChart Y).op (siteSource.unit ≫ E.unit)
  rw [Category.assoc, hf, Functor.whiskerLeft_comp]

variable {Y}

section RestrictionOfSections

private theorem tv336_isIso_limitPre_dense {C E A : Type*} [Category* C] [Category* E]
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

private theorem tv336_isIso_limitPre_opens (Y : SmSch) (F : Y.obj.Etaleᵒᵖ ⥤ ModH)
    (hF : Presheaf.IsSheaf Y.obj.smallEtaleTopology F) :
    IsIso (limit.pre F ((tv336_affineOpens Y).op ⋙ (opensToEtale Y.obj).op)) := by
  let := (tv336_affineOpensFullyFaithful Y).full
  let := tv336_affineOpensCoverDense Y
  let G := (opensToEtale Y.obj).op ⋙ F
  have hG : Presheaf.IsSheaf (Opens.grothendieckTopology Y.obj) G :=
    (opensToEtale Y.obj).op_comp_isSheaf _ _ ⟨F, hF⟩
  have h₁ : IsIso (limit.pre F (opensToEtale Y.obj).op) := by
    let topOpen := op (⊤ : Y.obj.Opens)
    let P := Functor.fromPUnit.{0} topOpen
    let : P.Initial := Functor.initial_fromPUnit_of_isInitial
      (isTerminalTop (α := Y.obj.Opens)).op
    let : (Functor.fromPUnit.{0} ((opensToEtale Y.obj).op.obj topOpen)).Initial :=
      Functor.initial_fromPUnit_of_isInitial (isTerminal_opensToEtale_top Y.obj).op
    let : (P ⋙ (opensToEtale Y.obj).op).Initial :=
      Functor.initial_of_natIso
        (F := Functor.fromPUnit.{0} ((opensToEtale Y.obj).op.obj topOpen))
        (Discrete.natIso (fun _ => Iso.refl _))
    let : (opensToEtale Y.obj).op.Initial := Functor.initial_of_initial_comp P _
    infer_instance
  have h₂ := tv336_isIso_limitPre_dense _ (tv336_affineOpens Y) G hG
  rw [← limit.pre_pre]
  infer_instance

private theorem tv336_affineEtaleModuleLimits (Y : SmSch) :
    HasLimitsOfShape (Y.obj.AffineEtale)ᵒᵖ ModH :=
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

attribute [local instance] tv336_affineEtaleModuleLimits

private theorem tv336_isIso_limitPre_chart (Y : SmSch) (F : Y.obj.AffineEtaleᵒᵖ ⥤ ModH)
    (hF : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y.obj) F) :
    IsIso (limit.pre F (openChart Y).op) := by
  let e := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let E := e.functor.obj ⟨F, hF⟩
  let spec := (Scheme.AffineEtale.Spec Y.obj).op
  let c := (openChart Y).op
  let b := (tv336_affineOpens Y).op ⋙ (opensToEtale Y.obj).op
  let comparison : spec ⋙ E.obj ≅ F :=
    (sheafToPresheaf _ _).mapIso (e.unitIso.app ⟨F, hF⟩).symm
  let chartIso : c ⋙ (spec ⋙ E.obj) ≅ b ⋙ E.obj :=
    Functor.isoWhiskerRight (NatIso.op (tv336_chartComparison Y)).symm E.obj
  have h₁ := tv336_isIso_limitPre_dense Y.obj.smallEtaleTopology
    (Scheme.AffineEtale.Spec Y.obj) E.obj E.property
  have h₂ := tv336_isIso_limitPre_opens Y E.obj E.property
  have h : limit.pre E.obj spec ≫ limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso chartIso).hom =
      limit.pre E.obj b := by
    apply limit.hom_ext
    intro U
    rw [Category.assoc, Category.assoc, Functor.mapIso_hom, limit.map_π,
      limit.pre_π_assoc, limit.pre_π_assoc, limit.pre_π]
    exact limit.w E.obj ((tv336_chartComparison Y).app (unop U)).inv.op
  have : IsIso (limit.pre (spec ⋙ E.obj) c) := by
    have hcomp : IsIso (limit.pre E.obj spec ≫
        (limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso chartIso).hom)) := h ▸ h₂
    have := IsIso.of_isIso_comp_left (limit.pre E.obj spec)
      (limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso chartIso).hom)
    exact IsIso.of_isIso_comp_right _ (lim.mapIso chartIso).hom
  have he : (lim.mapIso comparison).hom ≫ limit.pre F c =
      limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso (Functor.isoWhiskerLeft c comparison)).hom := by
    apply limit.hom_ext
    intro U
    change ((lim.mapIso comparison).hom ≫ limit.pre F c) ≫ limit.π (c ⋙ F) U =
      (limit.pre (spec ⋙ E.obj) c ≫ (lim.mapIso (Functor.isoWhiskerLeft c comparison)).hom) ≫
        limit.π (c ⋙ F) U
    simp only [Category.assoc, limit.pre_π, Functor.mapIso_hom, limit.map_π,
      limit.pre_π_assoc]
    rfl
  have : IsIso ((lim.mapIso comparison).hom ≫ limit.pre F c) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left (lim.mapIso comparison).hom _

private theorem tv336_sectionsRestrict_et (Y : SmSch)
    (H : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y)) :
    IsIso (limit.pre H.val (openChart Y).op) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  let ev := HomologicalComplex.eval ModH (ComplexShape.up ℤ) n
  let u := (openChart Y).op
  let F := H.val ⋙ ev
  let a := preservesLimitIso ev H.val
  let b := preservesLimitIso ev (u ⋙ H.val)
  have he : ev.map (limit.pre H.val u) ≫ b.hom = a.hom ≫ limit.pre F u := by
    apply limit.hom_ext
    intro U
    change (ev.map (limit.pre H.val u) ≫ b.hom) ≫ limit.π ((u ⋙ H.val) ⋙ ev) U =
      (a.hom ≫ limit.pre F u) ≫ limit.π (u ⋙ F) U
    rw [Category.assoc, preservesLimitIso_hom_π, ← ev.map_comp, limit.pre_π,
      Category.assoc, limit.pre_π, preservesLimitIso_hom_π]
  have := tv336_isIso_limitPre_chart Y F (H.isSheaf n)
  have : IsIso (ev.map (limit.pre H.val u) ≫ b.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right (ev.map (limit.pre H.val u)) b.hom

end RestrictionOfSections

/-- Paper: Complete §I.2.3.1, pp. 63–64. The two restrictions of the étale hypersheaf give the same
global sections, computed on the affine étale charts and on the affine opens. -/
theorem isIso_sectionsRestrict_et (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y)) :
    IsIso (sectionsRestrict (openChart Y) M.val) := by
  have := tv336_sectionsRestrict_et Y M
  exact DerivedCategory.Q.map_isIso (limit.pre M.val (openChart Y).op)

/-- Paper: Complete §I.2.3.1, pp. 63–64. The identification of the global sections of the étale
hypersheaf computed on affine étale charts and on affine opens. -/
@[expose] def restrictIso (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y)) :
    M.sections ≅ globalSections ((openChart Y).op ⋙ M.val) :=
  @asIso _ _ _ _ (sectionsRestrict (openChart Y) M.val) (isIso_sectionsRestrict_et M)

section SectionMaps

private theorem tv336_restrictInjective (Y : SmSch)
    (E : Sheaf (Scheme.AffineEtale.topology Y.obj) ModH) (hE : Injective E) :
    Injective ((openChart Y).op ⋙ E.obj) := by
  obtain ⟨h, hi⟩ := tv336_restrictSheafInjective Y E hE
  exact (sheafificationAdjunction (zariski Y) ModH).map_injective ⟨_, h⟩ hi

private def tv336_limitComplexIso {C : Type*} [Category* C]
    [HasLimitsOfShape Cᵒᵖ Cx] [HasLimitsOfShape Cᵒᵖ ModH] (F : Cᵒᵖ ⥤ Cx) :
    limit F ≅ ((lim : (Cᵒᵖ ⥤ ModH) ⥤ ModH).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (tv336_asComplex F) :=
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

private theorem tv336_sectionsMap_homotopy {C : Type*} [Category* C]
    [HasLimitsOfShape Cᵒᵖ Cx] [HasLimitsOfShape Cᵒᵖ ModH] {F G : Cᵒᵖ ⥤ Cx} {f g : F ⟶ G}
    (h : Homotopy (tv336_asComplexMap f) (tv336_asComplexMap g)) :
    sectionsMap f = sectionsMap g := by
  let l : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  let : l.Additive := Functor.additive_of_preserves_binary_products l
  let eF := tv336_limitComplexIso F
  let eG := tv336_limitComplexIso G
  have hn (p : F ⟶ G) : limMap p ≫ eG.hom =
      eF.hom ≫ (l.mapHomologicalComplex (ComplexShape.up ℤ)).map (tv336_asComplexMap p) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ((preservesLimitNatIso (HomologicalComplex.eval ModH _ n)).hom.naturality p)
  have hh := DerivedCategory.Q_map_eq_of_homotopy ModH (l.mapHomotopy h)
  change DerivedCategory.Q.map (limMap f) = DerivedCategory.Q.map (limMap g)
  rw [← cancel_mono (DerivedCategory.Q.map eG.hom),
    ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, hn, hn,
    DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, hh]

private theorem tv336_sectionsMap_comp {C : Type*} [Category* C] [HasLimitsOfShape Cᵒᵖ Cx]
    {F G H : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) (g : G ⟶ H) :
    sectionsMap (f ≫ g) = sectionsMap f ≫ sectionsMap g := by
  unfold sectionsMap globalSections
  rw [← DerivedCategory.Q.map_comp]
  exact congrArg DerivedCategory.Q.map ((lim : (Cᵒᵖ ⥤ Cx) ⥤ Cx).map_comp f g)
private theorem tv336_modelBounded {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] {F : Cᵒᵖ ⥤ Cx} (N : HyperModel J F) :
    ∃ m : ℤ, ∀ n < m, IsZero ((tv336_sheafComplex N.val N.isSheaf).X n) := by
  obtain ⟨m, hm⟩ := N.bounded
  refine ⟨m, fun n hn => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact (hm n hn U).eq_of_src _ _

private theorem tv336_existsModelMap {C : Type*} [Category* C] [HasLimitsOfShape Cᵒᵖ Cx]
    [HasLimitsOfShape Cᵒᵖ ModH] {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M N : HyperModel J F) :
    ∃ f : M.val ⟶ N.val,
      Nonempty (Homotopy (tv336_asComplexMap M.unit ≫ tv336_asComplexMap f)
        (tv336_asComplexMap N.unit)) ∧ IsIso (sectionsMap f) := by
  let R := sheafToPresheaf J ModH
  let R0 := R.mapHomologicalComplex (ComplexShape.up ℤ)
  let L0 := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L0 ⊣ R0 := tv336_modelAdjunction J
  let P := tv336_asComplex F
  let I := tv336_sheafComplex M.val M.isSheaf
  let K := tv336_sheafComplex N.val N.isSheaf
  let i := (A.homEquiv P I).symm (tv336_asComplexMap M.unit)
  let j := (A.homEquiv P K).symm (tv336_asComplexMap N.unit)
  have := tv336_isIsoComplexCounit J I
  have := tv336_isIsoComplexCounit J K
  have hi : QuasiIso i := by
    rw [show i = _ from A.homEquiv_counit P I _, quasiIso_iff_comp_right]
    exact (tv336_localIff J M.unit).mp M.isLocal
  have hj : QuasiIso j := by
    rw [show j = _ from A.homEquiv_counit P K _, quasiIso_iff_comp_right]
    exact (tv336_localIff J N.unit).mp N.isLocal
  have := tv336_injectiveComplex I M.injective (tv336_modelBounded M)
  have := tv336_injectiveComplex K N.injective (tv336_modelBounded N)
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso i j).1
  have hf : QuasiIso f := by
    have hf' : QuasiIso (i ≫ f) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J ModH),
        DerivedCategory.Q_map_eq_of_homotopy (Sheaf J ModH) h]
      infer_instance
    exact (quasiIso_iff_comp_left i f).1 hf'
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  let b := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Cᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  let ff : M.val ⟶ N.val := b.map (R0.map e.hom)
  have htrans (Q : CochainComplex (Sheaf J ModH) ℤ) (k : L0.obj P ⟶ Q) :
      A.unit.app P ≫ R0.map k = A.homEquiv P Q k := (A.homEquiv_unit P Q k).symm
  have hM : A.unit.app P ≫ R0.map i = tv336_asComplexMap M.unit :=
    (htrans I i).trans ((A.homEquiv P I).apply_symm_apply _)
  have hN : A.unit.app P ≫ R0.map j = tv336_asComplexMap N.unit :=
    (htrans K j).trans ((A.homEquiv P K).apply_symm_apply _)
  have h' := (R.mapHomotopy h).compLeft (A.unit.app P)
  change Homotopy (A.unit.app P ≫ R0.map (i ≫ e.hom)) (A.unit.app P ≫ R0.map j) at h'
  rw [R0.map_comp, ← Category.assoc, hM, hN] at h'
  refine ⟨ff, ⟨?_⟩, ?_⟩
  · change Homotopy (tv336_asComplexMap M.unit ≫ R0.map e.hom) (tv336_asComplexMap N.unit)
    exact h'
  let gg : N.val ⟶ M.val := b.map (R0.map e.inv)
  refine ⟨⟨sectionsMap gg, ?_, ?_⟩⟩
  · rw [← tv336_sectionsMap_comp]
    have hm : Homotopy (tv336_asComplexMap (ff ≫ gg))
        (tv336_asComplexMap (𝟙 M.val)) := by
      change Homotopy (R0.map (e.hom ≫ e.inv)) (R0.map (𝟙 I))
      exact R.mapHomotopy e.homotopyHomInvId
    exact (tv336_sectionsMap_homotopy hm).trans
      ((congrArg DerivedCategory.Q.map ((lim : (Cᵒᵖ ⥤ Cx) ⥤ Cx).map_id M.val)).trans
        (DerivedCategory.Q.map_id _))
  · rw [← tv336_sectionsMap_comp]
    have hm : Homotopy (tv336_asComplexMap (gg ≫ ff))
        (tv336_asComplexMap (𝟙 N.val)) := by
      change Homotopy (R0.map (e.inv ≫ e.hom)) (R0.map (𝟙 K))
      exact R.mapHomotopy e.homotopyInvHomId
    exact (tv336_sectionsMap_homotopy hm).trans
      ((congrArg DerivedCategory.Q.map ((lim : (Cᵒᵖ ⥤ Cx) ⥤ Cx).map_id N.val)).trans
        (DerivedCategory.Q.map_id _))



private theorem tv336_cancelLocal {C : Type*} [Category* C] [HasLimitsOfShape Cᵒᵖ Cx]
    [HasLimitsOfShape Cᵒᵖ ModH] {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F G H : Cᵒᵖ ⥤ Cx} (a : F ⟶ G) (ha : IsLocalQuasiIso J a)
    (hH : ∀ n, Presheaf.IsSheaf J (termPresheaf H n))
    (hi : ∀ n, Injective (⟨termPresheaf H n, hH n⟩ : Sheaf J ModH))
    (hb : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((H.obj U).X n))
    {f g : G ⟶ H}
    (h : Homotopy (tv336_asComplexMap a ≫ tv336_asComplexMap f)
      (tv336_asComplexMap a ≫ tv336_asComplexMap g)) :
    sectionsMap f = sectionsMap g := by
  let L := presheafToSheaf J ModH
  let R := sheafToPresheaf J ModH
  let LL := L.mapHomologicalComplex (ComplexShape.up ℤ)
  let RR := R.mapHomologicalComplex (ComplexShape.up ℤ)
  let A : LL ⊣ RR := tv336_modelAdjunction J
  let I := tv336_sheafComplex H hH
  let ff := LL.map (tv336_asComplexMap f) ≫ A.counit.app I
  let gg := LL.map (tv336_asComplexMap g) ≫ A.counit.app I
  obtain ⟨m, hm⟩ := hb
  have hzero (n : ℤ) (hn : n < m) : IsZero (I.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (hm n hn U).eq_of_src _ _
  have hI : I.IsKInjective := tv336_injectiveComplex I hi ⟨m, hzero⟩
  have := (tv336_localIff J a).mp ha
  have hh := (L.mapHomotopy h).compRight (A.counit.app I)
  change Homotopy (LL.map (tv336_asComplexMap a ≫ tv336_asComplexMap f) ≫ A.counit.app I)
    (LL.map (tv336_asComplexMap a ≫ tv336_asComplexMap g) ≫ A.counit.app I) at hh
  simp only [LL.map_comp] at hh
  have hh' : Homotopy (LL.map (tv336_asComplexMap a) ≫ ff)
      (LL.map (tv336_asComplexMap a) ≫ gg) := hh
  obtain ⟨h'⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (I := I) (LL.map (tv336_asComplexMap a)) hh'
  have hn (p : G ⟶ H) :
      A.unit.app (tv336_asComplex G) ≫ RR.map
          (LL.map (tv336_asComplexMap p) ≫ A.counit.app I) = tv336_asComplexMap p := by
    let pp : tv336_asComplex G ⟶ RR.obj I := tv336_asComplexMap p
    exact (A.homEquiv_unit _ _ _).symm.trans
      ((congrArg (A.homEquiv _ I) (A.homEquiv_counit _ _ pp).symm).trans
        ((A.homEquiv _ I).apply_symm_apply pp))
  have hp := (R.mapHomotopy h').compLeft (A.unit.app (tv336_asComplex G))
  change Homotopy (A.unit.app (tv336_asComplex G) ≫ RR.map ff)
    (A.unit.app (tv336_asComplex G) ≫ RR.map gg) at hp
  dsimp only [ff, gg] at hp
  rw [hn f, hn g] at hp
  exact tv336_sectionsMap_homotopy hp

private def tv336_whiskerHomotopy {C E : Type*} [Category* C] [Category* E]
    (u : E ⥤ C) {F G : Cᵒᵖ ⥤ Cx} {f g : F ⟶ G}
    (h : Homotopy (tv336_asComplexMap f) (tv336_asComplexMap g)) :
    Homotopy (tv336_asComplexMap (Functor.whiskerLeft u.op f))
      (tv336_asComplexMap (Functor.whiskerLeft u.op g)) :=
  ((Functor.whiskeringLeft _ _ ModH).obj u.op).mapHomotopy h

private theorem tv336_sectionsNaturality {C E : Type*} [Category* C] [Category* E]
    [HasLimitsOfShape Cᵒᵖ Cx] [HasLimitsOfShape Eᵒᵖ Cx] (u : E ⥤ C)
    {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    sectionsRestrict u F ≫ sectionsMap (Functor.whiskerLeft u.op f) =
      sectionsMap f ≫ sectionsRestrict u G := by
  unfold sectionsRestrict sectionsMap globalSections
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 1
  apply limit.hom_ext
  intro U
  simp only [Category.assoc, limMap_π, limit.pre_π_assoc, limit.pre_π,
    Functor.whiskerLeft_app]


end SectionMaps

namespace ThreeValues

variable (T : ThreeValues Y)

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3). The map
`RΓ(Cris_q(X), 𝒪) ⟶ C_ℋ^Zar(X)`: restrict the diagram from affine étale charts to affine opens
and apply the sheafification map. -/
@[expose] def siteToZariski : T.site.sections ⟶ T.zar.sections :=
  sectionsRestrict (openChart Y) T.site.val ≫ sectionsMap T.siteZar

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3). The map `C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)`: the
sheafification map on affine opens, followed by the identification of the global sections of the
étale hypersheaf computed on affine opens and on affine étale charts. -/
@[expose] def zariskiToEtale : T.zar.sections ⟶ T.et.sections :=
  sectionsMap T.zarEt ≫ (restrictIso T.et).inv

/-- Paper: Complete §I.2.3.1, p. 63. The composite of the two maps of (I.2.3.1.3) is the map
obtained directly by étale sheafification: any map `c` of the resolution of the affine rule to the
étale model under the affine rule induces it. -/
theorem siteToZariski_zariskiToEtale (c : T.site.val ⟶ T.et.val) (hc : T.site.unit ≫ c = T.et.unit) :
    T.siteToZariski ≫ T.zariskiToEtale = sectionsMap c := by
  let u := (openChart Y).op
  let a := Functor.whiskerLeft u T.site.unit
  let f := T.siteZar ≫ T.zarEt
  let g := Functor.whiskerLeft u c
  have he : a ≫ f = a ≫ g := by
    have h₁ : a ≫ T.siteZar = T.zar.unit := T.unit_siteZar
    have h₂ : T.zar.unit ≫ T.zarEt = Functor.whiskerLeft u T.et.unit := T.unit_zarEt
    have h₃ : a ≫ g = Functor.whiskerLeft u T.et.unit :=
      (Functor.whiskerLeft_comp u T.site.unit c).symm.trans
        (congrArg (Functor.whiskerLeft u) hc)
    exact (Category.assoc a T.siteZar T.zarEt).symm.trans
      ((congrArg (fun k : openRule Y ⟶ T.zar.val => k ≫ T.zarEt) h₁).trans
        (h₂.trans h₃.symm))
  have : QuasiIso (tv336_asComplexMap a) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    change QuasiIso (T.site.unit.app (u.obj U))
    exact tv336_bottomQuasiIso T.site.unit T.site.isLocal (u.obj U)
  let K := tv336_asComplex (u ⋙ T.et.val)
  have hinj (n : ℤ) : Injective (K.X n) :=
    tv336_restrictInjective Y ⟨termPresheaf T.et.val n, T.et.isSheaf n⟩ (T.et.injective n)
  obtain ⟨m, hm⟩ := T.et.bounded
  have : K.IsStrictlyGE m := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext U
    exact (hm n hn (u.obj U)).eq_of_src _ _
  have : K.IsKInjective := CochainComplex.isKInjective_of_injective K m
  have hh : Homotopy (tv336_asComplexMap a ≫ tv336_asComplexMap f)
      (tv336_asComplexMap a ≫ tv336_asComplexMap g) :=
    Homotopy.ofEq (congrArg tv336_asComplexMap he)
  obtain ⟨homotopy⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (tv336_asComplexMap a) hh
  have hfg := tv336_sectionsMap_homotopy homotopy
  have hnat : sectionsRestrict (openChart Y) T.site.val ≫ sectionsMap g =
      sectionsMap c ≫ sectionsRestrict (openChart Y) T.et.val := by
    unfold sectionsRestrict sectionsMap globalSections
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    congr 1
    apply limit.hom_ext
    intro U
    change (limit.pre T.site.val u ≫ limMap g) ≫ limit.π (u ⋙ T.et.val) U =
      (limMap c ≫ limit.pre T.et.val u) ≫ limit.π (u ⋙ T.et.val) U
    simp only [Category.assoc, limMap_π, limit.pre_π_assoc, limit.pre_π, g,
      Functor.whiskerLeft_app]
  have hcomp : sectionsMap T.siteZar ≫ sectionsMap T.zarEt = sectionsMap f := by
    unfold sectionsMap globalSections
    rw [← DerivedCategory.Q.map_comp]
    exact congrArg DerivedCategory.Q.map ((lim : ((AffOpens Y)ᵒᵖ ⥤ Cx) ⥤ Cx).map_comp
      T.siteZar T.zarEt).symm
  apply (cancel_mono (restrictIso T.et).hom).1
  change ((sectionsRestrict (openChart Y) T.site.val ≫ sectionsMap T.siteZar) ≫
    (sectionsMap T.zarEt ≫ (restrictIso T.et).inv)) ≫ (restrictIso T.et).hom =
      sectionsMap c ≫ sectionsRestrict (openChart Y) T.et.val
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    hcomp, hfg, hnat]

/-- Paper: Complete §I.2.3.1, p. 63. The two maps of (I.2.3.1.3) do not depend on the choice of models,
up to isomorphisms of the three values. -/
theorem independence (T' : ThreeValues Y) :
    ∃ (a : T.site.sections ≅ T'.site.sections) (b : T.zar.sections ≅ T'.zar.sections)
      (c : T.et.sections ≅ T'.et.sections),
      T.siteToZariski ≫ b.hom = a.hom ≫ T'.siteToZariski ∧
      T.zariskiToEtale ≫ c.hom = b.hom ≫ T'.zariskiToEtale := by
  let := tv336_affineEtaleModuleLimits Y
  obtain ⟨a, ⟨ha⟩, ia⟩ := tv336_existsModelMap T.site T'.site
  obtain ⟨b, ⟨hb⟩, ib⟩ := tv336_existsModelMap T.zar T'.zar
  obtain ⟨c, ⟨hc⟩, ic⟩ := tv336_existsModelMap T.et T'.et
  let u := (openChart Y).op
  let ar := Functor.whiskerLeft u a
  let cr := Functor.whiskerLeft u c
  let α := Functor.whiskerLeft u T.site.unit
  let η := Functor.whiskerLeft u T'.site.unit
  let target := Functor.whiskerLeft u T'.et.unit
  have ha' : Homotopy (tv336_asComplexMap α ≫ tv336_asComplexMap ar)
      (tv336_asComplexMap η) :=
    tv336_whiskerHomotopy (openChart Y) (f := T.site.unit ≫ a) (g := T'.site.unit) ha
  have hc' : Homotopy
      (tv336_asComplexMap (Functor.whiskerLeft u T.et.unit) ≫ tv336_asComplexMap cr)
      (tv336_asComplexMap target) :=
    tv336_whiskerHomotopy (openChart Y) (f := T.et.unit ≫ c) (g := T'.et.unit) hc
  have hsite : tv336_asComplexMap α ≫ tv336_asComplexMap T.siteZar =
      tv336_asComplexMap T.zar.unit := congrArg tv336_asComplexMap T.unit_siteZar
  have hsite' : tv336_asComplexMap η ≫ tv336_asComplexMap T'.siteZar =
      tv336_asComplexMap T'.zar.unit := congrArg tv336_asComplexMap T'.unit_siteZar
  have h₁ : Homotopy (tv336_asComplexMap α ≫ tv336_asComplexMap (T.siteZar ≫ b))
      (tv336_asComplexMap T'.zar.unit) := by
    change Homotopy (tv336_asComplexMap α ≫
      tv336_asComplexMap T.siteZar ≫ tv336_asComplexMap b) _
    rw [← Category.assoc, hsite]
    exact hb
  have h₂ : Homotopy (tv336_asComplexMap α ≫ tv336_asComplexMap (ar ≫ T'.siteZar))
      (tv336_asComplexMap T'.zar.unit) := by
    change Homotopy (tv336_asComplexMap α ≫
      tv336_asComplexMap ar ≫ tv336_asComplexMap T'.siteZar) _
    rw [← Category.assoc]
    exact (ha'.compRight (tv336_asComplexMap T'.siteZar)).trans (Homotopy.ofEq hsite')
  have hz (n : ℤ) : Injective
      (⟨termPresheaf T'.zar.val n, Presheaf.isSheaf_bot _⟩ : Sheaf ⊥ ModH) :=
    (sheafBotEquivalence ModH).inverse.injective_obj_of_injective
      ((sheafificationAdjunction (zariski Y) ModH).map_injective _ (T'.zar.injective n))
  have hab := tv336_cancelLocal (J := ⊥) α (tv336_restrictBottomLocal T.site.isLocal _ _)
    (fun n => Presheaf.isSheaf_bot _) hz T'.zar.bounded (h₁.trans h₂.symm)
  have het : tv336_asComplexMap T.zar.unit ≫ tv336_asComplexMap T.zarEt =
      tv336_asComplexMap (Functor.whiskerLeft u T.et.unit) :=
    congrArg tv336_asComplexMap T.unit_zarEt
  have het' : tv336_asComplexMap T'.zar.unit ≫ tv336_asComplexMap T'.zarEt =
      tv336_asComplexMap target := congrArg tv336_asComplexMap T'.unit_zarEt
  have h₃ : Homotopy (tv336_asComplexMap T.zar.unit ≫ tv336_asComplexMap (T.zarEt ≫ cr))
      (tv336_asComplexMap target) := by
    change Homotopy (tv336_asComplexMap T.zar.unit ≫
      tv336_asComplexMap T.zarEt ≫ tv336_asComplexMap cr) _
    rw [← Category.assoc, het]
    exact hc'
  have h₄ : Homotopy (tv336_asComplexMap T.zar.unit ≫ tv336_asComplexMap (b ≫ T'.zarEt))
      (tv336_asComplexMap target) := by
    change Homotopy (tv336_asComplexMap T.zar.unit ≫
      tv336_asComplexMap b ≫ tv336_asComplexMap T'.zarEt) _
    rw [← Category.assoc]
    exact (hb.compRight (tv336_asComplexMap T'.zarEt)).trans (Homotopy.ofEq het')
  let hE (n : ℤ) := tv336_restrictSheafInjective Y
    ⟨termPresheaf T'.et.val n, T'.et.isSheaf n⟩ (T'.et.injective n)
  obtain ⟨k, hk⟩ := T'.et.bounded
  have hbc := tv336_cancelLocal (H := u ⋙ T'.et.val) T.zar.unit T.zar.isLocal (fun n => (hE n).choose)
    (fun n => (hE n).choose_spec) ⟨k, fun n hn U => hk n hn (u.obj U)⟩ (h₃.trans h₄.symm)
  let ea := @asIso _ _ _ _ (sectionsMap a) ia
  let eb := @asIso _ _ _ _ (sectionsMap b) ib
  let ec := @asIso _ _ _ _ (sectionsMap c) ic
  refine ⟨ea, eb, ec, ?_, ?_⟩
  · change (sectionsRestrict (openChart Y) T.site.val ≫ sectionsMap T.siteZar) ≫ sectionsMap b =
      sectionsMap a ≫ (sectionsRestrict (openChart Y) T'.site.val ≫ sectionsMap T'.siteZar)
    rw [Category.assoc, ← tv336_sectionsMap_comp, hab, tv336_sectionsMap_comp,
      ← Category.assoc, tv336_sectionsNaturality, Category.assoc]
  · apply (cancel_mono (restrictIso T'.et).hom).1
    change ((sectionsMap T.zarEt ≫ (restrictIso T.et).inv) ≫ sectionsMap c) ≫
        sectionsRestrict (openChart Y) T'.et.val =
      (sectionsMap b ≫ (sectionsMap T'.zarEt ≫ (restrictIso T'.et).inv)) ≫
        (restrictIso T'.et).hom
    have hnat : sectionsMap c ≫ sectionsRestrict (openChart Y) T'.et.val =
        (restrictIso T.et).hom ≫ sectionsMap cr := (tv336_sectionsNaturality _ c).symm
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← tv336_sectionsMap_comp]
    exact (Category.assoc _ (sectionsMap c) _).trans
      ((congrArg (fun h => (sectionsMap T.zarEt ≫ (restrictIso T.et).inv) ≫ h) hnat).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (sectionsMap T.zarEt ≫ ·)
            (Iso.inv_hom_id_assoc (restrictIso T.et) (sectionsMap cr))).trans
            ((tv336_sectionsMap_comp _ _).symm.trans hbc))))

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, and §I.2.3.1, p. 63. The first value of (I.2.3.1.3)
is the cohomology of the structure sheaf on the `q`-crystalline site of `X`: its underlying complex of
abelian groups is the derived limit of the rings `B^a_{U,V,r}` over all charts. -/
theorem site_iso_crystalline :
    Nonempty ((forget₂ (ModuleCat.{0} Habiro) AddCommGrpCat.{0}).mapDerivedCategory.obj
        T.site.sections ≅
      Crystals.Rlim (J := (Crystals.Index (Site.ChartLabels.etaleRings Y))ᵒᵖ)
        (Crystals.chartRings (Site.ChartLabels.etaleRings Y) ⋙ forget₂ CommRingCat RingCat ⋙
          forget₂ RingCat AddCommGrpCat)) := by
  sorry

section EtaleSectionsComparison

open HomologicalComplex

attribute [local instance] tv336_affineEtaleModuleLimits

local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat

private def tv336_diagramExtendIso {C : Type*} [Category* C]
    (P : CochainComplex (Cᵒᵖ ⥤ ModH) ℕ) :
    (P.extend emb).asFunctor ≅ P.asFunctor ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH :=
  NatIso.ofComponents
    (fun U => (mapHomologicalComplexExtendIso ((evaluation _ ModH).obj U) P emb).symm)
    (fun f => mapHomologicalComplexExtendIso_inv_naturality_functor
      ((evaluation _ ModH).obj _) P ((evaluation _ ModH).map f) emb)

private def tv336_diagramShiftIso {C : Type*} [Category* C]
    (P : CochainComplex (Cᵒᵖ ⥤ ModH) ℤ) (n : ℤ) :
    (P⟦n⟧).asFunctor ≅ P.asFunctor ⋙ shiftFunctor Cx n :=
  NatIso.ofComponents
    (fun U => (((evaluation _ ModH).obj U).mapHomologicalComplex upZ).commShiftIso n |>.app P)
    (fun f => (NatTrans.shift_app_comm (((evaluation _ ModH).map f).mapHomologicalComplex upZ) n P).symm)

private def tv336_chartΓ (Y : SmSch) :
    let Yid : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
    Descent.restrictCharts Y Habiro ⋙ lim ≅
      sheafToPresheaf Y.obj.smallEtaleTopology ModH ⋙ (evaluation _ _).obj (op Yid) := by
  dsimp only
  let u := Scheme.AffineEtale.Spec Y.obj
  let J := Y.obj.smallEtaleTopology
  let top : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
  let ht : IsTerminal top := IsTerminal.ofUnique (h := fun W =>
    ⟨⟨MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial⟩, fun f => by
      apply MorphismProperty.Comma.Hom.ext'
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)⟩)
  let hπ (F : Sheaf J ModH) := isIso_π_of_isInitial ht.op F.obj
  let hpre (F : Sheaf J ModH) := tv336_isIso_limitPre_dense J u F.obj F.property
  refine NatIso.ofComponents (fun F =>
    (@asIso _ _ _ _ (limit.pre F.obj u.op) (hpre F)).symm ≪≫
      @asIso _ _ _ _ (limit.π F.obj (op top)) (hπ F)) ?_
  intro F G f
  have hnat : limMap (Functor.whiskerLeft u.op f.hom) ≫ inv (limit.pre G.obj u.op) =
      inv (limit.pre F.obj u.op) ≫ limMap f.hom := by
    let := hpre F
    let := hpre G
    apply (cancel_mono (limit.pre G.obj u.op)).1
    apply limit.hom_ext
    intro V
    simp only [Category.assoc, limit.pre_π]
    rw [limit.inv_pre_π, limMap_π, limMap_π, limit.inv_pre_π_assoc]
    rfl
  change limMap (Functor.whiskerLeft u.op f.hom) ≫
      (inv (limit.pre G.obj u.op) ≫ limit.π G.obj (op top)) =
    (inv (limit.pre F.obj u.op) ≫ limit.π F.obj (op top)) ≫ f.hom.app (op top)
  rw [← Category.assoc, hnat, Category.assoc, limMap_π, Category.assoc]

private theorem tv336_etaleSectionsComparison {Y : SmSch}
    (T : ThreeValues Y) :
    Nonempty (T.et.sections ≅ (Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧) := by
  obtain ⟨I, f, hi, hf, ⟨he⟩⟩ := Descent.exists_chart_resolution Y habiroCohomologyShifted
  let J := Scheme.AffineEtale.topology Y.obj
  let A := Descent.restrictCharts Y Habiro
  let : A.Additive := by
    change (sheafToPresheaf Y.obj.smallEtaleTopology ModH ⋙
      (Functor.whiskeringLeft _ _ ModH).obj (Scheme.AffineEtale.Spec Y.obj).op).Additive
    infer_instance
  let L := presheafToSheaf J ModH
  let P := Descent.chartComplex Y habiroCohomologyShifted
  let P' := (P.extend emb)⟦(1 : ℤ)⟧
  let I' : CochainComplex (Sheaf Y.obj.smallEtaleTopology ModH) ℤ := (I.extend emb)⟦(1 : ℤ)⟧
  let V := (A.mapHomologicalComplex upZ).obj I'
  let f₀ := extendMap f emb ≫ (mapHomologicalComplexExtendIso A I emb).hom
  let f₁ : P' ⟶ V := f₀⟦(1 : ℤ)⟧' ≫
    ((A.mapHomologicalComplex upZ).commShiftIso (1 : ℤ)).inv.app (I.extend emb)
  have hf₀ : QuasiIso ((L.mapHomologicalComplex upZ).map f₀) := by
    dsimp only [f₀]
    rw [Functor.map_comp, quasiIso_iff_comp_right]
    exact (quasiIso_mapHomologicalComplex_map_extendMap_iff L emb f).2 hf
  have hf₁ : QuasiIso ((L.mapHomologicalComplex upZ).map f₁) := by
    dsimp only [f₁]
    rw [Functor.map_comp, quasiIso_iff_comp_right]
    let e := (L.mapHomologicalComplex upZ).commShiftIso (1 : ℤ)
    have hnat : (L.mapHomologicalComplex upZ).map (f₀⟦(1 : ℤ)⟧') ≫ e.hom.app _ =
        e.hom.app _ ≫ ((L.mapHomologicalComplex upZ).map f₀)⟦(1 : ℤ)⟧' :=
      Functor.commShiftIso_hom_naturality _ f₀ 1
    rw [← quasiIso_iff_comp_right _ (e.hom.app ((A.mapHomologicalComplex upZ).obj (I.extend emb))),
      hnat, quasiIso_iff_comp_left, CochainComplex.quasiIso_shift_iff]
    exact hf₀
  let pIso : P'.asFunctor ≅ chartRule Y :=
    tv336_diagramShiftIso (P.extend emb) 1 ≪≫
      Functor.isoWhiskerRight (tv336_diagramExtendIso P) (shiftFunctor Cx (1 : ℤ)) ≪≫
      Functor.isoWhiskerLeft (Descent.chartRings Y) habiroCohomologyShiftedRecovery
  let Dg := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Y.obj.AffineEtaleᵒᵖ) (V := ModH) (c := upZ)
  let u := pIso.inv ≫ Dg.map f₁
  let e := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let hI : ∀ n, Injective (I.X n) := hi
  have hI' (n : ℤ) : Injective (I'.X n) := by
    exact Injective.of_iso (CochainComplex.shiftFunctorObjXIso (I.extend emb) 1 n (n + 1) rfl).symm
      (inferInstance : Injective ((I.extend emb).X (n + 1)))
  let M : HyperModel J (chartRule Y) :=
    { val := V.asFunctor
      isSheaf := fun n => (e.inverse.obj (I'.X n)).property
      injective := fun n => e.inverse.injective_obj_of_injective (hI' n)
      bounded := by
        have hb : I'.IsStrictlyGE (-1) :=
          CochainComplex.isStrictlyGE_shift (I.extend emb) 0 1 (-1) (by decide)
        exact ⟨-1, fun n hn U =>
          ((evaluation _ ModH).obj U).map_isZero
            (A.map_isZero (I'.isZero_of_isStrictlyGE (-1) n hn))⟩
      unit := u
      isLocal := (tv336_localIff J u).2 (by
        change QuasiIso ((L.mapHomologicalComplex upZ).map
          (tv336_asComplexMap pIso.inv ≫ f₁))
        have : IsIso (tv336_asComplexMap pIso.inv) :=
          @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n =>
            (Functor.isoWhiskerRight pIso.symm (HomologicalComplex.eval _ _ n)).isIso_hom)
        let p := (L.mapHomologicalComplex upZ).map (tv336_asComplexMap pIso.inv)
        let : IsIso p := (L.mapHomologicalComplex upZ).map_isIso (tv336_asComplexMap pIso.inv)
        let : QuasiIso p := quasiIso_of_isIso p
        have hq : QuasiIso (p ≫ (L.mapHomologicalComplex upZ).map f₁) :=
          (quasiIso_iff_comp_left p _).2 hf₁
        exact ((L.mapHomologicalComplex upZ).map_comp _ _).symm ▸ hq) }
  obtain ⟨g, -, hg⟩ := tv336_existsModelMap T.et M
  let Γ := sheafToPresheaf Y.obj.smallEtaleTopology ModH ⋙
    (evaluation _ _).obj (op (MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance))
  let eΓ : A ⋙ lim ≅ Γ := tv336_chartΓ Y
  let iso : limit M.val ≅ (Γ.mapHomologicalComplex upZ).obj I' :=
    tv336_limitComplexIso M.val ≪≫
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (A ⋙ (lim : (Y.obj.AffineEtaleᵒᵖ ⥤ ModH) ⥤ ModH))) upZ).app I').symm ≪≫
      (NatIso.mapHomologicalComplex eΓ upZ).app I'
  exact ⟨@asIso _ _ _ _ (sectionsMap g) hg ≪≫ DerivedCategory.Q.mapIso iso ≪≫
    DerivedCategory.Q.mapIso (((Γ.mapHomologicalComplex upZ).commShiftIso (1 : ℤ)).app
      (I.extend emb)) ≪≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).app
      ((Γ.mapHomologicalComplex upZ).obj (I.extend emb)) ≪≫
    (shiftFunctor D (1 : ℤ)).mapIso
      (DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso Γ I emb).symm ≪≫ he.symm)⟩

end EtaleSectionsComparison

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.2). The third value of (I.2.3.1.3) agrees with the
étale hypercohomology constructed on the small étale site in Chapter I.3. That construction
takes complexes in degrees `≥ 0`, whence the shift. -/
theorem et_iso_etaleSections :
    Nonempty (T.et.sections ≅ (Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧) :=
  tv336_etaleSectionsComparison T

end ThreeValues

/-! ### Review additions: the Habiro-linear site comparison, naturality in the scheme, and general cones -/

section SiteLinear

open Crystals Site.ChartLabels

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, and §I.2.3.1, p. 63, equation (I.2.3.1.3). The first value
of (I.2.3.1.3) is the derived limit of the sheaf of rings on the `q`-crystalline site of `X`, with its
`ℋ`-linear structure: the affine rule on the charts is the structure sheaf on the site
(`siteRings`), with the scalar of `ℋ` on each chart given by the indicated residue `s ∈ S = ℤ[q]`,
and the sections `T.site.sections` are those of a hypermodel for the chart topology of that
structure sheaf. This keeps the Habiro action, which the additive comparison
`ThreeValues.site_iso_crystalline` forgets. -/
theorem site_sections_H {Y : SmSch} (T : ThreeValues Y) :
    let R := etaleRings Y
    ∃ (J : GrothendieckTopology (CrisAffine R))
      (O : (CrisAffine R)ᵒᵖ ⥤ CommAlgCat.{0} Habiro)
      (e : O ⋙ forget₂ _ CommRingCat ≅ siteRings R),
      isChartTopology R J ∧
      (∀ (W : CrisAffine R) (x : Habiro) (s : S),
        proj W.i.chart.r.val x = Ideal.Quotient.mk _ s →
        (e.hom.app (op W)).hom (algebraMap Habiro (O.obj (op W)) x) =
          (Spec.preimage W.chart.hom).hom
            (W.i.res (algebraMap _ _ (algebraMap S
              (MvPolynomial (Fin ((W.i.a.len+1)*W.i.chart.label.generators.val.card)) S) s)))) ∧
      ∃ M : HyperModel J (O ⋙ forget₂ _ (AlgCat.{0} Habiro) ⋙
        forget₂ _ (ModuleCat.{0} Habiro) ⋙ CochainComplex.singleFunctor _ (0 : ℤ)),
        Nonempty (T.site.sections ≅ M.sections) := by
  exact chartModel_site_sections T.site

end SiteLinear

open scoped Simplicial in
/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3). The three maps
`RΓ(Cris_q(X), 𝒪) ⟶ C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` are natural in the smooth scheme `X`: there are functors
`A, B, C` on `SmSchᵒᵖ`, natural transformations `u : A ⟶ B` and `v : B ⟶ C`, and identifications of
their values with the three values computed from any `ThreeValues` structure, under which `u` and `v`
are the maps of (I.2.3.1.3). On affine `X ≃ Spec R` the first functor is the affine rule `C_ℋ(R)`
through the unit of the site resolution, compatibly with pullback along substitutions. -/
theorem three_natural :
    ∃ (A B C : SmSchᵒᵖ ⥤ D) (u : A ⟶ B) (v : B ⟶ C)
      (i : ∀ Y : SmSch, ∀ T : ThreeValues Y, A.obj (op Y) ≅ T.site.sections)
      (j : ∀ Y : SmSch, ∀ T : ThreeValues Y, B.obj (op Y) ≅ T.zar.sections)
      (k : ∀ Y : SmSch, ∀ T : ThreeValues Y, C.obj (op Y) ≅ T.et.sections),
      (∀ (Y : SmSch) (T : ThreeValues Y),
        u.app (op Y) ≫ (j Y T).hom = (i Y T).hom ≫ T.siteToZariski ∧
        v.app (op Y) ≫ (k Y T).hom = (j Y T).hom ≫ T.zariskiToEtale) ∧
      ∃ a : ∀ (X : SmSch) (R : SmoothZ), (X.obj ≅ Spec R.obj) →
          (A.obj (op X) ≅ DerivedCategory.Q.obj (habiroCohomologyComplex.obj R)),
        (∀ (X : SmSch) (R : SmoothZ) (e : X.obj ≅ Spec R.obj) (T : ThreeValues X),
          let U := op (Scheme.AffineEtale.mk e.inv)
          (a X R e).hom ≫ DerivedCategory.Q.map (T.site.unit.app U) =
            (i X T).hom ≫ DerivedCategory.Q.map (limit.π T.site.val U)) ∧
        ∀ (X Y : SmSch) (R S' : SmoothZ) (e : X.obj ≅ Spec R.obj) (d : Y.obj ≅ Spec S'.obj)
          (g : Y ⟶ X) (f : R ⟶ S'), g.hom ≫ e.hom = d.hom ≫ Spec.map f.hom →
          A.map g.op ≫ (a Y S' d).hom = (a X R e).hom ≫
            DerivedCategory.Q.map (habiroCohomologyComplex.map f) := by
  sorry

/-! ### Cones of multiplication by a scalar -/

/-- The cone of multiplication by `c` on a complex of `ℋ`-modules. -/
@[expose] def scalarCone (c : Habiro) (K : Cx) : Cx := CochainComplex.mappingCone (c • 𝟙 K)

/-- The map of cones of multiplication by `c` induced by a map of complexes. -/
@[expose] def scalarConeMap (c : Habiro) {K L : Cx} (f : K ⟶ L) : scalarCone c K ⟶ scalarCone c L :=
  CochainComplex.mappingCone.map (c • 𝟙 K) (c • 𝟙 L) f f (by simp)

theorem scalarConeMap_id (c : Habiro) (K : Cx) : scalarConeMap c (𝟙 K) = 𝟙 (scalarCone c K) :=
  CochainComplex.mappingCone.map_id (c • 𝟙 K)

theorem scalarConeMap_comp (c : Habiro) {K L M : Cx} (f : K ⟶ L) (g : L ⟶ M) :
    scalarConeMap c (f ≫ g) = scalarConeMap c f ≫ scalarConeMap c g :=
  CochainComplex.mappingCone.map_comp (c • 𝟙 K) (c • 𝟙 L) (c • 𝟙 M) f f _ g g _

/-- Paper: Complete §I.2.3.3, p. 64. The functor `K ↦ K /ᴸ c` on complexes, the cone of multiplication by
`c`. -/
@[expose] def scalarConeFunctor (c : Habiro) : Cx ⥤ Cx where
  obj := scalarCone c
  map := scalarConeMap c
  map_id := scalarConeMap_id c
  map_comp := scalarConeMap_comp c

/-- Paper: Complete §I.2.3.3, p. 64. For a regular element `c` of `ℋ` the cone of multiplication by `c`
represents the derived reduction `K ⊗ᴸ ℋ/(c)`, naturally in `K`. -/
theorem scalarCone_iso_derivedReduction (c : Habiro) (hc : IsSMulRegular Habiro c) :
    Nonempty (scalarConeFunctor c ⋙ DerivedCategory.Q ≅
      DerivedCategory.Q ⋙ derivedReduction c) := by
  sorry

/-- Paper: Complete §I.2.3.1, p. 63. Hypersheafification and derived sections commute with the cone of
multiplication by a scalar, for any topology: the sections of the hypersheaf associated to the
diagram of cones are the cone on the sections. -/
theorem sections_scalarCone {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
    [HasLimitsOfShape Cᵒᵖ Cx] {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Cx} (c : Habiro)
    (hc : IsSMulRegular Habiro c) (M : HyperModel J F)
    (N : HyperModel J (F ⋙ scalarConeFunctor c)) :
    Nonempty (N.sections ≅ (derivedReduction c).obj M.sections) := by
  sorry

section ConeModels

open CochainComplex Pretriangulated
local notation "upZ" => ComplexShape.up ℤ

/-- Mapping cones commute naturally with degreewise additive functors. -/
private theorem tvCone_coneComparison_natural {C B : Type*} [Category C] [Category B]
    [Preadditive C] [Preadditive B] [HasBinaryBiproducts C] [HasBinaryBiproducts B]
    (H : C ⥤ B) [H.Additive] {F₁ G₁ F₂ G₂ : CochainComplex C ℤ}
    (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂) (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (hf : φ₁ ≫ g = f ≫ φ₂)
    (hf' : (H.mapHomologicalComplex upZ).map φ₁ ≫ (H.mapHomologicalComplex upZ).map g =
      (H.mapHomologicalComplex upZ).map f ≫ (H.mapHomologicalComplex upZ).map φ₂) :
    mappingCone.map _ _ ((H.mapHomologicalComplex upZ).map f)
        ((H.mapHomologicalComplex upZ).map g) hf' ≫
        (mappingCone.mapHomologicalComplexIso φ₂ H).inv =
      (mappingCone.mapHomologicalComplexIso φ₁ H).inv ≫
        (H.mapHomologicalComplex upZ).map (mappingCone.map φ₁ φ₂ f g hf) := by
  ext n
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ₂ H n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq φ₁ H n (n + 1) rfl]
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  all_goals
    simp only [Functor.mapHomologicalComplex_obj_X, Int.reduceNeg, mappingCone.map,
      mappingCone.mapHomologicalComplexXIso'_inv, Preadditive.comp_add,
      mappingCone.inl_v_desc_f_assoc, mappingCone.inr_f_desc_f_assoc,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, Category.assoc, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, comp_zero, add_zero, zero_add, Preadditive.add_comp]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp only [Int.reduceNeg, mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f]

variable {C : Type*} [Category.{0} C]

private def tvCone_asComplex : (Cᵒᵖ ⥤ Cx) ⥤ CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  obj := tv336_asComplex
  map := tv336_asComplexMap
  map_id _ := rfl
  map_comp _ _ := rfl

section ConeEvaluation

open CochainComplex.HomComplex HomologicalComplex

variable (r : Habiro) (P : Cᵒᵖ ⥤ Cx)

private def tvCone_evalScalarCone (x : Cᵒᵖ) :
    (P ⋙ scalarConeFunctor r).obj x ≅
      (((evaluation _ ModH).obj x).mapHomologicalComplex upZ).obj
        (mappingCone (tvCone_asComplex.map (r • 𝟙 P))) :=
  (mappingCone.mapHomologicalComplexIso (tvCone_asComplex.map (r • 𝟙 P))
    ((evaluation _ ModH).obj x)).symm

private theorem tvCone_evalScalarCone_natural {x y : Cᵒᵖ} (g : x ⟶ y) (i : ℤ) :
    ((P ⋙ scalarConeFunctor r).map g).f i ≫ (tvCone_evalScalarCone r P y).hom.f i =
    (tvCone_evalScalarCone r P x).hom.f i ≫ ((mappingCone (tvCone_asComplex.map (r • 𝟙 P))).X i).map g := by
  let p := tvCone_asComplex.map (r • 𝟙 P)
  let a := (mappingCone.inl p).v (i + 1) i (by omega)
  let b := (mappingCone.inr p).f i
  have he (z : Cᵒᵖ) : (tvCone_evalScalarCone r P z).hom.f i =
      (mappingCone.fst (r • 𝟙 (P.obj z))).val.v i (i + 1) rfl ≫ a.app z +
        (mappingCone.snd (r • 𝟙 (P.obj z))).v i i (add_zero i) ≫ b.app z := by rfl
  rw [he, he]
  change (mappingCone.map _ _ (P.map g) (P.map g) ((r • 𝟙 P).naturality g).symm).f i ≫ _ = _
  apply mappingCone.ext_from (r • 𝟙 (P.obj x)) (i + 1) i rfl
  · erw [mappingCone.map, mappingCone.inl_v_desc_f_assoc, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Category.assoc, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero,
      ← Category.assoc _ (_ + _) _, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]
    exact a.naturality g
  · erw [mappingCone.map, mappingCone.inr_f_desc_f_assoc, comp_f, Category.assoc,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add, ← Category.assoc _ (_ + _) _,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add]
    exact b.naturality g

private def tvCone_diagramScalarConeIso :
    tvCone_asComplex.obj (P ⋙ scalarConeFunctor r) ≅ mappingCone (tvCone_asComplex.map (r • 𝟙 P)) :=
  Hom.isoOfComponents (fun i => NatIso.ofComponents
    (fun x => Hom.isoApp (tvCone_evalScalarCone r P x) i) (fun g => tvCone_evalScalarCone_natural r P g i))
    (fun i j _ => by
      apply NatTrans.ext
      funext x
      exact (tvCone_evalScalarCone r P x).hom.comm i j)

end ConeEvaluation

/-- The map of cones of a local quasi-isomorphism is again a local quasi-isomorphism.
After sheafification this follows from the morphism of distinguished triangles. -/
private theorem tvCone_localQuasiIso_scalarCone {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) (hf : IsLocalQuasiIso J f) (r : Habiro) :
    IsLocalQuasiIso J (Functor.whiskerRight f (scalarConeFunctor r)) := by
  rw [tv336_localIff J] at hf ⊢
  let A := tvCone_asComplex (C := C)
  let H := presheafToSheaf J ModH
  let E := H.mapHomologicalComplex upZ
  let a := A.map (r • 𝟙 F)
  let b := A.map (r • 𝟙 G)
  let u := A.map f
  have e : a ≫ u = u ≫ b := by
    dsimp only [a, b, u]
    rw [← A.map_comp, ← A.map_comp, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have e' : E.map a ≫ E.map u = E.map u ≫ E.map b := by
    rw [← E.map_comp, ← E.map_comp, e]
  have hi : IsIso (DerivedCategory.Q.map (E.map u)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  have h₁ : QuasiIso (mappingCone.map _ _ _ _ e') := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map
      (mappingCone.triangleMap _ _ _ _ e')) (DerivedCategory.mappingCone_triangle_distinguished _)
      (DerivedCategory.mappingCone_triangle_distinguished _) hi hi
  have h₂ : QuasiIso (E.map (mappingCone.map _ _ _ _ e)) := by
    rw [← quasiIso_iff_comp_left (mappingCone.mapHomologicalComplexIso a H).inv,
      ← tvCone_coneComparison_natural H a b u u e e', quasiIso_iff_comp_right]
    exact h₁
  have he : A.map (Functor.whiskerRight f (scalarConeFunctor r)) ≫ (tvCone_diagramScalarConeIso r G).hom =
      (tvCone_diagramScalarConeIso r F).hom ≫ mappingCone.map _ _ _ _ e := by
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext x
    let V := (evaluation Cᵒᵖ ModH).obj x
    let W := V.mapHomologicalComplex upZ
    exact congrArg (fun k => k.f n) (tvCone_coneComparison_natural V a b u u e
      (by rw [← W.map_comp, ← W.map_comp, e]))
  change QuasiIso (E.map (A.map (Functor.whiskerRight f (scalarConeFunctor r))))
  rw [← quasiIso_iff_comp_right _ (E.map (tvCone_diagramScalarConeIso r G).hom),
    ← E.map_comp, he, E.map_comp, quasiIso_iff_comp_left]
  exact h₂

/-- The degree n term of the cone is a biproduct of two injective sheaves. -/
private theorem tvCone_scalarCone_terms {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M : HyperModel J F) (r : Habiro) (n : ℤ) :
    ∃ h : Presheaf.IsSheaf J (termPresheaf (M.val ⋙ scalarConeFunctor r) n),
      Injective (⟨_, h⟩ : Sheaf J ModH) := by
  let X (i : ℤ) : Sheaf J ModH := ⟨_, M.isSheaf i⟩
  have hX (i : ℤ) : Injective (X i) := M.injective i
  let L := sheafToPresheaf J ModH
  have := preservesBinaryBiproducts_of_preservesBinaryProducts L
  let a := tvCone_asComplex.map (r • 𝟙 M.val)
  let e : L.obj (X (n + 1) ⊞ X n) ≅ termPresheaf (M.val ⋙ scalarConeFunctor r) n :=
    L.mapBiprod _ _ ≪≫ (HomologicalComplex.homotopyCofiber.XIsoBiprod a n (n + 1) rfl).symm ≪≫
      (HomologicalComplex.Hom.isoApp (tvCone_diagramScalarConeIso r M.val) n).symm
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mp (X (n + 1) ⊞ X n).property, ?_⟩
  exact Injective.of_iso (ObjectProperty.isoMk _ e) (inferInstanceAs (Injective (X (n + 1) ⊞ X n)))

private def tvCone_scalarCone_model {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M : HyperModel J F) (r : Habiro) :
    HyperModel J (F ⋙ scalarConeFunctor r) where
  val := M.val ⋙ scalarConeFunctor r
  isSheaf n := (tvCone_scalarCone_terms M r n).choose
  injective n := (tvCone_scalarCone_terms M r n).choose_spec
  bounded := by
    obtain ⟨b, hb⟩ := M.bounded
    refine ⟨b - 1, fun n hn U => ?_⟩
    exact (mappingCone.isZero_X_iff _ n).mpr ⟨hb (n + 1) (by omega) U, hb n (by omega) U⟩
  unit := Functor.whiskerRight M.unit (scalarConeFunctor r)
  isLocal := tvCone_localQuasiIso_scalarCone M.unit M.isLocal r

private def tvCone_limitIso [HasLimitsOfShape Cᵒᵖ Cx] [HasLimitsOfShape Cᵒᵖ ModH]
    (P : Cᵒᵖ ⥤ Cx) (r : Habiro) :
    limit (P ⋙ scalarConeFunctor r) ≅ scalarCone r (limit P) := by
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have : L.Linear Habiro := ⟨fun f r => by
    apply limit.hom_ext
    intro U
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  let e := tv336_limitComplexIso P
  let a : tv336_asComplex P ⟶ tv336_asComplex P := tvCone_asComplex.map (r • 𝟙 P)
  let G := L.mapHomologicalComplex upZ
  have ha : a = r • 𝟙 (tv336_asComplex P) := rfl
  have hG : G.map a = r • 𝟙 (G.obj (tv336_asComplex P)) := by
    rw [ha, Functor.map_smul, CategoryTheory.Functor.map_id]
  refine tv336_limitComplexIso (P ⋙ scalarConeFunctor r) ≪≫
    G.mapIso (tvCone_diagramScalarConeIso r P) ≪≫
    mappingCone.mapHomologicalComplexIso a L ≪≫ ?_
  change mappingCone (G.map a) ≅ scalarCone r (limit P)
  exact eqToIso (congrArg (fun t : G.obj (tv336_asComplex P) ⟶ _ => mappingCone t) hG) ≪≫
    (scalarConeFunctor r).mapIso e.symm

private theorem tvCone_iteratedModel [HasLimitsOfShape Cᵒᵖ Cx] [HasLimitsOfShape Cᵒᵖ ModH]
    {J : GrothendieckTopology C} [HasSheafify J ModH] {F : Cᵒᵖ ⥤ Cx}
    (M : HyperModel J F) (cs : List Habiro) :
    ∃ P : HyperModel J (F ⋙ cs.foldl (fun G c => G ⋙ scalarConeFunctor c) (𝟭 Cx)),
      Nonempty (limit P.val ≅ (cs.foldl (fun G c => G ⋙ scalarConeFunctor c) (𝟭 Cx)).obj
        (limit M.val)) := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨M, ⟨Iso.refl _⟩⟩
  | append_singleton cs c ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨P, ⟨e⟩⟩ := ih
    exact ⟨tvCone_scalarCone_model P c,
      ⟨tvCone_limitIso P.val c ≪≫ (scalarConeFunctor c).mapIso e⟩⟩

end ConeModels

/-- Paper: Complete §I.2.3.1, p. 63, and §I.2.3.3, p. 64. Hypersheafification and derived sections
commute with any finite succession of cones of multiplication by scalars `cs : List ℋ`, with no
regularity assumption: the sections of the hypersheaf associated to the diagram of iterated cones are
the iterated cone on the sections `lim M.val`, computed in the category of complexes. For `c = 0` on
`ℋ[0]` the cone has `H⁻¹ = ℋ`, so this cannot be compared with `K ⊗ᴸ ℋ/(c)` without regularity. -/
theorem sections_cones {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
    [HasLimitsOfShape Cᵒᵖ Cx] {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Cx}
    (cs : List Habiro) (M : HyperModel J F)
    (N : HyperModel J (F ⋙ cs.foldl (fun G c => G ⋙ scalarConeFunctor c) (𝟭 Cx))) :
    Nonempty (N.sections ≅ DerivedCategory.Q.obj
      ((cs.foldl (fun G c => G ⋙ scalarConeFunctor c) (𝟭 Cx)).obj (limit M.val))) := by
  let : HasLimitsOfSize.{0, 0} ModH := ⟨fun _ _ => inferInstance⟩
  let : HasLimitsOfShape Cᵒᵖ ModH := hasLimitsOfShape_of_essentiallySmall.{0} _ _
  let : HasSheafify J ModH := hasSheafifyEssentiallySmallSite J ModH
  obtain ⟨P, ⟨e⟩⟩ := tvCone_iteratedModel M cs
  obtain ⟨f, -, hf⟩ := tv336_existsModelMap N P
  exact ⟨@asIso _ _ _ _ (sectionsMap f) hf ≪≫ DerivedCategory.Q.mapIso e⟩

end Masullo.Complete.Globalisation
