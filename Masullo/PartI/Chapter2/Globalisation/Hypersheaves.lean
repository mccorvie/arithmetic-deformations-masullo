module

public import Masullo.PartI.Chapter2.LabelledSite.ChartLabels
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Core
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Sites.Spaces
import Masullo.PartI.Chapter2.Globalisation.Hypersheaves_Imports

/-! # The affine rule and its two hypersheaves (Complete §I.2.3.1, pp. 63–64)

On a smooth scheme `X` over `ℤ` the affine rule `U ↦ C_ℋ(A_U)` of equation (I.2.3.1.1) is the
functor `Masullo.ADII.Hab.habiroCohomologyComplex` (the strict complex-valued model of `C_ℋ`)
restricted to the affine étale charts of `X`, or to its affine opens.

Derived sections of the hypersheaf associated to a diagram of complexes `F` for a topology `J` are
computed by a `HyperModel J F`: a diagram of complexes whose terms are injective `J`-sheaves, with a
map from `F` which is an isomorphism on the associated sheaves of cohomology. For the trivial topology
this is an injective resolution of the diagram, so that its sections are the derived limit
`R lim F`. The three values of equation (I.2.3.1.3) are the sections of three such models. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)

/-! ### Models of the associated hypersheaf -/

section Models

variable {C : Type*} [Category* C]

/-- The presheaf of `ℋ`-modules in degree `n` of a diagram of complexes. -/
@[expose] def termPresheaf (G : Cᵒᵖ ⥤ Cx) (n : ℤ) : Cᵒᵖ ⥤ ModH :=
  G ⋙ HomologicalComplex.eval _ _ n

/-- The presheaf of cohomology in degree `n` of a diagram of complexes. -/
@[expose] def homologyPresheaf (G : Cᵒᵖ ⥤ Cx) (n : ℤ) : Cᵒᵖ ⥤ ModH :=
  G ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Paper: Complete §I.2.3.1, p. 63. A map of diagrams of complexes which induces an isomorphism on the
sheaves associated to the presheaves of cohomology: in every degree the map of presheaves belongs to
the class `J.W` of maps inverted by sheafification. -/
@[expose] def IsLocalQuasiIso (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ Cx} (φ : F ⟶ G) : Prop :=
  ∀ n : ℤ, J.W (A := ModH)
    (Functor.whiskerRight φ (HomologicalComplex.homologyFunctor _ _ n) :
      homologyPresheaf F n ⟶ homologyPresheaf G n)

/-- Paper: Complete §I.2.3.1, p. 63. A model of the hypersheaf associated to the diagram of complexes
`F` for the topology `J`: a bounded below complex `val` of injective `J`-sheaves with a map
`unit : F ⟶ val` inducing isomorphisms on the associated sheaves of cohomology. The value of
`val` at `U` represents the derived sections over `U` of the hypersheafification of `F`.

For the trivial topology `⊥` every presheaf is a sheaf, and `val` is an injective resolution of the
diagram `F`. -/
structure HyperModel (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Cx) where
  val : Cᵒᵖ ⥤ Cx
  isSheaf : ∀ n : ℤ, Presheaf.IsSheaf J (termPresheaf val n)
  injective : ∀ n : ℤ, Injective (⟨termPresheaf val n, isSheaf n⟩ : Sheaf J ModH)
  bounded : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((val.obj U).X n)
  unit : F ⟶ val
  isLocal : IsLocalQuasiIso J unit

variable {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Cx}

section HyperModelConstruction

/-- Repackage the diagram as a cochain complex of presheaves. -/
private def w356_33_asComplex {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) :
    CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  X := termPresheaf F
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
  shape i j h := NatTrans.ext (funext fun U => (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)

private def w356_33_asComplexMap {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    w356_33_asComplex F ⟶ w356_33_asComplex G where
  f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

/-- Taking homology of the presheaf complex agrees with taking it at each object. -/
private def w356_33_diagramHomologyIso {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n) ≅
      (w356_33_asComplex F).homology n :=
  NatIso.ofComponents
    (fun U => ((w356_33_asComplex F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (w356_33_asComplex F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

/-- Exactness of sheafification identifies local quasi-isomorphisms with quasi-isomorphisms
of the sheafified complexes. -/
private theorem w356_33_localIff {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (w356_33_asComplexMap f)) := by
  unfold IsLocalQuasiIso
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) (ComplexShape.up ℤ) n
  let φ := sc.map (w356_33_asComplexMap f)
  have hn : (Functor.whiskerRight f H) ≫ (w356_33_diagramHomologyIso G n).hom =
      (w356_33_diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  have h : a.map (Functor.whiskerRight f H) ≫ a.map (w356_33_diagramHomologyIso G n).hom =
      a.map (w356_33_diagramHomologyIso F n).hom ≫ a.map (ShortComplex.homologyMap φ) := by
    rw [← a.map_comp, ← a.map_comp, hn]
  have h' := ShortComplex.mapHomologyIso_hom_naturality φ a
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  let x := a.map (Functor.whiskerRight f H)
  let y := a.map (ShortComplex.homologyMap φ)
  let eF := a.map (w356_33_diagramHomologyIso F n).hom
  let eG := a.map (w356_33_diagramHomologyIso G n).hom
  let bF := (((w356_33_asComplex F).sc n).mapHomologyIso a).hom
  let bG := (((w356_33_asComplex G).sc n).mapHomologyIso a).hom
  let z := ShortComplex.homologyMap (a.mapShortComplex.map φ)
  have hxy : x ≫ eG = eF ≫ y := h
  have hzy : z ≫ bG = bF ≫ y := h'
  exact (isIso_comp_right_iff x eG).symm.trans
    (((congrArg IsIso hxy).to_iff.trans (isIso_comp_left_iff eF y)).trans
      ((isIso_comp_left_iff bF y).symm.trans
        ((congrArg IsIso hzy).symm.to_iff.trans (isIso_comp_right_iff z bG))))

private def w356_33_modelAdjunction {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] :=
  (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

private theorem w356_33_isIsoComplexCounit {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] (K : CochainComplex (Sheaf J ModH) ℤ) :
    IsIso ((w356_33_modelAdjunction J).counit.app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  change IsIso ((sheafificationAdjunction J ModH).counit.app (K.X n))
  infer_instance

end HyperModelConstruction

/-- Paper: Complete §I.2.3.1, p. 63. Every bounded below diagram of complexes on an essentially small
category has a model of its hypersheafification. -/
theorem exists_hyperModel {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
    (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Cx)
    (hF : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((F.obj U).X n)) : Nonempty (HyperModel J F) := by
  let : HasSheafify J ModH := hasSheafifyEssentiallySmallSite J ModH
  let : IsGrothendieckAbelian.{0} (Sheaf J ModH) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J ModH
  let P := w356_33_asComplex F
  let L := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L ⊣ R := w356_33_modelAdjunction J
  obtain ⟨m, hm⟩ := hF
  have hzero (n : ℤ) (hn : n < m) : IsZero (P.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext U
    exact (hm n hn U).eq_of_src _ _
  have hbound : CochainComplex.IsStrictlyGE (L.obj P) m :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn =>
      (presheafToSheaf J ModH).map_isZero (hzero n hn)
  obtain ⟨I, i, hi, hinj, hI⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (L.obj P) m
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Cᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  let V := B.obj (R.obj I)
  let f := A.homEquiv P I i
  let u : F ⟶ V := B.map f
  have hc := w356_33_isIsoComplexCounit J I
  have hf' : L.map f ≫ A.counit.app I = i :=
    (A.homEquiv_counit P I f).symm.trans ((A.homEquiv P I).symm_apply_apply _)
  have hloc : IsLocalQuasiIso J u := (w356_33_localIff J u).2 (by
    change QuasiIso (L.map f)
    rw [← quasiIso_iff_comp_right _ (A.counit.app I), hf']
    exact hi)
  refine ⟨⟨V, (fun n => (I.X n).property), hinj, ?_, u, hloc⟩⟩
  exact ⟨m, fun n hn U =>
    ((evaluation _ ModH).obj U).map_isZero
      ((sheafToPresheaf J ModH).map_isZero (I.isZero_of_isStrictlyGE m n hn))⟩

/-- The global sections of a diagram of complexes, as an object of `D(ℋ)`: the class of its limit.
For the diagram of a `HyperModel` these are the derived global sections of the hypersheaf. -/
@[expose] def globalSections [HasLimitsOfShape Cᵒᵖ Cx] (G : Cᵒᵖ ⥤ Cx) : D :=
  DerivedCategory.Q.obj (limit G)

/-- Paper: Complete §I.2.3.1, p. 63. The derived global sections of the hypersheaf associated to `F`
for the topology `J`, computed with a model. For `J = ⊥` this is the derived limit of `F`. -/
@[expose] def HyperModel.sections [HasLimitsOfShape Cᵒᵖ Cx] (M : HyperModel J F) : D :=
  globalSections M.val

/-- The map on global sections of a map of diagrams of complexes. -/
@[expose] def sectionsMap [HasLimitsOfShape Cᵒᵖ Cx] {G G' : Cᵒᵖ ⥤ Cx} (φ : G ⟶ G') :
    globalSections G ⟶ globalSections G' :=
  DerivedCategory.Q.map (limMap φ)

/-- The restriction of global sections along a functor `u : B ⥤ C` of charts. -/
@[expose] def sectionsRestrict {B : Type*} [Category* B] [HasLimitsOfShape Cᵒᵖ Cx]
    [HasLimitsOfShape Bᵒᵖ Cx] (u : B ⥤ C) (G : Cᵒᵖ ⥤ Cx) :
    globalSections G ⟶ globalSections (u.op ⋙ G) :=
  DerivedCategory.Q.map (limit.pre G u.op)

end Models

/-! ### Affine étale charts and affine opens -/

variable (Y : SmSch)

/-- Limits of complexes over the affine étale charts exist, since these charts form an essentially
small category. -/
instance instHasLimitsAffineEtaleGlobalisation : HasLimitsOfShape (Y.obj.AffineEtale)ᵒᵖ Cx :=
  haveI : HasLimitsOfSize.{0, 0} Cx := ⟨fun _ _ => inferInstance⟩
  hasLimitsOfShape_of_essentiallySmall.{0} _ _

/-- The opens `U` of `X` with a given property, ordered by inclusion. It is used for the affine
opens and for the connected affine opens. -/
@[expose] def OpensWith (P : Y.obj.Opens → Prop) : Type := {U : Y.obj.Opens // P U}

instance instPreorderOpensWith (P : Y.obj.Opens → Prop) : Preorder (OpensWith Y P) :=
  inferInstanceAs (Preorder {U : Y.obj.Opens // P U})

theorem OpensWith.le_iff {P : Y.obj.Opens → Prop} {U V : OpensWith Y P} : U ≤ V ↔ U.1 ≤ V.1 :=
  Iff.rfl

/-- Paper: Complete §I.2.3.1, p. 63. The affine opens of `X`. -/
@[expose] def AffOpens : Type := OpensWith Y (fun U => IsAffineOpen U)

instance instPreorderAffOpens : Preorder (AffOpens Y) :=
  inferInstanceAs (Preorder (OpensWith Y _))

/-- Paper: Complete §I.2.3.2, p. 64. The basis `𝒰°` of nonempty connected affine opens of `X`. -/
@[expose] def ConnOpens : Type :=
  OpensWith Y (fun U => IsAffineOpen U ∧ _root_.IsConnected (U : Set Y.obj))

instance instPreorderConnOpens : Preorder (ConnOpens Y) :=
  inferInstanceAs (Preorder (OpensWith Y _))

/-- The inclusion of the nonempty connected affine opens in the affine opens. -/
@[expose] def connIncl : ConnOpens Y ⥤ AffOpens Y where
  obj U := ⟨U.1, U.2.1⟩
  map f := homOfLE (leOfHom f)

section Topology

variable {P : Y.obj.Opens → Prop}

variable (P) in
/-- The opens of `X` with property `P` form a basis of its topology. -/
@[expose] def IsOpenBasis : Prop :=
  ∀ (x : Y.obj) (W : Y.obj.Opens), x ∈ W → ∃ U : Y.obj.Opens, P U ∧ x ∈ U ∧ U ≤ W

/-- The Zariski topology on a basis of opens: a sieve on `U` is covering if its members cover `U`. -/
@[expose] def basisTopology (hP : IsOpenBasis Y P) : GrothendieckTopology (OpensWith Y P) where
  sieves U := {s | ∀ x ∈ U.1, ∃ (V : OpensWith Y P) (f : V ⟶ U), s f ∧ x ∈ V.1}
  top_mem' U x hx := ⟨U, 𝟙 U, trivial, hx⟩
  pullback_stable' U W s g hs x hx := by
    obtain ⟨V, f, hf, hxV⟩ := hs x (leOfHom g hx)
    obtain ⟨T, hT, hxT, hle⟩ := hP x (V.1 ⊓ W.1) ⟨hxV, hx⟩
    refine ⟨⟨T, hT⟩, homOfLE (fun _ hy => (hle hy).2), ?_, hxT⟩
    exact s.downward_closed hf (homOfLE (show (⟨T, hT⟩ : OpensWith Y P) ≤ V from fun _ hy => (hle hy).1))
  transitive' U s hs t ht x hx := by
    obtain ⟨V, f, hf, hxV⟩ := hs x hx
    obtain ⟨W, g, hg, hxW⟩ := ht hf x hxV
    exact ⟨W, g ≫ f, hg, hxW⟩

theorem mem_basisTopology (hP : IsOpenBasis Y P) (U : OpensWith Y P) (s : Sieve U) :
    s ∈ basisTopology Y hP U ↔ ∀ x ∈ U.1, ∃ (V : OpensWith Y P) (f : V ⟶ U), s f ∧ x ∈ V.1 :=
  Iff.rfl

end Topology

/-- The affine opens of a scheme form a basis. -/
theorem affine_isOpenBasis : IsOpenBasis Y (fun U => IsAffineOpen U) := by
  intro x W hx
  obtain ⟨U, hU, hxU, hle⟩ := Y.obj.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
  obtain ⟨V, hV, rfl⟩ := hU
  exact ⟨V, hV, hxU, hle⟩

section i23Swp_Connected

open TopologicalSpace Set in
private theorem i23Swp_isOpen_connectedComponent {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (x : X) : IsOpen (connectedComponent x) := by
  have hcl : IsClosed (⋃ Z ∈ {Z ∈ irreducibleComponents X | Disjoint Z (connectedComponent x)}, Z) :=
    Set.Finite.isClosed_biUnion
      (NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ => hZ.1)
      (fun Z hZ => isClosed_of_mem_irreducibleComponents _ hZ.1)
  rw [← isClosed_compl_iff]
  convert hcl using 1
  ext y
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · intro hy
    refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
      mem_irreducibleComponent⟩
    rw [Set.disjoint_left]
    intro z hz hzx
    apply hy
    have hpre : IsPreconnected (irreducibleComponent y) :=
      (isIrreducible_irreducibleComponent (x := y)).2.isPreconnected
    have hU : IsPreconnected (connectedComponent x ∪ irreducibleComponent y) :=
      isPreconnected_connectedComponent.union z hzx hz hpre
    have hz' : irreducibleComponent y ⊆ connectedComponent x := fun w hw =>
      hU.subset_connectedComponent (Or.inl mem_connectedComponent) (Or.inr hw)
    exact hz' mem_irreducibleComponent
  · rintro ⟨Z, ⟨-, hZ⟩, hyZ⟩ hy
    exact (Set.disjoint_left.mp hZ) hyZ hy

end i23Swp_Connected

/-- Paper: Complete Theorem I.2.3.2.1 (proof), p. 64. The nonempty connected affine opens of a smooth
scheme over `ℤ` form a basis: an affine open is Noetherian, so its connected components are open. -/
theorem connected_isOpenBasis :
    IsOpenBasis Y (fun U => IsAffineOpen U ∧ _root_.IsConnected (U : Set Y.obj)) := by
  intro x W hx
  obtain ⟨U₀, hU₀, hxU₀, hle⟩ := affine_isOpenBasis Y x W hx
  have hsm : Smooth (specZIsTerminal.from Y.obj) := Y.property
  have : IsLocallyNoetherian Y.obj :=
    LocallyOfFiniteType.isLocallyNoetherian (specZIsTerminal.from Y.obj)
  have : IsNoetherianRing Γ(Y.obj, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  obtain ⟨x', hx'⟩ : ∃ x' : PrimeSpectrum Γ(Y.obj, U₀), hU₀.fromSpec x' = x := by
    have h : x ∈ Set.range hU₀.fromSpec := by rw [hU₀.range_fromSpec]; exact hxU₀
    exact h
  obtain ⟨e, -, hbe⟩ := PrimeSpectrum.isClopen_iff.mp
    ⟨isClosed_connectedComponent, i23Swp_isOpen_connectedComponent x'⟩
  have himg : (Y.obj.basicOpen e : Set Y.obj) = hU₀.fromSpec '' (connectedComponent x') := by
    exact (congrArg (fun V : Y.obj.Opens => (V : Set Y.obj))
      (hU₀.fromSpec_image_basicOpen e)).symm.trans (congrArg (hU₀.fromSpec '' ·) hbe.symm)
  refine ⟨Y.obj.basicOpen e, ⟨hU₀.basicOpen e, ?_⟩, ?_, (Y.obj.basicOpen_le e).trans hle⟩
  · rw [himg]
    exact isConnected_connectedComponent.image _ hU₀.fromSpec.continuous.continuousOn
  · change x ∈ (Y.obj.basicOpen e : Set Y.obj)
    rw [himg, ← hx']
    exact ⟨x', mem_connectedComponent, rfl⟩


/-- The Zariski topology on the affine opens of `X`. -/
@[expose] def zariski : GrothendieckTopology (AffOpens Y) := basisTopology Y (affine_isOpenBasis Y)

/-- The Zariski topology on the basis `𝒰°`. -/
@[expose] def connZariski : GrothendieckTopology (ConnOpens Y) :=
  basisTopology Y (connected_isOpenBasis Y)

section OpenChart

variable {Y}

/-- The structure morphism `Spec Γ(X, U) → X` of an affine open, which is étale. -/
theorem etale_fromSpec (U : AffOpens Y) : Etale U.2.fromSpec := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  infer_instance

/-- An affine open of `X`, as an affine étale chart of `X`. -/
@[expose] def openChartObj (U : AffOpens Y) : Y.obj.AffineEtale :=
  haveI := etale_fromSpec U
  Scheme.AffineEtale.mk U.2.fromSpec

/-- The restriction of functions along an inclusion of affine opens. -/
@[expose] def openRes {U V : AffOpens Y} (f : U ⟶ V) : Γ(Y.obj, V.1) ⟶ Γ(Y.obj, U.1) :=
  Y.obj.presheaf.map (homOfLE (leOfHom f)).op

theorem openRes_fromSpec {U V : AffOpens Y} (f : U ⟶ V) :
    Spec.map (openRes f) ≫ V.2.fromSpec = U.2.fromSpec :=
  V.2.map_fromSpec U.2 (homOfLE (leOfHom f)).op

/-- An inclusion of affine opens of `X`, as a map of affine étale charts. -/
@[expose] def openChartMap {U V : AffOpens Y} (f : U ⟶ V) : openChartObj U ⟶ openChartObj V :=
  MorphismProperty.CostructuredArrow.homMk (openRes f).op trivial (openRes_fromSpec f)

end OpenChart

/-- The affine opens of `X` among the affine étale charts of `X`. -/
@[expose] def openChart : AffOpens Y ⥤ Y.obj.AffineEtale where
  obj := openChartObj
  map := openChartMap
  map_id _ := MorphismProperty.CostructuredArrow.Hom.ext (congrArg Quiver.Hom.op (Y.obj.presheaf.map_id _))
  map_comp _ _ := MorphismProperty.CostructuredArrow.Hom.ext
    (congrArg Quiver.Hom.op (Y.obj.presheaf.map_comp _ _))

end Masullo.Complete.Globalisation
