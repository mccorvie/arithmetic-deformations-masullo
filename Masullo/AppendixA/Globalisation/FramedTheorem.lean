module

public import Masullo.AppendixA.Globalisation.EtaleDescent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Masullo.AppendixA.Globalisation.FramedTheorem_Imports

/-! Complete, Appendix A.

ADI v1, Theorem 5.8.21 and §5.9, pp. 76–79 (TeX lines 5347–5546): globalization of the
`q`-de Rham complex with étale coordinates (`thm:framedqglobalisation`, TeX 5347–5459), and the
cohomology of a proper smooth scheme: Definition 5.9.1 (`def:i46-proper-cohomology`), Lemma 5.9.2
(`lem:i46-regular-base`), Proposition 5.9.3 (`prop:properqfinite`) and Proposition 5.9.4
(`prop:properproducts`).

Conventions are those of `Sec5t`. In addition:
* The object `𝒦_X` of Theorem 5.8.21 is recorded by a model `M : GlobalModel f` (Proposition 5.6.2):
  a K-injective complex of sheaves of `A`-modules on `(X₀)_ét` which is derived `h`-complete, has
  special fibre `Ω^•_{X₀/ℤ}` (`sheafFibre`), and chart identifications `RΓ(U₀, 𝒦_X) ≃ q-Ω^•_{R,g}`
  (`GlobalModel.chartIso`). "Determined by the affine complexes with their specified pullbacks" is
  the chart roof (`ChartRoof`, `Sec5t2`): a strict roof of `𝓑(X)^op`-diagrams between the sections
  of `𝒦_X` on the basis and the completed affine diagram whose components are `M.chartIso` followed
  by the specified limit components and changes of coordinates (it induces an identification in the
  localized category of `𝓑(X)^op`-diagrams, `BasisModel`).
* `𝒦_X|_{U₀} ≃ ℒ_g` is an equivalence of presheaves of derived sections on `(U₀)_ét` with the complex
  of an augmented chart (`LocalSheaf`), and `𝒦_X/h ≃ Ω^•_{X₀/ℤ}` is an equivalence of the whole
  special-fibre diagram (`SpecialDiagram`).
* The glued object `i_{X*}𝒦_X` on `X_ét` is recorded by a K-injective complex of sheaves on `X_ét`
  whose presheaf of sections is coherently identified with `W ↦ C_q(W) = RΓ(W₀, 𝒦_X)`; its
  boundedness below is a bounded-below representative. (Deviation: it is kept as a complex of
  sheaves of `A`-modules; forgetting the `A`-module structure is exact.)
* `(ℙ¹_S)^d` is the `d`-fold product over `Spec S` of `Proj S[x₀, x₁]` (standard grading).
* The pullback `a^* : C_q(Y) → C_q(X)` of Definition 5.9.1 is the map induced on global sections by
  the actual sheaf pullback: a bundled `Action` (the data and laws of `globalPullback`, `Sec5i`)
  whose maps reduce modulo `h` to the ordinary de Rham pullbacks on affines (`OrdinarySquares`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone diagramEquivalences)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Theorem 5.8.21: globalization of the `q`-de Rham complex with étale coordinates -/

section Globalisation

/-- Paper: Complete Theorem A.5.8.22, p. 557 (proof: "The basis of affines with étale coordinates detects
equivalences of sheaves"). A chain map of sheaf complexes on a small étale site induces a natural
map of the presheaves of sections. -/
theorem secMap_naturality {Z : Scheme.{0}} (A : Type*) [Ring A]
    {I I' : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat A)) ℤ} (φ : I ⟶ I')
    {W W' : Z.Etaleᵒᵖ} (u : W ⟶ W') :
    (secFunctor A I).map u ≫ (((sheafSections _ _).obj W').mapHomologicalComplex (.up ℤ)).map φ =
      (((sheafSections _ _).obj W).mapHomologicalComplex (.up ℤ)).map φ ≫
        (secFunctor A I').map u := by
  exact ((NatTrans.mapHomologicalComplex ((sheafSections _ _).map u) (.up ℤ)).naturality φ).symm

/-- Paper: Complete Theorem A.5.8.22, p. 557. The map of presheaves of sections `Γ(−, I) → Γ(−, I')` induced by
a chain map `I → I'` of sheaf complexes. -/
@[expose] def secMap {Z : Scheme.{0}} (A : Type*) [Ring A]
    {I I' : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat A)) ℤ} (φ : I ⟶ I') :
    secFunctor A I ⟶ secFunctor A I' where
  app W := (((sheafSections _ _).obj W).mapHomologicalComplex (.up ℤ)).map φ
  naturality _ _ u := secMap_naturality A φ u

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Theorem A.5.8.22, p. 557 ("The affine complexes in étale coordinates, together with their
specified pullbacks, determine ..."). A coherent identification of a model `M` of `𝒦_X` with the
affine complexes: an isomorphism, in the localization of `𝓑(X)^op`-diagrams at objectwise
quasi-isomorphisms, between the presheaf `U ↦ RΓ(U₀, 𝒦_X)` on the basis and the completed affine
diagram `U ↦ 𝒬(U)` of a Kan model. -/
@[expose] def BasisModel (M : GlobalModel f) {Ch : Choices} (K : KanModel Ch) :=
  (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj ((basisFibre f).op ⋙ secFunctor Sh M.I) ≅
    (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K)

section

open Stacks.EtaleCohomology

-- Close the affine basis under pullbacks and a terminal object. This keeps the
-- comma categories computing inverse image small enough for ModuleCat.{0}.
private theorem ft338_dense (X : Scheme.{0}) :
    ∃ P : ObjectProperty X.Etale, EssentiallySmall.{0} P.FullSubcategory ∧
      HasFiniteLimits P.FullSubcategory ∧ PreservesFiniteLimits P.ι ∧
      P.ι.IsCoverDense X.smallEtaleTopology := by
  let J : Bool → Cat.{0,0} := fun b ↦
    if b then Cat.of WalkingCospan else Cat.of (Discrete PEmpty.{1})
  let G := Scheme.AffineEtale.Spec X
  let P := G.essImage.limitsClosure (fun b ↦ (J b : Type))
  have : P.IsClosedUnderLimitsOfShape WalkingCospan :=
    G.essImage.instIsClosedUnderLimitsOfShapeLimitsClosure (fun b ↦ (J b : Type)) true
  have : P.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    G.essImage.instIsClosedUnderLimitsOfShapeLimitsClosure (fun b ↦ (J b : Type)) false
  refine ⟨P, inferInstance, hasFiniteLimits_of_hasTerminal_and_pullbacks,
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks P.ι, ⟨fun U ↦ ?_⟩⟩
  refine X.smallEtaleTopology.superset_covering ?_
    (G.is_cover_of_isCoverDense X.smallEtaleTopology U)
  rintro W a ⟨⟨V, b, c, h⟩⟩
  exact ⟨⟨⟨G.obj V, .of_mem _ (G.obj_mem_essImage V)⟩, b, c, h⟩⟩

private theorem ft338_lan {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [EssentiallySmall.{0} C] (G : C ⥤ D) [RepresentablyFlat G]
    [∀ Z, HasColimitsOfShape (CostructuredArrow G.op Z) (ModuleCat.{0} Sh)] :
    PreservesFiniteLimits (G.op.lan : (Cᵒᵖ ⥤ ModuleCat.{0} Sh) ⥤ _) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro Z
  let e := equivSmallModel.{0} (CostructuredArrow G.op Z)
  have : IsFiltered (CostructuredArrow G.op Z) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence G Z.unop)
  have := IsFiltered.of_equivalence e
  have : HasExactColimitsOfShape (CostructuredArrow G.op Z) (ModuleCat.{0} Sh) :=
    HasExactColimitsOfShape.of_domain_equivalence _ e.symm
  exact preservesLimitsOfShape_of_natIso
    (lanEvaluationIsoColimit (ModuleCat.{0} Sh) G.op Z).symm

-- Restriction to the dense subsite is fully faithful. Restrict the adjunction
-- there to obtain an exact left adjoint to direct image on the full site.
private theorem ft338_push {X Y : Scheme.{0}} (a : Y ⟶ X)
    (I : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) [I.IsKInjective] :
    ∃ H : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ,
      H.IsKInjective ∧ secFunctor Sh H = (smallEtaleBaseChange a).op ⋙ secFunctor Sh I := by
  obtain ⟨P, hsmall, hlim, hpres, hdense⟩ := ft338_dense X
  let A := ModuleCat.{0} Sh
  let J := P.ι.inducedTopology X.smallEtaleTopology
  let G := P.ι ⋙ smallEtaleBaseChange a
  have : G.IsContinuous J Y.smallEtaleTopology :=
    Functor.isContinuous_comp P.ι (smallEtaleBaseChange a) J X.smallEtaleTopology
      Y.smallEtaleTopology
  have : RepresentablyFlat G := flat_of_preservesFiniteLimits G
  have : HasSheafify J A := hasSheafifyEssentiallySmallSite.{0} J A
  have : ∀ Z, HasColimitsOfShape (CostructuredArrow G.op Z) A :=
    fun Z ↦ hasColimitsOfShape_of_equivalence (equivSmallModel.{0} _).symm
  have := ft338_lan G
  let L := G.sheafPullback A J Y.smallEtaleTopology
  let R := (smallEtaleBaseChange a).sheafPushforwardContinuous A
    X.smallEtaleTopology Y.smallEtaleTopology
  let E := P.ι.sheafPushforwardContinuous A J X.smallEtaleTopology
  have hE : PreservesFiniteLimits E := by
    have : PreservesFiniteLimits (E ⋙ sheafToPresheaf J A) :=
      preservesFiniteLimits_of_natIso
        (P.ι.sheafPushforwardContinuousCompSheafToPresheafIso A J X.smallEtaleTopology).symm
    exact preservesFiniteLimits_of_reflects_of_preserves E (sheafToPresheaf J A)
  have hL : PreservesFiniteLimits L :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits G A J Y.smallEtaleTopology
  let adj : E ⋙ L ⊣ R :=
    (G.sheafAdjunctionContinuous A J Y.smallEtaleTopology).restrictFullyFaithful
      (.ofFullyFaithful E) (.ofFullyFaithful (𝟭 _)) (Functor.rightUnitor _).symm
      ((Functor.leftUnitor _) ≪≫
        (P.ι.sheafPushforwardContinuousComp (smallEtaleBaseChange a) A J
          X.smallEtaleTopology Y.smallEtaleTopology).symm)
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  have : R.Additive := Functor.additive_of_preserves_binary_products _
  have : (E ⋙ L).Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨_, CochainComplex.isKInjective_mapHomologicalComplex_of_exact R (E ⋙ L) adj I, rfl⟩

private theorem ft338_sectionEpi {C : Type*} [Category* C] [Abelian C]
    (T : ShortComplex C) (F : C ⥤ ModuleCat.{0} Sh) [F.Additive] [PreservesFiniteLimits F]
    (h : (T.map F).Exact) : Epi (F.map (kernel.lift T.g T.f T.zero)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  have hx : F.map T.g (F.map (kernel.ι T.g) x) = 0 := by
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]
    rfl
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp h _ hx
  refine ⟨y, (ModuleCat.mono_iff_injective (F.map (kernel.ι T.g))).mp inferInstance ?_⟩
  rw [← ModuleCat.comp_apply, ← Functor.map_comp, kernel.lift_ι]
  exact hy

-- Negative-degree cycles lift to boundaries locally, since every étale
-- object has a cover by charts whose section complexes are connective.
private theorem ft338_bounded {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (M : GlobalModel f) (hcov : ∀ U : X.Etale, Nonempty (ResolutionCover (U.hom ≫ f)))
    (H : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (he : secFunctor Sh H = cqPresheaf f M) : H.IsGE 0 := by
  rw [CochainComplex.isGE_iff]
  intro n hn
  rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_epi_kernel_lift]
  suffices Sheaf.IsLocallySurjective
      (kernel.lift (H.sc n).g (H.sc n).f (H.sc n).zero) from inferInstance
  refine ⟨fun {U} y ↦ ?_⟩
  obtain ⟨F⟩ := hcov U
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  let c (i : F.κ) : EtaleChartOver f :=
    ⟨(F.chart i).R, (F.chart i).D.dimStar, (F.chart i).D.chart, (F.chart i).chart ≫ U.hom,
      MorphismProperty.comp_mem _ _ _ (F.chart i).etale U.prop,
      (Category.assoc _ _ _).trans (F.chart i).over⟩
  let V (i : F.κ) := @Scheme.Etale.mk _ _ (c i).map (c i).etale
  let a (i : F.κ) : V i ⟶ U := MorphismProperty.Over.homMk (F.chart i).chart rfl trivial
  have hcover : Sieve.ofArrows V a ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨i, z, hz⟩ := F.covers x
    exact Set.mem_iUnion.mpr ⟨i, z, hz⟩
  refine X.smallEtaleTopology.superset_covering ?_ hcover
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  have hge : ((secFunctor Sh H).obj (op (V i))).IsGE 0 := by
    rw [he, ← DerivedCategory.isGE_Q_obj_iff]
    let e : (c i).fibreObj ≅ (fibreEtale f).obj (V i) :=
      MorphismProperty.Over.isoMk (c i).isPullback_fibreTo.isoPullback
        (c i).isPullback_fibreTo.isoPullback_hom_snd
    let u := (secFunctor Sh M.I).mapIso e.op
    let v := DerivedCategory.Q.mapIso u ≪≫ M.chartIso (c i)
    have : (c i).toAffineChart.object.IsGE 0 := by
      let L := (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj
        (c i).toAffineChart.chart.complex
      exact (DerivedCategory.isGE_Q_obj_iff (L.extend ComplexShape.embeddingUpNat) 0).mpr
        inferInstance
    exact DerivedCategory.TStructure.t.isGE_of_iso v.symm 0
  let ev := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} Sh) ⋙
    (evaluation _ _).obj (op (V i))
  have hsec := ft338_sectionEpi (H.sc n) ev
    ((HomologicalComplex.exactAt_iff ((secFunctor Sh H).obj (op (V i))) n).mp
      ((CochainComplex.isGE_iff _ 0).mp hge n hn))
  exact (ModuleCat.epi_iff_surjective _).mp hsec ((kernel (H.sc n).g).obj.map (a i).op y)

end

/-- Paper: Complete Theorem A.5.8.22, p. 557, `thm:framedqglobalisation`, TeX 5347–5388, displays
(5.8.26)–(5.8.27). Let `X` be smooth over `S = ℤ[q]`, `A = ℤ[[q − 1]]`, and fix a coherent Kan model
of the affine diagram. There is a derived `h`-complete object `𝒦_X` of the derived category of
sheaves of `A`-modules on `(X₀)_ét` (a model `M`, which carries `RΓ(U₀, 𝒦_X) ≃ q-Ω^•_{R,g}` and
`𝒦_X/h ≃ Ω^•_{X₀/ℤ}`) such that
* it is determined by the affine complexes with their specified pullbacks: a chart roof
  (`ChartRoof`) whose components are the chart identifications `M.chartIso`, the specified limit
  components and the changes of coordinates;
* the whole special-fibre diagram is the de Rham complex (`SpecialDiagram`);
* `𝒦_X|_{U₀} ≃ ℒ_g` on every chart, as an equivalence of presheaves of derived sections on `(U₀)_ét`
  (`LocalSheaf`);
* the chart identifications are the compatible ones: restriction along the special fibre of every
  map of charts over `X` (in particular a change of étale coordinates, `φ = id`) is the affine
  pullback `AffineChart.map φ` of §3;
* on `X_ét` the glued object `i_{X*}𝒦_X` lies in `D⁺`: there is a K-injective complex `H` of
  sheaves on `X_ét`, quasi-isomorphic to a complex concentrated in degrees `≥ 0`, whose presheaf of
  sections is coherently identified with `W ↦ RΓ(W₀, 𝒦_X)` (its derived sections over `U` are the
  sections over `U₀`). -/
theorem framedqGlobalisation (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) :
    ∃ M : GlobalModel f,
      ChartRoof M K ∧ SpecialDiagram M ∧ (∀ c, LocalSheaf M c) ∧
      (∀ (c c' : EtaleChartOver f) (φ : c.R →ₐ[S] c'.R),
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = c'.map →
        ∀ u : c'.fibreObj ⟶ c.fibreObj, u.left = Spec.map (CommRingCat.ofHom (fibreHom φ)) →
          sectionsMap M.I u ≫ (M.chartIso c').hom =
            (M.chartIso c).hom ≫ AffineChart.map (X := c.toAffineChart) (Y := c'.toAffineChart) φ) ∧
      ∃ (H H' : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) (j : H' ⟶ H),
        H.IsKInjective ∧ H'.IsStrictlyGE 0 ∧ QuasiIso j ∧
          Nonempty ((diagramEquivalences (qis Sh) X.Etaleᵒᵖ).Q.obj (secFunctor Sh H) ≅
            (diagramEquivalences (qis Sh) X.Etaleᵒᵖ).Q.obj (cqPresheaf f M)) := by
  obtain ⟨M, hR, hS, hL, A, hA, _⟩ := exists_descent _hf K _H
  have : M.I.IsKInjective := M.global.1
  obtain ⟨H, hH, he⟩ := ft338_push (Y := EtaleSite.thickening f 0)
    (pullback.fst f (EtaleSite.base 0)) M.I
  have : H.IsGE 0 := ft338_bounded M (fun U ↦ ⟨(hA.2 U).1.some.F⟩) H he
  obtain ⟨H', hH', ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE (DerivedCategory.Q.obj H) 0
  obtain ⟨j, hj, _⟩ := CochainComplex.exists_quasiIso_of_isKInjective_of_iso H' H e.symm
  exact ⟨M, hR, hS, hL, M.chartIso_map, H, H', j, hH, hH', hj, ⟨eqToIso
    (congrArg (diagramEquivalences (qis Sh) X.Etaleᵒᵖ).Q.obj he)⟩⟩

/-- Paper: Complete Theorem A.5.8.22, p. 557, TeX 5385–5387 ("The object is unique up to the isomorphism
compatible with the specified descent data"). For two models `M, M'` of `𝒦_X` with coherent
identifications `e, e'` with the affine complexes, there is a unique morphism
`u : 𝒦_X → 𝒦'_X` in the derived category of sheaves which is represented by a quasi-isomorphism of
sheaf complexes `φ : M.I → M'.I` carrying `e` to `e'` on the basis (different chain representatives
`φ` of the same `u` allowed). -/
@[expose] def Uniqueness {Ch : Choices} (K : KanModel Ch) (M M' : GlobalModel f)
    (e : BasisModel f M K) (e' : BasisModel f M' K) : Prop :=
  ∃! u : DerivedCategory.Q.obj M.I ⟶ DerivedCategory.Q.obj M'.I,
    ∃ φ : M.I ⟶ M'.I, QuasiIso φ ∧ DerivedCategory.Q.map φ = u ∧
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.map
        (Functor.whiskerLeft (basisFibre f).op (secMap Sh φ)) ≫ e'.hom = e.hom

section FramedUniquenessProof

open Stacks.EtaleCohomology

section

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

-- Forget coordinates before using the affine étale comparison lemma.
private def forgetCoord : Basis f ⥤ X.AffineEtale where
  obj c := @Scheme.AffineEtale.mk _ _ c.map c.etale
  map u := MorphismProperty.CostructuredArrow.homMk
    (CommRingCat.ofHom u.1.toRingHom).op trivial u.2
  map_id _ := MorphismProperty.CostructuredArrow.Hom.ext rfl
  map_comp _ _ := MorphismProperty.CostructuredArrow.Hom.ext rfl

private def forgetCoord_fullFaithful : (forgetCoord f).FullyFaithful := by
  let F := forgetCoord f
  let : F.Faithful := ⟨fun {c d} {u v} huv ↦ by
    apply Subtype.ext
    exact AlgHom.ext fun x ↦ congrArg (fun g : F.obj c ⟶ F.obj d ↦ g.left.unop.hom x) huv⟩
  let : F.Full := ⟨fun {c d} u ↦ by
    let k : CommRingCat.of d.R ⟶ CommRingCat.of c.R := u.left.unop
    have hw : Spec.map k ≫ d.map = c.map :=
      MorphismProperty.Over.w ((Scheme.AffineEtale.Spec X).map u)
    have hb : CommRingCat.ofHom (algebraMap S d.R) ≫ k =
        CommRingCat.ofHom (algebraMap S c.R) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← d.over, ← c.over, ← Category.assoc, hw]
    let φ : d.R →ₐ[S] c.R :=
      { k.hom with
        commutes' := fun s ↦ congrArg (fun a : CommRingCat.of S ⟶ CommRingCat.of c.R ↦ a.hom s) hb }
    exact ⟨⟨φ, hw⟩, MorphismProperty.CostructuredArrow.Hom.ext rfl⟩⟩
  exact Functor.FullyFaithful.ofFullyFaithful F

private theorem forgetCoord_dense
    (hcov : ∀ U : X.Etale, Nonempty (ResolutionCover (U.hom ≫ f))) :
    (forgetCoord f ⋙ Scheme.AffineEtale.Spec X).IsCoverDense X.smallEtaleTopology := by
  refine ⟨fun U ↦ ?_⟩
  obtain ⟨F⟩ := hcov U
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  let c (i : F.κ) : Basis f :=
    ⟨(F.chart i).R, (F.chart i).D.dimStar, (F.chart i).D.chart, (F.chart i).chart ≫ U.hom,
      MorphismProperty.comp_mem _ _ _ (F.chart i).etale U.prop,
      (Category.assoc _ _ _).trans (F.chart i).over⟩
  let a (i : F.κ) : (forgetCoord f ⋙ Scheme.AffineEtale.Spec X).obj (c i) ⟶ U :=
    MorphismProperty.Over.homMk (F.chart i).chart rfl trivial
  have hcover : Sieve.ofArrows _ a ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨i, z, hz⟩ := F.covers x
    exact Set.mem_iUnion.mpr ⟨i, z, hz⟩
  refine X.smallEtaleTopology.superset_covering ?_ hcover
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro Y b ⟨i⟩
  exact Presieve.in_coverByImage _ (a i)

private def basisFibreIso :
    basisFibre f ≅ (forgetCoord f ⋙ Scheme.AffineEtale.Spec X) ⋙
      smallEtaleBaseChange (pullback.fst f (EtaleSite.base 0)) := by
  let i := pullback.fst f (EtaleSite.base 0)
  let p (c : Basis f) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal c.R)))
  let E (c : Basis f) : (basisFibre f).obj c ≅
      ((forgetCoord f ⋙ Scheme.AffineEtale.Spec X) ⋙ smallEtaleBaseChange i).obj c :=
    MorphismProperty.Over.isoMk c.isPullback_fibreTo.isoPullback
      c.isPullback_fibreTo.isoPullback_hom_snd
  refine NatIso.ofComponents E ?_
  intro c d u
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · have hquot : (fibreHom u.1).comp (Ideal.Quotient.mk (hIdeal d.R)) =
        (Ideal.Quotient.mk (hIdeal c.R)).comp u.1.toRingHom :=
      Ideal.quotientMap_comp_mk _
    have hq : Spec.map (CommRingCat.ofHom (fibreHom u.1)) ≫ p d =
        p c ≫ Spec.map (CommRingCat.ofHom u.1.toRingHom) := by
      dsimp only [p]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, hquot]
    have hd : (E d).hom.left ≫ pullback.fst d.map i = p d :=
      d.isPullback_fibreTo.isoPullback_hom_fst
    have hc : (E c).hom.left ≫ pullback.fst c.map i = p c :=
      c.isPullback_fibreTo.isoPullback_hom_fst
    have hu : ((smallEtaleBaseChange i).map
        ((forgetCoord f ⋙ Scheme.AffineEtale.Spec X).map u)).left ≫ pullback.fst d.map i =
          pullback.fst c.map i ≫ Spec.map (CommRingCat.ofHom u.1.toRingHom) :=
      pullback.lift_fst _ _ _
    change ((basisFibreMap u).left ≫ (E d).hom.left) ≫ pullback.fst d.map i =
      ((E c).hom.left ≫ ((smallEtaleBaseChange i).map
        ((forgetCoord f ⋙ Scheme.AffineEtale.Spec X).map u)).left) ≫ pullback.fst d.map i
    exact ((Category.assoc _ _ _).trans
      ((congrArg ((E c).hom.left ≫ ·) hu).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Spec.map (CommRingCat.ofHom u.1.toRingHom)) hc).trans
            (hq.symm.trans ((congrArg ((basisFibreMap u).left ≫ ·) hd.symm).trans
              (Category.assoc _ _ _).symm)))))).symm
  · let l : (basisFibre f).obj c ⟶
          ((forgetCoord f ⋙ Scheme.AffineEtale.Spec X) ⋙ smallEtaleBaseChange i).obj d :=
        (basisFibre f).map u ≫ (E d).hom
    let r : (basisFibre f).obj c ⟶
          ((forgetCoord f ⋙ Scheme.AffineEtale.Spec X) ⋙ smallEtaleBaseChange i).obj d :=
        (E c).hom ≫ ((forgetCoord f ⋙ Scheme.AffineEtale.Spec X) ⋙ smallEtaleBaseChange i).map u
    exact (MorphismProperty.Over.w l).trans (MorphismProperty.Over.w r).symm

end

-- The following two claims are adapted from StacksFrontier
-- AlgebraicGeometry/EtaleCohomology/ClosedImmersionsPushforward/SetSheafEssentialImage.lean
-- using the covering and morphism-lifting lemmas (Stacks Tags 04FW and 04FV).
private theorem closedCoverDense {Z X : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    (smallEtaleBaseChange i).IsCoverDense (Scheme.smallEtaleTopology Z) := by
  refine ⟨fun V ↦ ?_⟩
  have hV : Etale (V.hom : V.left ⟶ Z) := V.prop
  obtain ⟨I, W, q, g, hq, hg, hcov⟩ :=
    exists_etale_zariskiCover_baseChange_of_isClosedImmersion i (V.hom : V.left ⟶ Z)
  let A : I → X.Etale := fun j ↦ MorphismProperty.Over.mk ⊤ (q j) (hq j)
  let G : ∀ j, (smallEtaleBaseChange i).obj (A j) ⟶ V := fun j ↦
    MorphismProperty.Over.homMk (g j) (hg j) trivial
  have hmem : Sieve.ofArrows _ G ∈ Scheme.smallEtaleTopology Z V := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    rw [Scheme.ofArrows_mem_precoverage_iff] at hcov
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact hcov.1 y
  refine Scheme.smallEtaleTopology Z |>.superset_covering ?_ hmem
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro Y f ⟨j⟩
  exact Presieve.in_coverByImage _ (G j)

/-- Base change along a closed immersion is a locally full functor of small étale sites. -/
private theorem closedLocallyFull {Z X : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    (smallEtaleBaseChange i).IsLocallyFull (Scheme.smallEtaleTopology Z) := by
  refine ⟨fun {U V} h ↦ ?_⟩
  have hU : Etale (U.hom : U.left ⟶ X) := U.prop
  have hV : Etale (V.hom : V.left ⟶ X) := V.prop
  obtain ⟨W, a, b, hab, hW, e, hehom, hh⟩ :=
    exists_span_baseChange_iso i (U.hom : U.left ⟶ X) (V.hom : V.left ⟶ X) h.left
      (MorphismProperty.Over.w h)
  let A : X.Etale := MorphismProperty.Over.mk ⊤ (a ≫ (U.hom : U.left ⟶ X)) hW
  let iA : A ⟶ U := MorphismProperty.Over.homMk a rfl trivial
  let lA : A ⟶ V := MorphismProperty.Over.homMk b hab.symm trivial
  have hiAleft : ((smallEtaleBaseChange i).map iA).left = e.hom := by
    rw [hehom]
    rfl
  have hsnd : e.inv ≫ pullback.snd (A.hom : A.left ⟶ X) i =
      pullback.snd (U.hom : U.left ⟶ X) i := by
    have h1 : e.hom ≫ pullback.snd (U.hom : U.left ⟶ X) i =
        pullback.snd (A.hom : A.left ⟶ X) i := by
      rw [hehom]
      exact pullback.lift_snd _ _ _
    exact e.inv_comp_eq.mpr h1.symm
  have hh' : h.left = e.inv ≫ ((smallEtaleBaseChange i).map lA).left := hh
  have hkey : (smallEtaleBaseChange i).map lA = (smallEtaleBaseChange i).map iA ≫ h :=
    MorphismProperty.Over.Hom.ext <|
      (((congrArg (· ≫ h.left) hiAleft).trans (congrArg (e.hom ≫ ·) hh')).trans
        (e.hom_inv_id_assoc _)).symm
  have htop : ((smallEtaleBaseChange i).imageSieve h).functorPushforward
      (smallEtaleBaseChange i) = ⊤ := by
    rw [← Sieve.id_mem_iff_eq_top]
    exact ⟨A, iA, MorphismProperty.Over.homMk e.inv hsnd trivial, ⟨lA, hkey⟩,
      MorphismProperty.Over.Hom.ext ((congrArg (e.inv ≫ ·) hiAleft).trans e.inv_hom_id).symm⟩
  rw [htop]
  exact (Scheme.smallEtaleTopology Z).top_mem _


-- The exact left adjoint constructed on the finite-limit dense subsite in ft338_push.
private theorem pushAdj {X Y : Scheme.{0}} (a : Y ⟶ X) :
    ∃ L : Sheaf X.smallEtaleTopology (ModuleCat.{0} Sh) ⥤
        Sheaf Y.smallEtaleTopology (ModuleCat.{0} Sh),
      Nonempty (L ⊣ (smallEtaleBaseChange a).sheafPushforwardContinuous (ModuleCat.{0} Sh)
          X.smallEtaleTopology Y.smallEtaleTopology) ∧ PreservesFiniteLimits L := by
  obtain ⟨P, hsmall, hlim, hpres, hdense⟩ := ft338_dense X
  let A := ModuleCat.{0} Sh
  let J := P.ι.inducedTopology X.smallEtaleTopology
  let G := P.ι ⋙ smallEtaleBaseChange a
  have : G.IsContinuous J Y.smallEtaleTopology :=
    Functor.isContinuous_comp P.ι (smallEtaleBaseChange a) J X.smallEtaleTopology
      Y.smallEtaleTopology
  have : RepresentablyFlat G := flat_of_preservesFiniteLimits G
  have : HasSheafify J A := hasSheafifyEssentiallySmallSite.{0} J A
  have : ∀ Z, HasColimitsOfShape (CostructuredArrow G.op Z) A :=
    fun Z ↦ hasColimitsOfShape_of_equivalence (equivSmallModel.{0} _).symm
  have := ft338_lan G
  let L := G.sheafPullback A J Y.smallEtaleTopology
  let R := (smallEtaleBaseChange a).sheafPushforwardContinuous A
    X.smallEtaleTopology Y.smallEtaleTopology
  let E := P.ι.sheafPushforwardContinuous A J X.smallEtaleTopology
  have hE : PreservesFiniteLimits E := by
    have : PreservesFiniteLimits (E ⋙ sheafToPresheaf J A) :=
      preservesFiniteLimits_of_natIso
        (P.ι.sheafPushforwardContinuousCompSheafToPresheafIso A J X.smallEtaleTopology).symm
    exact preservesFiniteLimits_of_reflects_of_preserves E (sheafToPresheaf J A)
  have hL : PreservesFiniteLimits L :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits G A J Y.smallEtaleTopology
  let adj : E ⋙ L ⊣ R :=
    (G.sheafAdjunctionContinuous A J Y.smallEtaleTopology).restrictFullyFaithful
      (.ofFullyFaithful E) (.ofFullyFaithful (𝟭 _)) (Functor.rightUnitor _).symm
      ((Functor.leftUnitor _) ≪≫
        (P.ι.sheafPushforwardContinuousComp (smallEtaleBaseChange a) A J
          X.smallEtaleTopology Y.smallEtaleTopology).symm)
  exact ⟨E ⋙ L, ⟨adj⟩, inferInstance⟩

section

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
local notation "Z" => EtaleSite.thickening f 0
local notation "A" => (ModuleCat Sh : Type 1)

private def basisRes : Sheaf (Z).smallEtaleTopology A ⥤ (Basis f)ᵒᵖ ⥤ A :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ A).obj (basisFibre f).op

-- Factor restriction through the closed immersion, the chart subsite equivalence,
-- and the inclusion of sheaves into presheaves. Their composite left adjoint is exact.
private theorem basisRes_adj
    (hcov : ∀ U : X.Etale, Nonempty (ResolutionCover (U.hom ≫ f))) :
    ∃ L : ((Basis f)ᵒᵖ ⥤ A) ⥤ Sheaf (Z).smallEtaleTopology A,
      Nonempty (L ⊣ basisRes f) ∧ PreservesFiniteLimits L ∧ (basisRes f).Full ∧ (basisRes f).Faithful := by
  let i : Z ⟶ X := pullback.fst f (EtaleSite.base 0)
  have : IsClosedImmersion (EtaleSite.base 0) := by
    rw [EtaleSite.base]
    exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S) _
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst f (EtaleSite.base 0)))
  have := closedCoverDense i
  have := closedLocallyFull i
  let B := smallEtaleBaseChange i
  let R₀ := B.sheafPushforwardContinuous A X.smallEtaleTopology (Z).smallEtaleTopology
  have hR₀ : R₀.Full := inferInstance
  have hR₀' : R₀.Faithful := inferInstance
  obtain ⟨L₀, ⟨adj₀⟩, hL₀⟩ := pushAdj i
  let G := forgetCoord f ⋙ Scheme.AffineEtale.Spec X
  have hF := forgetCoord_fullFaithful f
  have := hF.full
  have := hF.faithful
  have : G.Full := inferInstance
  have : G.Faithful := inferInstance
  have : EssentiallySmall.{0} (Basis f) := essentiallySmall_of_fully_faithful (forgetCoord f)
  have : G.IsCoverDense X.smallEtaleTopology := forgetCoord_dense f hcov
  let J := G.inducedTopology X.smallEtaleTopology
  have : HasSheafify J A := hasSheafifyEssentiallySmallSite.{0} J A
  have : ∀ W, HasLimitsOfShape (StructuredArrow W G.op) A :=
    fun W ↦ hasLimitsOfShape_of_equivalence (equivSmallModel.{0} _).symm
  let e := G.sheafInducedTopologyEquivOfIsCoverDense X.smallEtaleTopology A
  let R₁ := G.sheafPushforwardContinuous A J X.smallEtaleTopology
  let L₁ := e.functor
  have adj₁ : L₁ ⊣ R₁ := e.toAdjunction
  have : R₁.Full := inferInstanceAs e.inverse.Full
  have : R₁.Faithful := inferInstanceAs e.inverse.Faithful
  let R₂ := sheafToPresheaf J A
  let L₂ := presheafToSheaf J A
  let adj₂ := sheafificationAdjunction J A
  let L := (L₂ ⋙ L₁) ⋙ L₀
  let R := R₀ ⋙ R₁ ⋙ R₂
  have hR : R.Full := inferInstance
  have hR' : R.Faithful := inferInstance
  let eR : R ≅ basisRes f := NatIso.ofComponents
    (fun F ↦ Functor.isoWhiskerRight (NatIso.op (basisFibreIso f)) F.obj) (by
      intro F F' u
      apply NatTrans.ext
      funext c
      exact (u.hom.naturality ((basisFibreIso f).hom.app c.unop).op).symm)
  have adj : L ⊣ basisRes f :=
    Adjunction.ofNatIsoRight (adj₂.comp adj₁ |>.comp adj₀) eR
  have hFF := (Functor.FullyFaithful.ofFullyFaithful R).ofIso eR
  exact ⟨L, ⟨adj⟩, inferInstance, hFF.full, hFF.faithful⟩
end

section

variable {B : Type*} [Category* B]
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "Cx" => CochainComplex Mod ℤ
local notation "Cd" => CochainComplex (B ⥤ Mod) ℤ
local notation "Dg" => B ⥤ Cx
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

-- Exchange complexes of diagrams with diagrams of complexes before localization.
private def complexOfDiagrams : Dg ⥤ Cd where
  obj K :=
    { X := fun n ↦ K ⋙ HomologicalComplex.eval _ _ n
      d := fun n m ↦ { app := fun c ↦ (K.obj c).d n m
                       naturality := fun _ _ g ↦ (K.map g).comm n m }
      shape := fun n m h ↦ NatTrans.ext (funext fun c ↦ (K.obj c).shape n m h)
      d_comp_d' := fun i j k _ _ ↦ NatTrans.ext (funext fun c ↦ (K.obj c).d_comp_d i j k) }
  map g :=
    { f := fun n ↦ Functor.whiskerRight g (HomologicalComplex.eval _ _ n)
      comm' := fun i j _ ↦ NatTrans.ext (funext fun c ↦ (g.app c).comm i j) }
  map_id _ := by ext n c; rfl
  map_comp _ _ := by ext n c; rfl

private def diagramsEquiv : Dg ≌ Cd where
  functor := complexOfDiagrams
  inverse := asD
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private theorem diagramsLoc : (complexOfDiagrams (B := B) ⋙ DerivedCategory.Q).IsLocalization
    (diagramEquivalences (qis Sh) B) := by
  let e := diagramsEquiv (B := B)
  let W := diagramEquivalences (qis Sh) B
  let W' := HomologicalComplex.quasiIso (B ⥤ Mod) (.up ℤ)
  have hW : W' ≤ W.isoClosure.inverseImage e.inverse := by
    intro K L g hg
    exact W.le_isoClosure _ ((HomologicalComplex.quasiIso_iff_evaluation _).mp hg)
  have h' : W.IsInvertedBy (e.functor ⋙ DerivedCategory.Q) := by
    intro K L g hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((HomologicalComplex.quasiIso_iff_evaluation _).mpr hg)
  exact Functor.IsLocalization.of_equivalence_source DerivedCategory.Q W'
    (e.functor ⋙ DerivedCategory.Q) W e.symm hW h'
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _)

end

section

variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
variable (R : V ⥤ W) (L : W ⥤ V) [R.Full] [R.Faithful] [R.Additive] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable (adj : L ⊣ R)
local notation "Rc" => (Functor.mapHomologicalComplex R (ComplexShape.up ℤ))
local notation "Lc" => (Functor.mapHomologicalComplex L (ComplexShape.up ℤ))

include adj in
private theorem reflect_map_quasiIso {I J : CochainComplex V ℤ} (g : I ⟶ J)
    (hg : QuasiIso ((Rc).map g)) : QuasiIso g := by
  let a := Adjunction.mapHomologicalComplexAdjunction adj (.up ℤ)
  have : IsIso a.counit := inferInstance
  have : QuasiIso ((Lc).map ((Rc).map g)) := inferInstance
  have he := a.counit.naturality g
  rw [Functor.comp_map] at he
  have hq : QuasiIso ((Lc).map ((Rc).map g) ≫ a.counit.app J) := inferInstance
  rw [he] at hq
  exact (quasiIso_iff_comp_left (a.counit.app I) g).mp hq

include adj in
private theorem reflect_derived_eq {I J : CochainComplex V ℤ} (g k : I ⟶ J)
    (hg : DerivedCategory.Q.map ((Rc).map g) = DerivedCategory.Q.map ((Rc).map k)) :
    DerivedCategory.Q.map g = DerivedCategory.Q.map k := by
  let a := Adjunction.mapHomologicalComplexAdjunction adj (.up ℤ)
  have : IsIso a.counit := inferInstance
  have hn (u : I ⟶ J) := congrArg DerivedCategory.Q.map (a.counit.naturality u)
  have hL (u : I ⟶ J) := (L.mapDerivedCategoryFactors.hom.naturality ((Rc).map u))
  have h_eq : DerivedCategory.Q.map ((Lc).map ((Rc).map g)) =
      DerivedCategory.Q.map ((Lc).map ((Rc).map k)) := by
    apply (cancel_epi (L.mapDerivedCategoryFactors.hom.app ((Rc).obj I))).mp
    exact (hL g).symm.trans ((congrArg
      (fun z ↦ L.mapDerivedCategory.map z ≫ L.mapDerivedCategoryFactors.hom.app ((Rc).obj J)) hg).trans
        (hL k))
  apply (cancel_epi (DerivedCategory.Q.map (a.counit.app I))).mp
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at hn
  exact (hn g).symm.trans ((congrArg (· ≫ DerivedCategory.Q.map (a.counit.app J)) h_eq).trans (hn k))
end

-- Exactness of the left adjoint makes the restricted K-injective model K-injective
-- as a complex of presheaves. Lift the prescribed derived isomorphism, then
-- recover its unique derived class with the counit of the adjunction.
private theorem unique_from_basis {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    (hcov : ∀ U : X.Etale, Nonempty (ResolutionCover (U.hom ≫ f)))
    {Ch : Choices} (K : KanModel Ch)
    (M M' : GlobalModel f) (e : BasisModel f M K) (e' : BasisModel f M' K) :
    Uniqueness f K M M' e e' := by
  obtain ⟨L, ⟨adj⟩, hL, hR, hR'⟩ := basisRes_adj f hcov
  let R := basisRes f
  have : R.Full := hR
  have : R.Faithful := hR'
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  have : R.Additive := Functor.additive_of_preserves_binary_products _
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  let Rc := R.mapHomologicalComplex (.up ℤ)
  have : M'.I.IsKInjective := M'.global.1
  have : CochainComplex.IsKInjective (Rc.obj M'.I) :=
    CochainComplex.isKInjective_mapHomologicalComplex_of_exact R L adj M'.I
  let W := diagramEquivalences (qis Sh) (Basis f)ᵒᵖ
  let U := complexOfDiagrams (B := (Basis f)ᵒᵖ)
  have : (U ⋙ DerivedCategory.Q).IsLocalization W := diagramsLoc
  let E := Localization.equivalenceFromModel (U ⋙ DerivedCategory.Q) W
  let fac := Localization.qCompEquivalenceFromModelFunctorIso (U ⋙ DerivedCategory.Q) W
  let D := (basisFibre f).op ⋙ secFunctor Sh M.I
  let D' := (basisFibre f).op ⋙ secFunctor Sh M'.I
  let c : E.functor.obj (W.Q.obj D) ≅ DerivedCategory.Q.obj (Rc.obj M.I) := fac.app D
  let c' : E.functor.obj (W.Q.obj D') ≅ DerivedCategory.Q.obj (Rc.obj M'.I) := fac.app D'
  let E₀ : W.Q.obj D ≅ W.Q.obj (basisDiagram f K) := e
  let E₁ : W.Q.obj D' ≅ W.Q.obj (basisDiagram f K) := e'
  let v : W.Q.obj D ≅ W.Q.obj D' := E₀ ≪≫ E₁.symm
  let v' := c.symm ≪≫ E.functor.mapIso v ≪≫ c'
  obtain ⟨g, hg, hq⟩ := CochainComplex.exists_quasiIso_of_isKInjective_of_iso _ _ v'
  obtain ⟨φ, hφ⟩ := Rc.map_surjective g
  have hφq : QuasiIso φ := reflect_map_quasiIso R L adj φ (hφ.symm ▸ hg)
  have read (ψ : M.I ⟶ M'.I) :
      E.functor.map (W.Q.map (Functor.whiskerLeft (basisFibre f).op (secMap Sh ψ))) ≫ c'.hom =
        c.hom ≫ DerivedCategory.Q.map (Rc.map ψ) :=
    fac.hom.naturality (Functor.whiskerLeft (basisFibre f).op (secMap Sh ψ))
  have hmap : W.Q.map (Functor.whiskerLeft (basisFibre f).op (secMap Sh φ)) = v.hom := by
    apply E.functor.map_injective
    apply (cancel_mono c'.hom).mp
    rw [read, hφ, hq]
    simp only [v', Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Functor.mapIso_hom]
  have hv : v.hom ≫ E₁.hom = E₀.hom :=
    (Category.assoc _ _ _).trans
      ((congrArg (E₀.hom ≫ ·) E₁.inv_hom_id).trans (Category.comp_id _))
  refine ⟨DerivedCategory.Q.map φ, ⟨φ, hφq, rfl, ?_⟩, ?_⟩
  · exact (congrArg (· ≫ E₁.hom) hmap).trans hv
  · rintro u ⟨ψ, _, rfl, hψ⟩
    have hmap' : W.Q.map (Functor.whiskerLeft (basisFibre f).op (secMap Sh ψ)) = v.hom := by
      have hψ' : W.Q.map (Functor.whiskerLeft (basisFibre f).op (secMap Sh ψ)) ≫ E₁.hom = E₀.hom := hψ
      exact (cancel_mono E₁.hom).mp (hψ'.trans hv.symm)
    apply reflect_derived_eq R L adj
    apply (cancel_epi c.hom).mp
    rw [← read, ← read, hmap, hmap']
end FramedUniquenessProof

/-- Paper: Complete Theorem A.5.8.22, p. 557, TeX 5385–5387 ("The object is unique up to the isomorphism
compatible with the specified descent data"). For `X` smooth over `S`, two models of `𝒦_X` with
coherent identifications `e, e'` with the affine complexes are related by a unique derived morphism
compatible with them (`Uniqueness`). -/
theorem framedq_unique (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K)
    (M M' : GlobalModel f) (e : BasisModel f M K) (e' : BasisModel f M' K) :
    Uniqueness f K M M' e e' := by
  obtain ⟨_, _, _, _, _, hA, _⟩ := exists_descent _hf K _H
  exact unique_from_basis f (fun U ↦ ⟨(hA.2 U).1.some.F⟩) K M M' e e'

section

private theorem sec5u_chartFibreIso (c : EtaleChartOver f) :
    Nonempty (c.fibreObj ≅ (fibreEtale f).obj (@Scheme.Etale.mk _ _ c.map c.etale)) := by
  refine ⟨MorphismProperty.Over.isoMk c.isPullback_fibreTo.isoPullback ?_⟩
  exact c.isPullback_fibreTo.isoPullback_hom_snd

end

/-- Paper: Complete Theorem A.5.8.22, p. 557, display (ADI 5.8.27), TeX 5368–5381. Let `X` be smooth over `S`, `M`
a model of `𝒦_X` with a chart roof (`ChartRoof`, so the factor identifications below are the
chart identifications `M.chartIso`), and `A` the transported augmented diagram (`IsTransported`,
`A(U) ≃ A_q(U)` for every choice of resolutions). Let `U_• → X` be an étale hypercover whose `n`-th
term is a disjoint union of affines `Spec R_{nλ}` with étale coordinates `g_{nλ}` (charts `c n λ`
with a coproduct decomposition `i n`). Then
`RΓ(X₀, 𝒦_X) ≃ A_q(X) ≃ Tot_{[n] ∈ Δ} (∏_λ q-Ω^•_{R_{nλ}, g_{nλ}})`: the augmentation of `A` along
the hypercover is a homotopy limit cone, each `A_q(U_n) → ∏_λ A_q(U_{nλ})` is a homotopy product,
and each factor `RΓ(U_{nλ} ×_X X₀, 𝒦_X)` is identified with `RΓ(U_{nλ,0}, 𝒦_X)` by an isomorphism
`U_{nλ,0} ≅ U_{nλ} ×_X X₀` of étale `X₀`-schemes, and then with `q-Ω^•_{R_{nλ}, g_{nλ}}` by
`M.chartIso` (the same comparison as in the chart roof). The formula holds for every such hypercover
and all choices of coordinates. -/
theorem framedq_tot (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (M : GlobalModel f)
    (_hR : ChartRoof M K) (A : X.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ)
    (_hA : IsTransported M A) (D : SimplexCategoryᵒᵖ ⥤ X.Etale)
    (a : (Functor.const SimplexCategory).obj (op (topEtale X)) ⟶ D.rightOp) (_hD : localFill D)
    (ι : SimplexCategory → Type) (c : ∀ n, ι n → EtaleChartOver f)
    (i : ∀ n l, @Scheme.Etale.mk _ _ (c n l).map (c n l).etale ⟶ D.obj (op n))
    (_hi : ∀ n, Nonempty (IsColimit (Cofan.mk _ (i n)))) :
    let W := HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)
    IsHomotopyLimitCone W ((Functor.constComp _ _ A).inv ≫ Functor.whiskerRight a A) ∧
      (∀ n, IsHomotopyLimitCone W
        (Discrete.natTrans (fun l ↦ A.map (i n l.as).op) :
          (Functor.const (Discrete (ι n))).obj (A.obj (op (D.obj (op n)))) ⟶
            Discrete.functor
              (fun l ↦ A.obj (op (@Scheme.Etale.mk _ _ (c n l).map (c n l).etale))))) ∧
      ∀ n l, ∃ u : (c n l).fibreObj ⟶
          (fibreEtale f).obj (@Scheme.Etale.mk _ _ (c n l).map (c n l).etale), IsIso u := by
  obtain ⟨hHyper, hProd⟩ := etaleDescent _hf M A _hA
  refine ⟨hHyper D a _hD, ?_, ?_⟩
  · intro n
    exact hProd (D.obj (op n)) (ι n) _ (i n) (_hi n).some
  · intro n l
    obtain ⟨e⟩ := sec5u_chartFibreIso f (c n l)
    exact ⟨e.hom, inferInstance⟩

section

private theorem sec5u_injectiveResolution {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] (L : CochainComplex C ℤ) [L.IsStrictlyGE 0] :
    ∃ (I : CochainComplex C ℤ) (r : L ⟶ I), QuasiIso r ∧ I.IsKInjective := by
  let K : CochainComplex.Plus C := ⟨L, 0, inferInstance⟩
  obtain ⟨J, _, r, hr⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  exact ⟨_, r.hom, hr, inferInstanceAs
    (CochainComplex.IsKInjective (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj J.obj))⟩

private theorem sec5u_liftReflectsZero {X : Scheme.{0}}
    (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (W : X.Etaleᵒᵖ)
    (hz : IsZero (DerivedCategory.Q.obj ((secFunctor ShU ((hatCx _).obj I)).obj W))) :
    IsZero (DerivedCategory.Q.obj ((secFunctor Sh I).obj W)) := by
  let L := (secFunctor Sh I).obj W
  let F := ModuleCat.uliftFunctor.{1, 0} Sh ⋙
    ModuleCat.restrictScalars (show ShU →+* Sh from (ULift.ringEquiv (R := Sh)).toRingHom)
  have : F.PreservesHomology := inferInstanceAs ((_ ⋙ _).PreservesHomology)
  have : F.ReflectsIsomorphisms := inferInstanceAs ((_ ⋙ _).ReflectsIsomorphisms)
  have hz' : IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L)) := hz
  let z : L ⟶ L := 0
  have hLift : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map z) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hz'.isIso hz' _)
  have hZ : QuasiIso z := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology z F).mp hLift
  have : IsIso (DerivedCategory.Q.map z) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ z).mpr hZ
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← IsIso.hom_inv_id (DerivedCategory.Q.map z)]
  simp only [z, Functor.map_zero, zero_comp]

end

/-- Paper: Complete Theorem A.5.8.22 and §A.5.8, p. 557 (joint non-vacuity). For the affine line
`X = Spec S[x]` (smooth over `S`) there are a coherent Kan model, a model `M` of `𝒦_X` with a chart
roof and a coherent identification with the affine complexes, selected charts with resolution data,
the structure module (killed at finite precision) with a K-injective resolution, ordinary forms on
`X₀` with a K-injective resolution, a chart `c` mapping isomorphically to `X` which is the only
summand of the constant hypercover (its coproduct decomposition), and both `A_q(X)` and `C_q(X)`
are nonzero. -/
theorem framedq_joint :
    let R := MvPolynomial (Fin 1) S
    let X := Spec (CommRingCat.of R)
    let f := Spec.map (CommRingCat.ofHom (algebraMap S R))
    let D := (Functor.const SimplexCategoryᵒᵖ).obj (topEtale X)
    ∃ (_hf : Smooth f) (Ch : Choices) (K : KanModel Ch) (_H : Coherent K)
      (M : GlobalModel f) (F : ResolutionCover f) (d : ResolutionData F M)
      (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
      (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
      (r : (HomologicalComplex.single _ (.up ℤ) 0).obj O ⟶ I)
      (c : EtaleChartOver f) (i : ∀ _ : Unit, @Scheme.Etale.mk _ _ c.map c.etale ⟶ topEtale X)
      (a : (Functor.const SimplexCategory).obj (op (topEtale X)) ⟶ D.rightOp)
      (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
      (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
        (ModuleCat.{0} Sh)) ℤ)
      (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J),
      ChartRoof M K ∧ Nonempty (BasisModel f M K) ∧ IsPrecisionStructure d O ∧
      PrecisionBound F O ∧ QuasiIso r ∧ I.IsKInjective ∧ QuasiIso ι ∧ J.IsKInjective ∧
      localFill D ∧ IsIso c.map ∧ Nonempty (IsColimit (Cofan.mk _ i)) ∧
      ¬ IsZero (DerivedCategory.Q.obj (Aq F I)) ∧ ¬ IsZero (DerivedCategory.Q.obj (Cq M)) := by
  dsimp only
  obtain ⟨M, Ch, K, hK, _, _, hf, _, hRoof, hCover, hCq⟩ := globalComplexes_joint
  obtain ⟨_, F, _, _, _, _, _⟩ := resolution_joint
  obtain ⟨d⟩ := exists_resolutionData hf F M
  obtain ⟨O, hO⟩ := exists_precisionStructure hf F M d
  obtain ⟨I, r, hr, hI⟩ := sec5u_injectiveResolution ((HomologicalComplex.single _ (.up ℤ) 0).obj O)
  obtain ⟨Ω, _, _, _⟩ := M.fibre
  obtain ⟨J, ι, hι, hJ⟩ := sec5u_injectiveResolution (Ω.complex.extend ComplexShape.embeddingUpNat)
  let c : EtaleChartOver _ :=
    ⟨CommAlgCat.of S (MvPolynomial (Fin 1) S), 1, Graph.identityChart 1,
      𝟙 _, inferInstance, Category.id_comp _⟩
  let i : ∀ _ : Unit, @Scheme.Etale.mk _ _ c.map c.etale ⟶ topEtale _ := fun _ ↦ 𝟙 _
  let T := topEtale (Spec (CommRingCat.of (MvPolynomial (Fin 1) S)))
  let a : (Functor.const SimplexCategory).obj (op T) ⟶
      ((Functor.const SimplexCategoryᵒᵖ).obj T).rightOp := 𝟙 _
  refine ⟨hf, Ch, K, hK, M, F, d, O, I, r, c, i, a, Ω, J, ι, hRoof, ?_, hO,
    precisionBound_of_structure hf d O hO, hr, hI, hι, hJ, hCover, ?_, ?_, ?_, hCq⟩
  · obtain ⟨_, _, l, r, hRoof⟩ := hRoof
    let f := Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin 1) S)))
    let B := diagramEquivalences (qis Sh) (Basis f)ᵒᵖ
    let e₁ := Localization.isoOfHom B.Q B l (fun W ↦ (hRoof.2 W.unop).1)
    let e₂ := Localization.isoOfHom B.Q B r (fun W ↦ (hRoof.2 W.unop).2.1)
    exact ⟨e₁.symm ≪≫ e₂⟩
  · exact inferInstanceAs (IsIso (𝟙 _))
  · exact ⟨(colimitCoconeOfUnique (fun _ : Unit ↦ T)).isColimit⟩
  · obtain ⟨e⟩ := aq_cq hf F M d O hO I r hr hI
    exact fun hz ↦ hCq (sec5u_liftReflectsZero M.I _ (hz.of_iso e.symm))

end Globalisation

/-! ### Definition 5.9.1: the cohomology modules -/

section ProperCohomology

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.9.1, p. 559, display (A.5.9.1). `H_q^j(X) = H^j(C_q(X))`, the cohomology of
the derived sections `C_q(X) = RΓ((X₀)_ét, 𝒦_X)` (≃ `A_q(X)`, `aq_cq`). -/
@[expose] def Hq (M : GlobalModel f) (j : ℤ) : ModuleCat.{0} Sh := (Cq M).homology j

/-- Paper: Complete Definition A.5.9.1, p. 559, `def:i46-proper-cohomology`, TeX 5464–5476 ("the pullback
`a₀⁻¹𝒦_Y → 𝒦_X` gives ... a map `a^* : C_q(Y) → C_q(X)`"), with Proposition 5.6.2 (`globalPullback`,
`Sec5i`). The actual sheaf pullback, bundled: models `M f hf` of `𝒦_X` for all smooth `X`, and the
chain maps `θ_a(W, V, t) : Γ(W, 𝒦_Y) → Γ(V, 𝒦_X)` on sections over every square `t : V → W` lying
over `a₀`, with the laws of `globalPullback`: naturality on squares, composition, identity,
quasi-isomorphism for étale `a` and isomorphic `t`, and the affine pullbacks `AffineChart.map φ` on
special fibres of charts under the chosen chart identifications. -/
structure Action where
  /-- The models of `𝒦_X`. -/
  M : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f → GlobalModel f
  /-- The pullbacks on sections over squares lying over `a₀`. -/
  θ : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
        (W : (EtaleSite.thickening g 0).Etale) (V : (EtaleSite.thickening f 0).Etale)
        (t : V.left ⟶ W.left), t ≫ W.hom = V.hom ≫ specialMap a ha →
          (sectionsCx (M g hg).I W ⟶ sectionsCx (M f hf).I V)
  /-- Naturality, composition, identity, étale invariance and the affine pullbacks. -/
  laws :
      (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
          {W₁ W₂ : (EtaleSite.thickening g 0).Etale} {V₁ V₂ : (EtaleSite.thickening f 0).Etale}
          (u : W₁ ⟶ W₂) (v : V₁ ⟶ V₂) (t₁ : V₁.left ⟶ W₁.left) (t₂ : V₂.left ⟶ W₂.left)
          (h₁ : t₁ ≫ W₁.hom = V₁.hom ≫ specialMap a ha)
          (h₂ : t₂ ≫ W₂.hom = V₂.hom ≫ specialMap a ha), v.left ≫ t₂ = t₁ ≫ u.left →
          sectionsMapCx (M g hg).I u ≫ θ a ha hf hg W₁ V₁ t₁ h₁ =
            θ a ha hf hg W₂ V₂ t₂ h₂ ≫ sectionsMapCx (M f hf).I v) ∧
      (∀ {X Y Z : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          {k : Z ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ g = f)
          (hb : b ≫ k = g) (hab : (a ≫ b) ≫ k = f) (hf : Smooth f) (hg : Smooth g) (hk : Smooth k)
          (W : (EtaleSite.thickening k 0).Etale) (V : (EtaleSite.thickening g 0).Etale)
          (U : (EtaleSite.thickening f 0).Etale) (t : V.left ⟶ W.left) (s : U.left ⟶ V.left)
          (ht : t ≫ W.hom = V.hom ≫ specialMap b hb) (hs : s ≫ V.hom = U.hom ≫ specialMap a ha)
          (hc : (s ≫ t) ≫ W.hom = U.hom ≫ specialMap (a ≫ b) hab),
          θ (a ≫ b) hab hf hk W U (s ≫ t) hc = θ b hb hg hk W V t ht ≫ θ a ha hf hg V U s hs) ∧
      (∀ {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (hf : Smooth f)
          (W : (EtaleSite.thickening f 0).Etale) h₁,
          θ (𝟙 X) (Category.id_comp f) hf hf W W (𝟙 _) h₁ = 𝟙 _) ∧
      (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g), Etale a →
          ∀ W V t h₁, IsIso t → QuasiIso (θ a ha hf hg W V t h₁)) ∧
      ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
        (c : EtaleChartOver g) (d : EtaleChartOver f) (φ : c.R →ₐ[S] d.R),
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = d.map ≫ a →
        let t := Spec.map (CommRingCat.ofHom (fibreHom φ))
        ∃ ht, DerivedCategory.Q.map (θ a ha hf hg c.fibreObj d.fibreObj t ht) ≫
          ((M f hf).chartIso d).hom = ((M g hg).chartIso c).hom ≫
            AffineChart.map (X := c.toAffineChart) (Y := d.toAffineChart) φ

/-- Paper: Complete Definition A.5.9.1, p. 559. The pullback `a^* : C_q(Y) → C_q(X)` on global sections induced
by an `Action`: `θ_a` over the square `X₀ → Y₀` of terminal objects. -/
@[expose] def pb (D : Action) {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f)
    (hf : Smooth f) (hg : Smooth g) : Cq (D.M g hg) ⟶ Cq (D.M f hf) :=
  D.θ a ha hf hg (topEtale _) (topEtale _) (specialMap a ha)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Paper: Complete Definition A.5.9.1, p. 559, and Proposition 5.6.2. The de Rham complex `Ω^•_{B/ℤ}` of a ring
`B`, regarded as a `ℤ`-indexed complex of `Ŝ`-modules through `q ↦ 1`. -/
@[expose] def dr (B : CommRingCat.{0}) : (CochainComplex (ModuleCat.{0} Sh) ℤ) :=
  (((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
    (KaehlerDifferential.deRhamComplex ℤ B)).extend ComplexShape.embeddingUpNat

/-- Paper: Complete Definition A.5.9.1, p. 559. The ordinary de Rham pullback `Ω^•_{B/ℤ} → Ω^•_{C/ℤ}` of a ring
map `B → C`, regarded over `Ŝ`. -/
@[expose] def drMap {B C : CommRingCat.{0}} (u : B ⟶ C) : dr B ⟶ dr C :=
  HomologicalComplex.extendMap
    (((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).map
      (EtaleSite.ordinaryMap u.hom)) ComplexShape.embeddingUpNat

/-- Paper: Complete Definition A.5.9.1, p. 559 ("The printed map comes from the sheaf pullback"), with
Proposition 5.6.2 ("`𝒦/h ≃ Ω^•_{X₀/ℤ}`") and Lemma 5.10.4. The pullbacks of an `Action` reduce modulo
`h` to the ordinary de Rham pullbacks: there are identifications
`RΓ(V, 𝒦_X)/h ≃ Ω^•_{B/ℤ}` for every affine étale `V = Spec B → X₀`, under which the reduction of
`θ_a` along every square of affines over `a₀` (ring map `u : B_W → B_V`) is the de Rham map of `u`. -/
@[expose] def OrdinarySquares (D : Action) : Prop :=
  ∃ e : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
    (V : (EtaleSite.thickening f 0).AffineEtale),
    DerivedCategory.Q.obj (derivedRed 1 (sectionsCx (D.M f hf).I
      ((Scheme.AffineEtale.Spec _).obj V))) ≅ DerivedCategory.Q.obj (dr V.left.unop),
    ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
      (W : (EtaleSite.thickening g 0).AffineEtale) (V : (EtaleSite.thickening f 0).AffineEtale)
      (u : W.left.unop ⟶ V.left.unop) (hu : Spec.map u ≫ ((Scheme.AffineEtale.Spec _).obj W).hom =
        ((Scheme.AffineEtale.Spec _).obj V).hom ≫ specialMap a ha),
      DerivedCategory.Q.map (derivedRedMap 1
        (D.θ a ha hf hg _ _ (Spec.map u) hu)) ≫ (e f hf V).hom =
        (e g hg W).hom ≫ DerivedCategory.Q.map (drMap u)

/-- Paper: Complete Definition A.5.9.1, p. 559, `def:i46-proper-cohomology`, TeX 5464–5476 ("the pullback
`a₀⁻¹𝒦_Y → 𝒦_X` gives ... a map `a^* : C_q(Y) → C_q(X)` in `D(Ŝ)`. The identities for composition
and the identity morphism follow from those for the maps of sheaf complexes"). There is an actual
sheaf pullback (`Action`) reducing modulo `h` to the ordinary de Rham pullbacks
(`OrdinarySquares`), and the induced maps `a^* = Q(pb D a)` on `C_q` satisfy `(b a)^* = a^* b^*`,
`id^* = id`, and are isomorphisms for isomorphisms `a`. -/
theorem cq_pullback :
    ∃ D : Action, OrdinarySquares D ∧
      (∀ {X Y Z : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          {k : Z ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ g = f)
          (hb : b ≫ k = g) (hab : (a ≫ b) ≫ k = f) (hf : Smooth f) (hg : Smooth g)
          (hk : Smooth k), DerivedCategory.Q.map (pb D (a ≫ b) hab hf hk) =
            DerivedCategory.Q.map (pb D b hb hg hk) ≫ DerivedCategory.Q.map (pb D a ha hf hg)) ∧
      (∀ {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (hf : Smooth f),
          DerivedCategory.Q.map (pb D (𝟙 X) (Category.id_comp f) hf hf) = 𝟙 _) ∧
      ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g), IsIso a →
        IsIso (DerivedCategory.Q.map (pb D a ha hf hg)) := by
  sorry

end ProperCohomology

/-! ### Lemma 5.9.2: finite resolutions over the completed base -/

section RegularBase

section

local notation "Ih" => (Ideal.span (Set.singleton h))
local notation "t" => (algebraMap S Sh h)

private theorem sec5u_completedBaseAug :
    ∃ e : Sh →+* ℤ, Function.Surjective e ∧ RingHom.ker e = Ideal.span {t} := by
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hker' : Ideal.span {h} = RingHom.ker ev := by
    simpa only [ev, h, Polynomial.C_1] using (Polynomial.ker_evalRingHom (1 : ℤ)).symm
  have hker : Ih = RingHom.ker ev := hker'
  have heval : Function.Surjective ev := fun z ↦ ⟨Polynomial.C z, Polynomial.eval_C⟩
  let e : (S ⧸ Ih) ≃+* ℤ :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective heval)
  let red := (AdicCompletion.evalOneₐ Ih).toRingHom
  refine ⟨e.toRingHom.comp red, e.surjective.comp (AdicCompletion.evalOneₐ_surjective Ih), ?_⟩
  rw [RingHom.ker_comp_of_injective _ e.injective,
    AdicCompletion.ker_evalOneₐ_eq_map Ih (Submodule.fg_span_singleton h)]
  have hmap : Ideal.map (algebraMap S Sh) (Ideal.span {h}) = Ideal.span {t} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact hmap

private theorem sec5u_completedBaseMaximal (e : Sh →+* ℤ) (he : Function.Surjective e)
    (hker : RingHom.ker e = Ideal.span {t}) (m : Ideal Sh) [m.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2 := by
  have hmap : Ideal.map (algebraMap S Sh) (Ideal.span {h}) = Ideal.span {t} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hJmap : Ideal.map (algebraMap S Sh) Ih = RingHom.ker e := hmap.trans hker.symm
  have : IsAdicComplete (RingHom.ker e) Sh :=
    hJmap ▸ AdicCompletion.isAdicComplete_self Ih (Submodule.fg_span_singleton h)
  have hJm : RingHom.ker e ≤ m := (IsAdicComplete.le_jacobson (RingHom.ker e)).trans
    (Ideal.ringJacobson_le_jacobson.trans (Ideal.jacobson_eq_self_of_isMaximal (I := m)).le)
  have hp : (m.map e).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le he hJm
  have hpht : (m.map e).height = 1 :=
    IsPrincipalIdealRing.height_eq_one_of_isMaximal _ Int.not_isField
  have hlt : RingHom.ker e < m := lt_of_le_of_ne hJm fun hEq ↦ by
    rw [← hEq, RingHom.map_ker, Ideal.height_bot] at hpht
    exact zero_ne_one hpht
  have hreg : IsSMulRegular Sh h := Module.Flat.isSMulRegular_of_isRegular
    (IsRegular.of_ne_zero (by simpa only [h, Polynomial.C_1] using
      (Polynomial.X_sub_C_ne_zero (1 : ℤ))))
  have ht : t ∈ nonZeroDivisors Sh := by
    apply isRegular_iff_mem_nonZeroDivisors.mp
    apply (Commute.isRegular_iff fun x : Sh ↦ Commute.all _ x).mpr
    simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using hreg
  have hJprime : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  have hheight : 2 ≤ m.height := by
    calc
      2 = 1 + 1 := by norm_num
      _ ≤ (RingHom.ker e).height + 1 := by
        rw [hker]
        exact add_le_add_left (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ht) 1
      _ ≤ m.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal (m.map e)
  have hp' : m.map e = Ideal.span {p} := hp
  have hgen : m = Ideal.span {t, (p : Sh)} := by
    have hmap : (Ideal.span {(p : Sh)}).map e = m.map e := by
      rw [hp', Ideal.map_span, Set.image_singleton, map_intCast, Int.cast_id]
    have hcm := Ideal.comap_map_of_surjective e he m
    rw [← RingHom.ker_eq_comap_bot, sup_of_le_left hJm, ← hmap,
      Ideal.comap_map_of_surjective e he, ← RingHom.ker_eq_comap_bot, hker,
      sup_comm, ← Ideal.span_insert] at hcm
    exact hcm.symm
  let L := Localization.AtPrime m
  let a := algebraMap Sh L
  have hdim : 2 ≤ ringKrullDim L := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m L]
    exact WithBot.coe_le_coe.mpr hheight
  have hspan : (IsLocalRing.maximalIdeal L).spanFinrank ≤ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, congrArg (Ideal.map a) hgen,
      Ideal.map_span, Set.image_pair]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite
      ((Set.finite_singleton (a (p : Sh))).insert (a t))).trans ?_
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le (a t) {a (p : Sh)}
  have hspan' : ((IsLocalRing.maximalIdeal L).spanFinrank : WithBot ℕ∞) ≤ 2 := by
    exact_mod_cast hspan
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le L (hspan'.trans hdim),
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal L).trans hspan') hdim⟩

end

/-- Paper: Complete Lemma A.5.9.2, p. 559, `lem:i46-regular-base`, first assertion, TeX 5478–5480. The ring
`Ŝ = ℤ[[h]]` has global dimension two: every `Ŝ`-module has projective dimension at most two, and
some module (e.g. `Ŝ/(p, h) = 𝔽_p`) has projective dimension exactly two. -/
theorem completedBase_gldim :
    (∀ M : ModuleCat.{0} Sh, HasProjectiveDimensionLE M 2) ∧
      ∃ M : ModuleCat.{0} Sh, ¬ HasProjectiveDimensionLE M 1 := by
  obtain ⟨e, he, hker⟩ := sec5u_completedBaseAug
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top e)
  have hMax : (∀ (p : Ideal Sh), ∀ _ : p.IsMaximal, IsRegularLocalRing (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) ≤ (2 : WithBot ℕ∞)) ∧
      ∃ p : Ideal Sh, ∃ _ : p.IsMaximal, ringKrullDim (Localization.AtPrime p) = (2 : WithBot ℕ∞) := by
    refine ⟨?_, m, hm, (sec5u_completedBaseMaximal e he hker m).2⟩
    intro p hp
    obtain ⟨hreg, hdim⟩ := sec5u_completedBaseMaximal e he hker p
    exact ⟨hreg, hdim.le⟩
  have hDim : (⨆ M : ModuleCat.{0} Sh, projectiveDimension M) = 2 :=
    ((Stacks.RegularRing.GlobalDimension.solution (R := Sh) 2).out 3 1).mp hMax
  refine ⟨fun M ↦ (projectiveDimension_le_iff M 2).mp ((le_iSup _ M).trans hDim.le), ?_⟩
  by_contra! h
  have hLe : (⨆ M : ModuleCat.{0} Sh, projectiveDimension M) ≤ 1 :=
    iSup_le fun M ↦ (projectiveDimension_le_iff M 1).mpr (h M)
  rw [hDim] at hLe
  norm_num at hLe

/-- Paper: Complete Lemma A.5.9.2, p. 559, second assertion, TeX 5480–5481. Every finite `Ŝ`-module `N` has a
resolution `0 → P₂ → P₁ → P₀ → N → 0` of length at most two by finite projective `Ŝ`-modules. -/
theorem completedBase_resolution (N : Type) [AddCommGroup N] [Module Sh N] [Module.Finite Sh N] :
    ∃ (P₀ P₁ P₂ : Type) (_ : AddCommGroup P₀) (_ : AddCommGroup P₁) (_ : AddCommGroup P₂)
      (_ : Module Sh P₀) (_ : Module Sh P₁) (_ : Module Sh P₂)
      (d₂ : P₂ →ₗ[Sh] P₁) (d₁ : P₁ →ₗ[Sh] P₀) (ε : P₀ →ₗ[Sh] N),
      Module.Finite Sh P₀ ∧ Module.Finite Sh P₁ ∧ Module.Finite Sh P₂ ∧
      Module.Projective Sh P₀ ∧ Module.Projective Sh P₁ ∧ Module.Projective Sh P₂ ∧
      Function.Injective d₂ ∧ LinearMap.range d₂ = LinearMap.ker d₁ ∧
      LinearMap.range d₁ = LinearMap.ker ε ∧ Function.Surjective ε := by
  obtain ⟨n, ε, hε⟩ := Module.Finite.exists_fin' Sh N
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Sh (LinearMap.ker ε)
  have hN : HasProjectiveDimensionLT (ModuleCat.of Sh N) 3 := completedBase_gldim.1 _
  have hK : HasProjectiveDimensionLT (ModuleCat.of Sh (LinearMap.ker ε)) 2 :=
    ((LinearMap.shortExact_shortComplexKer hε).hasProjectiveDimensionLT_X₃_iff 1
      (inferInstanceAs (Projective (ModuleCat.of Sh (Fin n → Sh))))).mp hN
  have hP : HasProjectiveDimensionLT (ModuleCat.of Sh (LinearMap.ker f)) 1 :=
    ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff 0
      (inferInstanceAs (Projective (ModuleCat.of Sh (Fin m → Sh))))).mp hK
  have hProjective : Module.Projective Sh (LinearMap.ker f) :=
    (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr hP)
  let d₁ := (LinearMap.ker ε).subtype.comp f
  refine ⟨Fin n → Sh, Fin m → Sh, LinearMap.ker f, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, (LinearMap.ker f).subtype, d₁, ε,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hProjective,
    (LinearMap.ker f).injective_subtype, ?_, ?_, hε⟩
  · rw [Submodule.range_subtype]
    ext x
    simp only [d₁, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.coe_eq_zero]
  · exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hf)).trans
      (Submodule.range_subtype _)

end RegularBase

/-! ### Propositions 5.9.3 and 5.9.4: finiteness and products of projective lines -/

section ProperFinite

/-- Paper: Complete Proposition A.5.9.3, p. 559, `prop:properqfinite`, TeX 5485–5528. Let `X` be proper and
smooth over `S = ℤ[q]`. The complex `C_q(X)` of derived sections of `𝒦_X` on `(X₀)_ét` is perfect
over `Ŝ = ℤ[[q − 1]]`: it is isomorphic in `D(Ŝ)` to a bounded complex of finite projective
`Ŝ`-modules. In particular every `H_q^j(X)` is a finite `Ŝ`-module. -/
theorem properqFinite {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (_hf : Smooth f)
    (_hp : IsProper f) (M : GlobalModel f) :
    (∃ (P : CochainComplex (ModuleCat.{0} Sh) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        (∀ n, Module.Finite Sh (P.X n) ∧ Module.Projective Sh (P.X n)) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj (Cq M))) ∧
      ∀ j, Module.Finite Sh (Hq M j) := by
  sorry

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Paper: Complete Proposition A.5.9.4, p. 560. The projective line `ℙ¹_S = Proj S[x₀, x₁]` (standard grading)
over `Spec S`. -/
@[expose] def projLine : Over (Spec (CommRingCat.of S)) :=
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) S) ≫
    Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial.homogeneousSubmodule (Fin 2) S 0))))

/-- Paper: Complete Proposition A.5.9.4, p. 560. The `d`-fold product `(ℙ¹_S)^d` over `Spec S`. -/
@[expose] def projLinePow (d : ℕ) : Over (Spec (CommRingCat.of S)) := ∏ᶜ (fun _ : Fin d ↦ projLine)

/-- Paper: Complete Proposition A.5.9.4, p. 560, `prop:properproducts`, TeX 5530–5546. For `X = (ℙ¹_S)^d`
(smooth and proper over `S`, `projLinePow_geometry`) and every model of `𝒦_X`, `H_q^{2r}(X) ≃ Ŝ^{binom(d, r)}` for
`0 ≤ r ≤ d`, and `H_q^j(X) = 0` in all other degrees. -/
theorem properProducts (d : ℕ) (M : GlobalModel (projLinePow d).hom) :
    (∀ r : ℕ, r ≤ d →
      Nonempty (Hq M (2 * r) ≅ ModuleCat.of Sh (Fin (d.choose r) → Sh))) ∧
      ∀ j : ℤ, (∀ r : ℕ, r ≤ d → j ≠ 2 * r) → IsZero (Hq M j) := by
  sorry

section

open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem ft338_lineSmooth : Smooth projLine.hom := by
  have heq : projLine.hom = projToSpecCoeff S 1 := by
    dsimp only [projLine, Over.mk_hom, projToSpecCoeff]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun b ↦ Subtype.ext ?_)
    exact (DirectSum.decompose_of_mem_same _ (MvPolynomial.isHomogeneous_C (Fin 2) b)).symm
  rw [heq]
  exact smooth_projToSpecCoeff S 1

private theorem ft338_lineProper : IsProper projLine.hom := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) S
  have hbij : Function.Bijective (algebraMap S (𝒜 0)) :=
    ⟨fun _ _ h₁ ↦ MvPolynomial.C_injective (Fin 2) S (congrArg Subtype.val h₁),
      exists_algebraMap_eq S 1⟩
  have : IsScalarTower S (𝒜 0) (MvPolynomial (Fin 2) S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 2) S) :=
    Algebra.FiniteType.of_restrictScalars_finiteType S (𝒜 0) (MvPolynomial (Fin 2) S)
  have : IsIso (CommRingCat.ofHom (algebraMap S (𝒜 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap S (𝒜 0)))) :=
    Scheme.Spec.map_isIso (CommRingCat.ofHom (algebraMap S (𝒜 0))).op
  exact inferInstanceAs (IsProper (Proj.toSpecZero 𝒜 ≫
    Spec.map (CommRingCat.ofHom (algebraMap S (𝒜 0)))))

-- Split off coordinate zero. The binary product in the slice is a pullback over T.
private theorem ft338_powerSucc {T : Scheme.{0}} (Y : Over T) (d : ℕ) :
    let A := ∏ᶜ (fun _ : Fin d ↦ Y)
    let B := ∏ᶜ (fun _ : Fin (d + 1) ↦ Y)
    ∃ (p : B ⟶ Y) (q : B ⟶ A), IsPullback p.left q.left Y.hom A.hom := by
  intro A B
  let π := Pi.π (fun _ : Fin (d + 1) ↦ Y)
  let ρ := Pi.π (fun _ : Fin d ↦ Y)
  let q : B ⟶ A := Pi.lift (fun i : Fin d ↦ π i.succ)
  have hq (i : Fin d) : q ≫ ρ i = π i.succ := Pi.lift_comp_π _ i
  refine ⟨π 0, q, Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (π 0) q) ?_⟩
  let legs (s : BinaryFan Y A) : Fin (d + 1) → (s.pt ⟶ Y) :=
    Fin.cons s.fst (fun i ↦ s.snd ≫ ρ i)
  refine BinaryFan.isLimitMk (fun s ↦ Pi.lift (legs s)) ?_ ?_ ?_
  · intro s
    exact (Pi.lift_comp_π (legs s) 0).trans (Fin.cons_zero _ _)
  · intro s
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, hq i]
    exact (Pi.lift_comp_π (legs s) i.succ).trans (Fin.cons_succ _ _ i)
  · intro s m hm hn
    apply Pi.hom_ext
    intro j
    rw [Pi.lift_comp_π]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [legs, Fin.cons_zero] using hm
    · simp only [legs, Fin.cons_succ]
      exact (congrArg (m ≫ ·) (hq i).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ i) hn))

private theorem ft338_powerGeometry {T : Scheme.{0}} (Y : Over T)
    (hs : Smooth Y.hom) (hp : IsProper Y.hom) (d : ℕ) :
    Smooth (∏ᶜ (fun _ : Fin d ↦ Y)).hom ∧ IsProper (∏ᶜ (fun _ : Fin d ↦ Y)).hom := by
  induction d with
  | zero =>
    let A := ∏ᶜ (fun _ : Fin 0 ↦ Y)
    let hA : IsTerminal A := IsTerminal.ofUniqueHom
      (fun _ ↦ Pi.lift (fun i : Fin 0 ↦ Fin.elim0 i))
      (fun _ _ ↦ Pi.hom_ext _ _ (fun i : Fin 0 ↦ Fin.elim0 i))
    let e : A ≅ Over.mk (𝟙 T) := hA.uniqueUpToIso Over.mkIdTerminal
    let u : A.left ≅ T := (Over.forget T).mapIso e
    have hu : u.hom ≫ 𝟙 T = A.hom := e.hom.w
    rw [Category.comp_id] at hu
    rw [← hu]
    exact ⟨inferInstance, inferInstance⟩
  | succ d ih =>
    obtain ⟨p, q, hpb⟩ := ft338_powerSucc Y d
    rw [← q.w]
    exact ⟨MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback hpb hs) ih.1,
      MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback hpb hp) ih.2⟩

end

/-- Paper: Complete Proposition A.5.9.4, p. 560 ("For `X = (ℙ¹_S)^d`"). For every `d`, the product
`(ℙ¹_S)^d` is smooth and proper over `S` (for `d = 0` it is `Spec S` with its identity; in general by
base change and composition), and a model of `𝒦_{(ℙ¹_S)^d}` exists. -/
theorem projLinePow_geometry (d : ℕ) :
    Smooth (projLinePow d).hom ∧ IsProper (projLinePow d).hom ∧
      Nonempty (GlobalModel (projLinePow d).hom) := by
  obtain ⟨hs, hp⟩ := ft338_powerGeometry projLine ft338_lineSmooth ft338_lineProper d
  exact ⟨hs, hp, globalEtale hs⟩

/-- Paper: Complete §A.5.9 (joint non-vacuity for Propositions 5.9.3 and 5.9.4). The projective
line `ℙ¹_S` is smooth and proper over `S`, a model of `𝒦_{ℙ¹}` exists, and `H_q^0(ℙ¹)` is
nonzero. -/
theorem properq_joint :
    ∃ M : GlobalModel (projLinePow 1).hom,
      Smooth (projLinePow 1).hom ∧ IsProper (projLinePow 1).hom ∧ Nontrivial (Hq M 0) := by
  obtain ⟨hs, hp, ⟨M⟩⟩ := projLinePow_geometry 1
  obtain ⟨e⟩ := (properProducts 1 M).1 0 (Nat.zero_le _)
  obtain ⟨_, he, _⟩ := sec5u_completedBaseAug
  have : Nontrivial Sh := he.nontrivial
  have : Nonempty (Fin (Nat.choose 1 0)) := ⟨⟨0, by decide⟩⟩
  have hNontrivial : Nontrivial (Hq M (2 * (0 : ℕ))) := e.toLinearEquiv.symm.injective.nontrivial
  exact ⟨M, hs, hp, by simpa only [Nat.cast_zero, mul_zero] using hNontrivial⟩

end ProperFinite

end Masullo.ADI.Globalization
