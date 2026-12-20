module

public import Masullo.PartI.Chapter2.CrystallineSite.Comparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Naturality of the comparison of Theorem I.2.1.2.1 (Complete pp. 55–56)

Clause `c3` of Theorem I.2.1.2.1 ("There are *natural* equivalences", p. 55): the two equivalences
of (I.2.1.2.1) are natural in `X`, respectively in `A`.

Naturality needs a pullback on the left-hand side: `Cris_q(X)` is defined for each `X` separately
and `Masullo.Complete.CrystallineSite.cohomology` carries no map along `Y → X`. The pullbacks are
described in the manuscript on p. 56, immediately after the proof: "The calculation also describes
the pullbacks. For `X' → X` we use pairs of affine charts `U' → X'`, `U → X` with a map `U' → U`
over `X` and the induced maps of the presentations determined by the chosen generating sets. If
`f : A_U → A_{U'}` is the resulting homomorphism, the substitutions of Definition I.1.6.1.1 send
each `X_v` to `X_{f(v)}`."

* `IsChartProjection X c`: the family `c U : RΓ(Cris_q(X), O_{q,X}) → C_ℋ(A_U)` of chart values of
  the comparison, pinned to the site by the unit square of `cohomology_iso_labels` on ordinary
  global sections and by `labelProjection`. This is the equivalence of (I.2.1.2.1) read chartwise.
* `comparison_natural_pullback`: clause `c3` in `X`. There are chart projections and pullback maps
  `pb g : RΓ(Cris_q(X), O_{q,X}) → RΓ(Cris_q(Y), O_{q,Y})`, functorial in `g`, such that every
  chart pair `(U, U', f)` of p. 56 gives a commuting square with `C_ℋ(f)`.
* `comparison_natural_affine`: clause `c3` in `A`, for the second equivalence: the identification
  `RΓ(Cris_q(Spec A), O) ≃ C_ℋ(A)` (the chart value at the chart `X ≅ Spec A`) carries the
  pullback along `Spec f` to `C_ℋ(f)`.
* `chartPair_line_witness`: a chart pair for a map which is not an isomorphism (the point inside
  the line), so that the squares of `comparison_natural_pullback` are not all squares over an
  identity.

The additive objectwise equivalences themselves are `cohomology_iso_affineRule` and
`cohomology_affine` (`Cohomology.lean`), and the natural multiplicative form of the right-hand side
is `comparison_natural_mul` (`Comparison.lean`), which gives the functor `K` on smooth schemes but
no map on `cohomology` itself.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals
  Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)

/-! ### The chart values of the comparison -/

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, equation (I.2.1.2.1). The family `c` of chart values
of the comparison: `c U : RΓ(Cris_q(X), O_{q,X}) → C_ℋ(A_U)` for every affine étale `U → X`.

The family is pinned to the site: it is the composite of the equivalence `e` of
`cohomology_iso_labels` (which is itself pinned by the unit square of `ν` on ordinary global
sections of `O_{q,X}` and the values of the rings `B^0_{U,V,r}`), the projection `labelProjection`
of the derived limit to the value `C_V(A_U)` at a pair `(U, V)`, and an identification `κ` of
`C_V(A_U)` with `C_ℋ(A_U)` natural in the pair, as in `labels_iso_affineRule`.

The last clause says that `c` is the first equivalence of (I.2.1.2.1) itself, read chartwise: for
every injective model `M` of the affine rule `U ↦ C_ℋ(A_U)` (which computes
`R lim_{U → X} C_ℋ(A_U)`) there is an isomorphism `s : RΓ(Cris_q(X), O_{q,X}) ≅ M.sections` whose
component at every affine étale `U → X` is `c U`. -/
@[expose] def IsChartProjection (X : SmSch)
    (c : ∀ U : X.obj.AffineEtale, DerivedCategory.Plus.ι.obj (cohomology X) ⟶
      DerivedCategory.Q.obj ((chartRule X).obj (op U))) : Prop :=
  ∃ (ν : (ChartSite.globalSections Habiro (topology X)).mapCochainComplexPlus.obj
        (ChartSite.structureComplex (diagram X)) ⟶
      (lim : (Label (etaleRings X) ⥤ ModuleCat.{0} Habiro) ⥤ _).mapCochainComplexPlus.obj
        (labelComplex X))
    (e : cohomology X ≅ (ChartSite.derivedLimit Habiro (Label (etaleRings X))).obj
      (DerivedCategory.Plus.Q.obj (labelComplex X)))
    (κ : labelFunctor X ≅ forgetGenerators X ⋙ chartRule X ⋙ DerivedCategory.Q),
    (∀ (ℓ : Label (etaleRings X)) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt (diagram X) ℓ r =
        ChartSite.sectionAt (diagram X) ((ℓ, .mk 0), OrderDual.toDual r)) ∧
    (ChartSite.globalSections Habiro (topology X)).rightDerivedFunctorPlusUnit.app _ ≫ e.hom =
      DerivedCategory.Plus.Q.map ν ≫
        (lim : (Label (etaleRings X) ⥤ ModuleCat.{0} Habiro) ⥤ _).rightDerivedFunctorPlusUnit.app
          _ ∧
    (∀ ℓ : Label (etaleRings X), c (labelChart ℓ) =
      DerivedCategory.Plus.ι.map e.hom ≫ labelProjection X ℓ ≫ κ.hom.app ℓ) ∧
    ∀ M : HyperModel ⊥ (chartRule X), ∃ s : DerivedCategory.Plus.ι.obj (cohomology X) ≅ M.sections,
      ∀ U : X.obj.AffineEtale, c U ≫ DerivedCategory.Q.map (M.unit.app (op U)) =
        s.hom ≫ DerivedCategory.Q.map (limit.π M.val (op U))

section

variable {C : Type*} [Category* C]

private theorem sw340_n06_unit_isIso {F : Cᵒᵖ ⥤ CochainComplex ModH ℤ} (M : HyperModel ⊥ F) (U : Cᵒᵖ) :
    IsIso (DerivedCategory.Q.map (M.unit.app U)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let E : Sheaf (⊥ : GrothendieckTopology C) ModH ≌ Cᵒᵖ ⥤ ModH := sheafBotEquivalence ModH
  let φ := Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor _ _ n)
  have h : IsIso (E.inverse.map φ) :=
    (GrothendieckTopology.W_iff_isIso_map_of_adjunction ⊥ E.symm.toAdjunction φ).mp (M.isLocal n)
  have : IsIso φ := isIso_of_reflects_iso φ E.inverse
  exact NatIso.isIso_app_of_isIso φ U

end

section

variable {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]

private def w355_15_asComplex :
    (Cᵒᵖ ⥤ CochainComplex ModH ℤ) ⥤ CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  obj G := {
    X := termPresheaf G
    d := fun i j => Functor.whiskerLeft G (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun U => (G.obj U).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (G.obj U).d_comp_d i j k) }
  map f := {
    f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun U => (f.app U).comm i j) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

private theorem w355_15_kInjective {F : Cᵒᵖ ⥤ CochainComplex ModH ℤ}
    (M : HyperModel ⊥ F) : (w355_15_asComplex.obj M.val).IsKInjective := by
  obtain ⟨b, hb⟩ := M.bounded
  have hbound : (w355_15_asComplex.obj M.val).IsStrictlyGE b := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [IsZero.iff_id_eq_zero]
    exact NatTrans.ext (funext fun U => (IsZero.iff_id_eq_zero _).mp (hb n hn U))
  have hinj (n : ℤ) : Injective ((w355_15_asComplex.obj M.val).X n) :=
    (sheafBotEquivalence (C := C) ModH).functor.injective_obj_of_injective (M.injective n)
  exact CochainComplex.isKInjective_of_injective _ b

private theorem w355_15_unit_quasiIso {F : Cᵒᵖ ⥤ CochainComplex ModH ℤ}
    (M : HyperModel ⊥ F) : QuasiIso (w355_15_asComplex.map M.unit) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro U
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (sw340_n06_unit_isIso M U)

/-- Two bounded below injective models of the same diagram give isomorphic sections,
with the isomorphism respecting the derived projections through their units. -/
private theorem w355_15_modelSectionsIso [HasLimitsOfShape Cᵒᵖ ModH]
    [HasLimitsOfShape Cᵒᵖ (CochainComplex ModH ℤ)]
    {F : Cᵒᵖ ⥤ CochainComplex ModH ℤ} (M N : HyperModel ⊥ F) :
    ∃ a : M.sections ≅ N.sections, ∀ U : Cᵒᵖ,
      DerivedCategory.Q.map (limit.π M.val U) ≫ (@asIso _ _ _ _ _ (sw340_n06_unit_isIso M U)).inv ≫
          DerivedCategory.Q.map (N.unit.app U) =
        a.hom ≫ DerivedCategory.Q.map (limit.π N.val U) := by
  have hM := w355_15_kInjective M
  have hN := w355_15_kInjective N
  have hi := w355_15_unit_quasiIso M
  have hj := w355_15_unit_quasiIso N
  let i := w355_15_asComplex.map M.unit
  let j := w355_15_asComplex.map N.unit
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso i j).1
  have hf : QuasiIso f := by
    have hf' : QuasiIso (i ≫ f) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, DerivedCategory.Q_map_eq_of_homotopy _ h]
      exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hj
    exact (quasiIso_iff_comp_left i f).1 hf'
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  let : L.Additive := ChartSite.instLimAdditive Habiro
  let l (G : Cᵒᵖ ⥤ CochainComplex ModH ℤ) :
      limit G ≅ (L.mapHomologicalComplex (.up ℤ)).obj (w355_15_asComplex.obj G) :=
    (limit.isLimit G).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval G)
  let a := L.mapHomotopyEquiv e
  have ha : IsIso (DerivedCategory.Q.map a.hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr a.quasiIso_hom
  let b := DerivedCategory.Q.mapIso (l M.val) ≪≫
    @asIso _ _ _ _ _ ha ≪≫ (DerivedCategory.Q.mapIso (l N.val)).symm
  refine ⟨b, ?_⟩
  intro U
  let E := (evaluation Cᵒᵖ ModH).obj U
  let p (G : Cᵒᵖ ⥤ CochainComplex ModH ℤ) :
      (L.mapHomologicalComplex (.up ℤ)).obj (w355_15_asComplex.obj G) ⟶ G.obj U :=
    (NatTrans.mapHomologicalComplex (ChartSite.limProjection Habiro U) (.up ℤ)).app _
  have hp (G : Cᵒᵖ ⥤ CochainComplex ModH ℤ) : (l G).hom ≫ p G = limit.π G U :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit G)
      (HomologicalComplex.isLimitConeOfHasLimitEval G) U
  let t : M.val.obj U ⟶ N.val.obj U := (E.mapHomologicalComplex (.up ℤ)).map e.hom
  have hnat : a.hom ≫ p N.val = p M.val ≫ t :=
    (NatTrans.mapHomologicalComplex (ChartSite.limProjection Habiro U) (.up ℤ)).naturality e.hom
  have he : DerivedCategory.Q.map (M.unit.app U) ≫
      DerivedCategory.Q.map t =
      DerivedCategory.Q.map (N.unit.app U) := by
    have h' := DerivedCategory.Q_map_eq_of_homotopy ModH (E.mapHomotopy h)
    rw [Functor.map_comp, DerivedCategory.Q.map_comp] at h'
    exact h'
  have hunit := sw340_n06_unit_isIso M U
  -- Move the limit comparison across its projection, then use the homotopy of the units.
  have hb : b.hom ≫ DerivedCategory.Q.map (limit.π N.val U) =
      DerivedCategory.Q.map (limit.π M.val U) ≫
        DerivedCategory.Q.map t := by
    rw [← hp N.val, ← hp M.val, DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
    simp only [b, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Functor.mapIso_inv, asIso_hom, ← DerivedCategory.Q.map_comp, Iso.inv_hom_id_assoc, hnat]
  have ht : (@asIso _ _ _ _ _ hunit).inv ≫ DerivedCategory.Q.map (N.unit.app U) =
      DerivedCategory.Q.map t := by
    apply (cancel_epi (DerivedCategory.Q.map (M.unit.app U))).mp
    exact (Iso.hom_inv_id_assoc (@asIso _ _ _ _ _ hunit) _).trans he.symm
  exact (congrArg (DerivedCategory.Q.map (limit.π M.val U) ≫ ·) ht).trans hb.symm

end

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. Non-vacuity of `IsChartProjection`: every smooth `X`
has a family of chart values of the comparison. It is obtained from `cohomology_iso_labels` and
`labels_iso_affineRule`. At an arbitrary affine étale `U → X`, take the projection of an injective
model's sections and invert its chartwise unit. These values agree with the labelled projections
and with the projections of every other injective model. -/
theorem exists_chartProjection (X : SmSch) :
    ∃ c : ∀ U : X.obj.AffineEtale, DerivedCategory.Plus.ι.obj (cohomology X) ⟶
      DerivedCategory.Q.obj ((chartRule X).obj (op U)), IsChartProjection X c := by
  obtain ⟨ν, e, hν, he⟩ := cohomology_iso_labels X
  obtain ⟨T⟩ := exists_threeValues X
  let M₀ := T.site
  obtain ⟨κ, e', hκ⟩ := labels_iso_affineRule X M₀
  let j := DerivedCategory.Plus.ι.mapIso e ≪≫ e'
  let u (U : X.obj.AffineEtale) := @asIso _ _ _ _ _ (sw340_n06_unit_isIso M₀ (op U))
  let c (U : X.obj.AffineEtale) : DerivedCategory.Plus.ι.obj (cohomology X) ⟶
      DerivedCategory.Q.obj ((chartRule X).obj (op U)) :=
    j.hom ≫ DerivedCategory.Q.map (limit.π M₀.val (op U)) ≫ (u U).inv
  have hc (U : X.obj.AffineEtale) : c U ≫ DerivedCategory.Q.map (M₀.unit.app (op U)) =
      j.hom ≫ DerivedCategory.Q.map (limit.π M₀.val (op U)) := by
    have hu : (u U).inv ≫ DerivedCategory.Q.map (M₀.unit.app (op U)) = 𝟙 _ :=
      (u U).inv_hom_id
    exact (Category.assoc _ _ _).trans (congrArg (j.hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map (limit.π M₀.val (op U)) ≫ ·)
        hu).trans (Category.comp_id _))))
  refine ⟨c, ν, e, κ, hν, he, ?_, ?_⟩
  · intro ℓ
    have := sw340_n06_unit_isIso M₀ (op (labelChart ℓ))
    apply (cancel_mono (DerivedCategory.Q.map (M₀.unit.app (op (labelChart ℓ))))).mp
    exact (hc _).trans ((Category.assoc _ _ _).trans
      ((congrArg (DerivedCategory.Plus.ι.map e.hom ≫ ·) (hκ ℓ).symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (DerivedCategory.Plus.ι.map e.hom ≫ ·) (Category.assoc _ _ _))).symm))
  · intro M
    have : HasLimitsOfShape (X.obj.AffineEtale)ᵒᵖ ModH :=
      hasLimitsOfShape_of_essentiallySmall.{0} _ _
    obtain ⟨a, ha⟩ := w355_15_modelSectionsIso M₀ M
    refine ⟨j ≪≫ a, fun U => ?_⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (j.hom ≫ ·) ((Category.assoc _ _ _).trans (ha (op U)))).trans
        (Category.assoc _ _ _).symm)

/-! ### Clause `c3`: naturality in `X` -/

section

private theorem sw340_n06_match_projections {D : Type*} [Category* D] {S T Z W U V : D}
    (i : S ≅ T) (j : Z ≅ T) (s : Z ≅ W) (d : W ⟶ U) (c : S ⟶ U)
    (u : U ⟶ V) [IsIso u] (p : T ⟶ V)
    (hc : c ≫ u = i.hom ≫ p) (hd : s.hom ≫ d ≫ u = j.hom ≫ p) :
    (i ≪≫ j.symm ≪≫ s).hom ≫ d = c := by
  apply (cancel_mono u).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hd, Iso.inv_hom_id_assoc, hc]

end

open Masullo.ADII.Higher Masullo.ADII.Scholze in
/-- Paper: Complete Theorem I.2.1.2.1, p. 55, clause `c3` ("There are *natural* equivalences"),
naturality in `X` of the first equivalence of (I.2.1.2.1).

There are chart values `c X U : RΓ(Cris_q(X), O_{q,X}) → C_ℋ(A_U)` of the comparison for every
smooth `X` (`IsChartProjection`, which pins them to the ordinary global sections of `O_{q,X}`), and
pullback maps `pb X Y g : RΓ(Cris_q(X), O_{q,X}) → RΓ(Cris_q(Y), O_{q,Y})` for every morphism
`g : Y → X` of smooth `ℤ`-schemes, such that

* `pb` is functorial: it takes the identity to the identity and reverses composites;
* `pb` is the pullback described on p. 56: for every pair of affine charts `U → X`, `U' → Y` with a
  map `Spec(A_{U'}) → Spec(A_U)` over `g` (the homomorphism `f : A_U → A_{U'}`), the square formed
  by `pb X Y g`, the chart values at `U` and `U'`, and `C_ℋ(f)` commutes.

Together these say that the equivalence of (I.2.1.2.1) is natural in `X`: the right-hand side
`R lim_{U → X} C_ℋ(A_U)` has exactly the pullbacks induced by the chart pairs
(`comparison_natural_mul`), and `pb` is the matching map on the cohomology of the site. -/
theorem comparison_natural_pullback :
    ∃ (c : ∀ (X : SmSch) (U : X.obj.AffineEtale), DerivedCategory.Plus.ι.obj (cohomology X) ⟶
        DerivedCategory.Q.obj ((chartRule X).obj (op U)))
      (pb : ∀ (X Y : SmSch), (Y ⟶ X) →
        (DerivedCategory.Plus.ι.obj (cohomology X) ⟶ DerivedCategory.Plus.ι.obj (cohomology Y))),
      (∀ X : SmSch, IsChartProjection X (c X)) ∧
      (∀ X : SmSch, pb X X (𝟙 X) = 𝟙 _) ∧
      (∀ (X Y Z : SmSch) (g : Y ⟶ X) (k : Z ⟶ Y),
        pb X Z (k ≫ g) = pb X Y g ≫ pb Y Z k) ∧
      ∀ (X Y : SmSch) (g : Y ⟶ X) (U : X.obj.AffineEtale) (V : Y.obj.AffineEtale)
        (f : (Descent.chartRings X).obj (op U) ⟶ (Descent.chartRings Y).obj (op V)),
        Spec.map f.hom ≫ U.hom = V.hom ≫ g.hom →
        pb X Y g ≫ c Y V = c X U ≫ DerivedCategory.Q.map (habiroCohomologyComplex.map f) := by
  obtain ⟨K, L, hL, s, e, p, -, -, -, hmodel, hpair⟩ := comparison_natural_mul
  choose c hc using exists_chartProjection
  let M (X : SmSch) := (exists_threeValues X).some.site
  have hsections (X : SmSch) : ∃ j : DerivedCategory.Plus.ι.obj (cohomology X) ≅ (M X).sections,
      ∀ U : X.obj.AffineEtale, c X U ≫ DerivedCategory.Q.map ((M X).unit.app (op U)) =
        j.hom ≫ DerivedCategory.Q.map (limit.π (M X).val (op U)) := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hc X
    exact h (M X)
  choose j hj using hsections
  let B := Hab.commonFunctor habiroData
  let A := B ⋙ RelativeAlgebra.functor Habiro
  let W := RelativeAlgebra.weakEquivalences Habiro
  let t : A ⋙ W.Q ⋙ L ⟶ habiroCohomologyComplex ⋙ DerivedCategory.Q :=
    Functor.whiskerLeft A hL.hom ≫
      Functor.whiskerRight (Functor.whiskerLeft B (RelativeAlgebra.toAlternating Habiro))
        DerivedCategory.Q ≫
      Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q
  let F := K ⋙ L
  let d (X : SmSch) (U : X.obj.AffineEtale) :
      F.obj (op X) ⟶ DerivedCategory.Q.obj ((chartRule X).obj (op U)) :=
    L.map (p X U) ≫ t.app ((Descent.chartRings X).obj (op U))
  let a (X : SmSch) : DerivedCategory.Plus.ι.obj (cohomology X) ≅ F.obj (op X) :=
    j X ≪≫ (e X (M X)).symm ≪≫ s X
  have ha (X : SmSch) (U : X.obj.AffineEtale) : (a X).hom ≫ d X U = c X U := by
    let u := DerivedCategory.Q.map ((M X).unit.app (op U))
    let R := (Descent.chartRings X).obj (op U)
    have : IsIso u := sw340_n06_unit_isIso (M X) (op U)
    have hdu : d X U ≫ u = L.map (p X U) ≫ hL.hom.app (A.obj R) ≫
        DerivedCategory.Q.map ((RelativeAlgebra.toAlternating Habiro).app (B.obj R)) ≫
        DerivedCategory.Q.map (habiroCohomologyComplexUnit.app R) ≫ u :=
      (Category.assoc _ _ _).trans (congrArg (L.map (p X U) ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (hL.hom.app (A.obj R) ≫ ·) (Category.assoc _ _ _))))
    exact sw340_n06_match_projections (j X) (e X (M X)) (s X) (d X U) (c X U) u _
      (hj X U) ((congrArg ((s X).hom ≫ ·) hdu).trans (hmodel X U (M X)))
  let pb (X Y : SmSch) (g : Y ⟶ X) :
      DerivedCategory.Plus.ι.obj (cohomology X) ⟶ DerivedCategory.Plus.ι.obj (cohomology Y) :=
    (a X).hom ≫ F.map g.op ≫ (a Y).inv
  refine ⟨c, pb, hc, ?_, ?_, ?_⟩
  · intro X
    simp only [pb, op_id, F.map_id, Category.id_comp, Iso.hom_inv_id]
  · intro X Y Z g k
    simp only [pb, op_comp, F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  · intro X Y g U V f h
    have hp : L.map (K.map g.op) ≫ L.map (p Y V) =
        L.map (p X U) ≫ L.map (W.Q.map (A.map f)) := by
      simpa only [Functor.map_comp] using congrArg L.map (hpair X Y g U V f h)
    have hd : F.map g.op ≫ d Y V =
        d X U ≫ DerivedCategory.Q.map (habiroCohomologyComplex.map f) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.app _) hp).trans
        ((Category.assoc _ _ _).trans ((congrArg (L.map (p X U) ≫ ·) (t.naturality f)).trans
          (Category.assoc _ _ _).symm)))
    have hpb : pb X Y g ≫ c Y V = (a X).hom ≫ (F.map g.op ≫ d Y V) := by
      rw [← ha Y V]
      simp only [pb, Category.assoc, Iso.inv_hom_id_assoc]
    exact hpb.trans ((congrArg ((a X).hom ≫ ·) hd).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ DerivedCategory.Q.map (habiroCohomologyComplex.map f)) (ha X U))))

/-! ### Clause `c3`: naturality in `A` -/

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, clause `c3`, naturality in `A` of the second
equivalence `RΓ(Cris_q(Spec A), O_{q,Spec A}) ≃ C_ℋ(A)` of (I.2.1.2.1).

On top of the data of `comparison_natural_pullback` there are identifications
`i X A e : RΓ(Cris_q(X), O_{q,X}) ≅ C_ℋ(A)` for every smooth `ℤ`-algebra `A` and every
`e : X ≅ Spec(A)`, which are the chart values at the chart `e.inv : Spec(A) → X` (so the second
equivalence is the first one evaluated at the whole chart, as in `cohomology_affine`), and these
identifications carry the pullback along a morphism `g : Y → X` lying over `Spec(f)` to `C_ℋ(f)`:
the second equivalence is natural in `A`. -/
theorem comparison_natural_affine :
    ∃ (c : ∀ (X : SmSch) (U : X.obj.AffineEtale), DerivedCategory.Plus.ι.obj (cohomology X) ⟶
        DerivedCategory.Q.obj ((chartRule X).obj (op U)))
      (pb : ∀ (X Y : SmSch), (Y ⟶ X) →
        (DerivedCategory.Plus.ι.obj (cohomology X) ⟶ DerivedCategory.Plus.ι.obj (cohomology Y)))
      (i : ∀ (X : SmSch) (A : SmoothZ), (X.obj ≅ Spec A.obj) →
        (DerivedCategory.Plus.ι.obj (cohomology X) ≅
          DerivedCategory.Q.obj (habiroCohomologyComplex.obj A))),
      (∀ X : SmSch, IsChartProjection X (c X)) ∧
      (∀ X : SmSch, pb X X (𝟙 X) = 𝟙 _) ∧
      (∀ (X Y Z : SmSch) (g : Y ⟶ X) (k : Z ⟶ Y),
        pb X Z (k ≫ g) = pb X Y g ≫ pb Y Z k) ∧
      (∀ (X Y : SmSch) (g : Y ⟶ X) (U : X.obj.AffineEtale) (V : Y.obj.AffineEtale)
        (f : (Descent.chartRings X).obj (op U) ⟶ (Descent.chartRings Y).obj (op V)),
        Spec.map f.hom ≫ U.hom = V.hom ≫ g.hom →
        pb X Y g ≫ c Y V = c X U ≫ DerivedCategory.Q.map (habiroCohomologyComplex.map f)) ∧
      (∀ (X : SmSch) (A : SmoothZ) (e : X.obj ≅ Spec A.obj),
        (i X A e).hom = c X (Scheme.AffineEtale.mk e.inv)) ∧
      ∀ (X Y : SmSch) (A B : SmoothZ) (eX : X.obj ≅ Spec A.obj) (eY : Y.obj ≅ Spec B.obj)
        (g : Y ⟶ X) (f : A ⟶ B), g.hom ≫ eX.hom = eY.hom ≫ Spec.map f.hom →
        pb X Y g ≫ (i Y B eY).hom = (i X A eX).hom ≫
          DerivedCategory.Q.map (habiroCohomologyComplex.map f) := by
  obtain ⟨c, pb, hc, hid, hcomp, hpair⟩ := comparison_natural_pullback
  have hi (X : SmSch) (U : X.obj.AffineEtale) (hU : IsIso U.hom) : IsIso (c X U) := by
    obtain ⟨ℓ, ⟨a⟩⟩ := exists_label U
    have : IsIso a.hom.left.unop :=
      ⟨a.inv.left.unop, congrArg (fun m : U ⟶ U => m.left.unop) a.inv_hom_id,
        congrArg (fun m : labelChart ℓ ⟶ labelChart ℓ => m.left.unop) a.hom_inv_id⟩
    have hℓ : IsIso (labelChart ℓ).hom := by
      rw [← ChartSite.EtaleChart.affineEtale_w a.hom]
      infer_instance
    have hp : IsIso (c X (labelChart ℓ)) := by
      obtain ⟨_, e, κ, _, _, h, _⟩ := hc X
      have he := DerivedCategory.Plus.ι.map_isIso e.hom
      have hκ := NatIso.isIso_app_of_isIso κ.hom ℓ
      have hπ := labelProjection_isIso ℓ hℓ
      exact (congrArg IsIso (h ℓ)).mpr
        (@IsIso.comp_isIso _ _ _ _ _ _ _ he (@IsIso.comp_isIso _ _ _ _ _ _ _ hπ hκ))
    let f : (Descent.chartRings X).obj (op (labelChart ℓ)) ⟶ (Descent.chartRings X).obj (op U) :=
      (Descent.chartRings X).map a.inv.op
    have : IsIso f := Functor.map_isIso _ _
    have hw : Spec.map f.hom ≫ (labelChart ℓ).hom = U.hom ≫ 𝟙 X.obj :=
      (ChartSite.EtaleChart.affineEtale_w a.inv).trans (Category.comp_id U.hom).symm
    have h := hpair X X (𝟙 X) (labelChart ℓ) U f hw
    rw [hid X, Category.id_comp] at h
    have hq := (habiroCohomologyComplex ⋙ DerivedCategory.Q).map_isIso f
    exact (congrArg IsIso h).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ hp hq)
  let i (X : SmSch) (A : SmoothZ) (e : X.obj ≅ Spec A.obj) :
      DerivedCategory.Plus.ι.obj (cohomology X) ≅
        DerivedCategory.Q.obj (habiroCohomologyComplex.obj A) :=
    @asIso _ _ _ _ _ (hi X (Scheme.AffineEtale.mk e.inv) (inferInstanceAs (IsIso e.inv)))
  refine ⟨c, pb, i, hc, hid, hcomp, hpair, fun _ _ _ => rfl, ?_⟩
  intro X Y A B eX eY g f h
  have hw : Spec.map f.hom ≫ eX.inv = eY.inv ≫ g.hom :=
    eY.eq_inv_comp.mpr ((Category.assoc _ _ _).symm.trans (eX.comp_inv_eq.mpr h.symm))
  exact hpair X Y g (Scheme.AffineEtale.mk eX.inv) (Scheme.AffineEtale.mk eY.inv) f hw

/-! ### Non-vacuity -/

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The chart pairs of the pullback description are not
all pairs over an identity: for the point inside the line (a smooth `ℤ`-algebra `A ≅ ℤ[x]`, the
point `B ≅ ℤ` and the evaluation `f : A → B` at `0`) the whole charts of `X = Spec(A)` and
`Y = Spec(B)` form a chart pair over `g = Spec(f)`, with both chart rings nonzero and `g` not an
isomorphism. The square of `comparison_natural_pullback` at this pair is the naturality of the
second equivalence of (I.2.1.2.1) for `f`. -/
theorem chartPair_line_witness :
    ∃ (A B : SmoothZ) (X Y : SmSch) (g : Y ⟶ X) (U : X.obj.AffineEtale) (V : Y.obj.AffineEtale)
      (f : (Descent.chartRings X).obj (op U) ⟶ (Descent.chartRings Y).obj (op V)),
      Spec.map f.hom ≫ U.hom = V.hom ≫ g.hom ∧
      Nonempty (A.obj ≃+* Polynomial ℤ) ∧ Nonempty (B.obj ≃+* ℤ) ∧
      Nontrivial ((Descent.chartRings X).obj (op U)).obj ∧
      Nontrivial ((Descent.chartRings Y).obj (op V)).obj ∧
      ¬ Function.Injective f.hom.hom := by
  obtain ⟨A, B, a, b, f, V, W, hw, i, hf, ha, -⟩ := stage_line_witness
  refine ⟨A, B, TaylorNatural.smoothSpec.obj (op A), TaylorNatural.smoothSpec.obj (op B),
    TaylorNatural.smoothSpec.map f.op, ChartSite.AffineEtale.whole A.obj,
    ChartSite.AffineEtale.whole B.obj, f, ?_, ⟨a⟩, ⟨b⟩, a.toEquiv.nontrivial,
    b.toEquiv.nontrivial, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro hinj
    have hx : f.hom.hom (a.symm Polynomial.X) = f.hom.hom 0 := by
      refine b.injective ?_
      rw [map_zero, map_zero, hf, a.apply_symm_apply, Polynomial.eval_X]
    have h0 : (a.symm Polynomial.X : A.obj) = 0 := hinj hx
    refine Polynomial.X_ne_zero (R := ℤ) ?_
    rw [← a.apply_symm_apply Polynomial.X, h0, map_zero]

end Masullo.Complete.CrystallineSite
