module

public import Masullo.PartI.Chapter2.CrystallineSite.Site
public import Masullo.PartI.Chapter2.CrystallineSite.DerivedLimit
public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
import Masullo.PartI.Chapter2.CrystallineSite.Cohomology_Imports

/-!
# Cohomology of the `q`-crystalline site (Complete Theorem I.2.1.2.1, pp. 55–56)

The proof has three steps.

* `cohomology_iso_charts`: the cohomology of `Cris_q(X)` is the derived limit of the rings
  `B^a_{U,V,r}` over all indices (equation (I.2.1.2.2) for `F = O_{q,X}`).
* `cohomology_iso_labels`: after the limits over `r` and `a` it is the derived limit over the pairs
  `(U, V)` of the complexes `C_V(A_U) = Tot(a ↦ lim_r B^a_{U,V,r})`.
* `labels_iso_affineRule`: forgetting `V` gives `R lim_{U → X} C_ℋ(A_U)`.

The first two are instances of theorems on `Masullo.Foundations.ChartSite`. Derived limits over `U` are
computed with the injective models `HyperModel ⊥ (chartRule X)` of §I.2.3.1.

`cohomology_iso_affineRule` and `cohomology_affine` are the two equivalences of (I.2.1.2.1).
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

variable (X : SmSch)

/-! ### The derived limit over the charts -/

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The cohomology `RΓ(Cris_q(X), O_{q,X})`, in the derived
category of `ℋ`-modules: the derived functor of global sections on sheaves of `ℋ`-modules on the site
`CrisQ X`. -/
@[expose] def cohomology : DerivedCategory.Plus ModH := ChartSite.siteCohomology (diagram X)

/-- The cohomology is that of the structure sheaf in degree zero. -/
theorem cohomology_def : cohomology X =
    (ChartSite.derivedGlobalSections Habiro (topology X)).obj
      (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero (structureSheaf X))) := by rfl

/-- The `ℋ`-modules `B^a_{U,V,r}`, as a diagram on the indices. -/
@[expose] def levels : (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ ⥤ ModH :=
  ChartSite.levelModules (diagram X)

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56, equation (I.2.1.2.2), for the structure sheaf.
"`RΓ(Cris_q(X), F) ≃ R lim_i RΓ((T_i)_ét, F_i)`", where "each term of this limit is given by its
ordinary sections on the affine chart": the cohomology of the site is the derived limit of the rings
`B^a_{U,V,r}`, compatibly with the values at the `T_i` of ordinary global sections.

Equation (I.2.1.2.2) is specialized here to `F = O_{q,X}` (the structure sheaf), not an arbitrary
abelian sheaf: the general formula would have to retain the derived chart sections `RΓ((T_i)_ét, F_i)`,
whereas for `O_{q,X}` these are the ordinary sections by affineness. The derived cofinality step
(passing from the site to its charts, and later forgetting `V`) uses the stronger filteredness
`Masullo.ADII.Site.ChartLabels.filtered` of the comma categories of the projection `(U, V) ↦ U`, rather
than only the ordinary initiality recorded in `instInitialForgetGenerators`. -/
theorem cohomology_iso_charts :
    ∃ (ν : (ChartSite.globalSections Habiro (topology X)).mapCochainComplexPlus.obj
          (ChartSite.structureComplex (diagram X)) ⟶
        (lim : (_ ⥤ ModuleCat.{0} Habiro) ⥤ _).mapCochainComplexPlus.obj
          (ChartSite.inDegreeZero (levels X)))
      (e : cohomology X ≅ (ChartSite.derivedLimit Habiro _).obj (DerivedCategory.Plus.Q.obj
        (ChartSite.inDegreeZero (levels X)))),
      (∀ i, ν.hom.f 0 ≫
          lim.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (levels X)).hom ≫
            limit.π (levels X) i = ChartSite.sectionAt (diagram X) i) ∧
      (ChartSite.globalSections Habiro (topology X)).rightDerivedFunctorPlusUnit.app _ ≫ e.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (_ ⥤ ModuleCat.{0} Habiro) ⥤ _).rightDerivedFunctorPlusUnit.app _ :=
  ChartSite.sections_over_charts (diagram X)

/-! ### The derived limit over the pairs `(U, V)` -/

/-- Paper: Complete §I.2.1.2, p. 55. The diagram of complexes
`(U, V) ↦ C_V(A_U) = Tot(a ↦ lim_r B^a_{U,V,r})`, by normalized cochains: "`r` gives the inverse
system defining the `h`-factorial completion and `a` gives the cosimplicial algebra of the
presentation". -/
@[expose] def labelComplex : CochainComplex.Plus (Label (etaleRings X) ⥤ ModuleCat.{0} Habiro) :=
  ChartSite.cechDiagram (diagram X)

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56. "For the structure sheaf we first take the limit
in `r`. The quotient maps are surjective so the ordinary inverse limit computes the `h`-factorial
completion. The limit in the simplex category now gives `C_V(A_U)`." The cohomology of the site is the
derived limit of the complexes `C_V(A_U)` over the pairs `(U, V)`, compatibly with the values in
`B^0_{U,V,r}` of ordinary global sections. -/
theorem cohomology_iso_labels :
    ∃ (ν : (ChartSite.globalSections Habiro (topology X)).mapCochainComplexPlus.obj
          (ChartSite.structureComplex (diagram X)) ⟶
        (lim : (Label (etaleRings X) ⥤ ModuleCat.{0} Habiro) ⥤ _).mapCochainComplexPlus.obj
          (labelComplex X))
      (e : cohomology X ≅ (ChartSite.derivedLimit Habiro (Label (etaleRings X))).obj
        (DerivedCategory.Plus.Q.obj (labelComplex X))),
      (∀ (ℓ : Label (etaleRings X)) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt (diagram X) ℓ r =
          ChartSite.sectionAt (diagram X) ((ℓ, .mk 0), OrderDual.toDual r)) ∧
      (ChartSite.globalSections Habiro (topology X)).rightDerivedFunctorPlusUnit.app _ ≫ e.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (Label (etaleRings X) ⥤ ModuleCat.{0} Habiro) ⥤ _).rightDerivedFunctorPlusUnit.app
            _ :=
  ChartSite.siteCohomology_iso_derivedLimit (diagram X)
    (chartAlgebras_surjectivePrecision (etaleRings X))

/-- The complexes `C_V(A_U)` as a functor of `(U, V)`, with values in the derived category of
`ℋ`-modules. -/
@[expose] def labelFunctor : Label (etaleRings X) ⥤ DerivedCategory ModH :=
  (labelComplex X).obj.asFunctor ⋙ DerivedCategory.Q

/-- The value at `(U, V)` of the derived limit: the projection `R lim_{(U,V)} C_V(A_U) → C_V(A_U)`. -/
@[expose] def labelProjection (ℓ : Label (etaleRings X)) :
    DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit Habiro (Label (etaleRings X))).obj
      (DerivedCategory.Plus.Q.obj (labelComplex X))) ⟶ (labelFunctor X).obj ℓ :=
  DerivedCategory.Plus.ι.map (ChartSite.derivedLimitAt Habiro (labelComplex X) ℓ)

/-! ### Forgetting the generators -/

/-- The functor `(U, V) ↦ U` from pairs to affine étale `X`-schemes. -/
@[expose] def forgetGenerators : Label (etaleRings X) ⥤ (X.obj.AffineEtale)ᵒᵖ :=
  projection (etaleRings X) ⋙ (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse

/-- The affine étale scheme `U` of a pair `(U, V)`. -/
theorem forgetGenerators_obj (ℓ : Label (etaleRings X)) :
    (forgetGenerators X).obj ℓ = op (labelChart ℓ) := by rfl

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56. "the projection forgetting `V` is initial for
limits". -/
instance instInitialForgetGenerators : (forgetGenerators X).Initial :=
  haveI := etale_initial X
  inferInstanceAs (projection (etaleRings X) ⋙
    (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse).Initial

section LabelComparison

-- Construct the comparison on complexes so that it induces a map on derived limits.
-- The chart maps follow the same substitutions as PairedSite.labelToRule, which
-- belongs to a later module depending on this theorem.

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "U₀" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) ModH)
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex ModH

private def csc349_nerve : SmoothZ ⥤ CosimplicialObject ModH :=
  Hab.commonFunctor habiroData ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj U₀

section Stage

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

/-- The index `(V, a, r)` of the site with `r = n + 1`, for a chart with generators `ℓ`. -/
private def csc349_towerAt (a : SimplexCategory) (n : ℕ) : Index R := ⟨⟨ℓ, n.succPNat⟩, a⟩

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-module `𝒟_ℋ(P_V(•), J_V(•))`
of the single generating set of `ℓ`. -/
private def csc349_labelNerve : CosimplicialObject (ModuleCat.{0} Habiro) :=
  (stages habiroData (R.obj ℓ.chart)).obj ℓ.generators ⋙
    forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro)

/-- The residue map `B/G_{n+1} → B/H_n`. The first ring is the one on the site, and the second one
occurs in the factorial completion `𝒟_ℋ = lim_n B/H_n` of equation (I.1.4.2.1). -/
private def csc349_levelResidue (a : SimplexCategory) (n : ℕ) : (csc349_towerAt R ℓ a n).ring →+*
    (csc349_towerAt R ℓ a n).presentation.toAmbient.Bf (csc349_towerAt R ℓ a n).presentation.J ⧸
      (csc349_towerAt R ℓ a n).presentation.fractional.H n :=
  Ideal.Quotient.factor (((csc349_towerAt R ℓ a n).presentation.fractional.G_le_H (n + 1)).trans
    ((csc349_towerAt R ℓ a n).presentation.fractional.HSystem.anti n.le_succ))

/-- The component in `B^a_{V,n+1}` of an element of `lim_r B^a_{V,r}`. -/
private def csc349_levelCoordinate (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) : (csc349_towerAt R ℓ a n).ring :=
  limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (OrderDual.toDual n.succPNat) x

private theorem csc349_levelCoordinate_succ (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    (Index.ringMap (X := csc349_towerAt R ℓ a n) (Y := csc349_towerAt R ℓ a (n + 1))
      ⟨⟨𝟙 ℓ, Nat.succPNat_le_succPNat.mpr n.le_succ⟩, 𝟙 a⟩).hom (csc349_levelCoordinate R ℓ a (n + 1) x) =
      csc349_levelCoordinate R ℓ a n x := by
  let F := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  exact ConcreteCategory.congr_hom (limit.w F
    (homOfLE (Nat.succPNat_le_succPNat.mpr n.le_succ) :
      OrderDual.toDual (n + 1).succPNat ⟶ OrderDual.toDual n.succPNat)) x

private theorem csc349_levelCoordinate_smul (a : SimplexCategory) (n : ℕ) (c : Habiro)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    csc349_levelCoordinate R ℓ a n (c • x) = (csc349_towerAt R ℓ a n).scalar c * csc349_levelCoordinate R ℓ a n x := by
  refine (map_smul (limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj
    (ℓ, a)) (OrderDual.toDual n.succPNat)).hom c x).trans ?_
  exact Algebra.smul_def (A := (csc349_towerAt R ℓ a n).algebra) c _

private theorem csc349_levelResidue_scalar (a : SimplexCategory) (n : ℕ) (c : Habiro) :
    csc349_levelResidue R ℓ a n ((csc349_towerAt R ℓ a n).scalar c) =
      (algebraMap Habiro (csc349_towerAt R ℓ a n).presentation.habiroEnvelope c).val n := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (proj (n + 1) c)
  have h1 : (csc349_towerAt R ℓ a n).scalar c = (csc349_towerAt R ℓ a n).scalarS s :=
    (csc349_towerAt R ℓ a n).scalar_of_proj hs.symm
  have h2 : c.val n = Ideal.Quotient.mk (habiroSystem.level n) s :=
    (proj_apply n c).symm.trans ((proj_compat c n.le_succ).symm.trans
      ((congrArg (Ideal.Quotient.factor (habiroSystem.anti n.le_succ)) hs.symm).trans
        (Ideal.Quotient.factor_mk _ _)))
  refine (congrArg (csc349_levelResidue R ℓ a n) h1).trans ?_
  exact (congrArg (Ideal.quotientMap _ _ _) h2).symm

/-- The map `lim_r B/G_r → lim_n B/H_n` on elements: the component in `B/H_n` is the residue of the
component in `B/G_{n+1}`. -/
private def csc349_stageValue (a : SimplexCategory)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.HSystem.limit :=
  ⟨fun n => csc349_levelResidue R ℓ a n (csc349_levelCoordinate R ℓ a n x),
    TauCeti.mem_ringTowerLimit.mpr fun n => by
      obtain ⟨y, hy⟩ := Index.res_surjective _ (csc349_levelCoordinate R ℓ a (n + 1) x)
      have h1 := (csc349_levelCoordinate_succ R ℓ a n x).symm.trans ((congrArg (Index.ringMap
        (X := csc349_towerAt R ℓ a n) (Y := csc349_towerAt R ℓ a (n + 1)) ⟨⟨𝟙 ℓ, _⟩, 𝟙 a⟩).hom hy.symm).trans
          (Index.ringMap_precision ℓ a (Nat.succPNat_le_succPNat.mpr n.le_succ) y))
      exact (congrArg (((stage (R.obj ℓ.chart) ℓ.generators).blocks
        a.len).fractional.HSystem.step n) (congrArg (csc349_levelResidue R ℓ a (n + 1))
        hy.symm)).trans (congrArg (csc349_levelResidue R ℓ a n) h1).symm⟩

/-- The `ℋ`-linear map `lim_r B^a_{V,r} → 𝒟_ℋ(P_V(a), J_V(a))` given by `csc349_stageValue`. -/
private def csc349_stageComponent (a : SimplexCategory) :
    ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a ⟶ (csc349_labelNerve R ℓ).obj a :=
  ModuleCat.ofHom
    { toFun := csc349_stageValue R ℓ a
      map_add' := fun x y => Subtype.ext (funext fun n =>
        (congrArg (csc349_levelResidue R ℓ a n) (map_add _ x y)).trans (map_add _ _ _))
      map_smul' := fun c x => by
        refine Eq.trans (Subtype.ext (funext fun n => ?_))
          (Algebra.smul_def (A := (csc349_towerAt R ℓ a 0).presentation.habiroEnvelope) c
            (csc349_stageValue R ℓ a x)).symm
        refine (congrArg (csc349_levelResidue R ℓ a n) (csc349_levelCoordinate_smul R ℓ a n c x)).trans
          ((map_mul _ _ _).trans ?_)
        exact congrArg (· * csc349_levelResidue R ℓ a n (csc349_levelCoordinate R ℓ a n x))
          (csc349_levelResidue_scalar R ℓ a n c) }

private theorem csc349_labelMap_id (c : C) (V : generatingSets (R.obj c).obj)
    (h : ∀ x ∈ V.val, (R.map (𝟙 c)).hom.hom x ∈ V.val) (i : Fin V.val.card) :
    labelMap (R.map (𝟙 c)) V V h i = i := by
  have hx : (⟨(R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val, h _ (V.val.equivFin.symm i).2⟩ :
      V.val) = V.val.equivFin.symm i := by
    refine Subtype.ext ?_
    change (R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  exact (congrArg V.val.equivFin hx).trans (V.val.equivFin.apply_symm_apply i)

private theorem csc349_presentationMap_ext {n m : ℕ} {T T' : Type} [CommRing T]
    [Algebra (Polynomial ℤ) T] [CommRing T'] [Algebra (Polynomial ℤ) T'] {D : ToricPresentation n T}
    {E : ToricPresentation m T'} {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private def csc349_towerDegree {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ) :
    csc349_towerAt R ℓ b n ⟶ csc349_towerAt R ℓ a n := ⟨𝟙 _, θ⟩

private theorem csc349_towerDegree_spec {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (y : (csc349_towerAt R ℓ a n).presentation.toAmbient.Bf (csc349_towerAt R ℓ a n).presentation.J) :
    (Index.ringMap (csc349_towerDegree R ℓ θ n)).hom ((csc349_towerAt R ℓ a n).res y) =
      (csc349_towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y) := by
  obtain ⟨g, hg, hr⟩ := Index.ringMap_spec (csc349_towerDegree R ℓ θ n)
  have hl : Index.Hom.labels (csc349_towerDegree R ℓ θ n) =
      ToricPresentation.blockIndex θ.toOrderHom := by
    funext t
    exact congrArg (fun i => finProdFinEquiv (θ.toOrderHom (finProdFinEquiv.symm t).1, i))
      (csc349_labelMap_id R ℓ.chart ℓ.generators _ _)
  have he : g = blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom :=
    csc349_presentationMap_ext ((hg.trans (congrArg (fun l =>
      (MvPolynomial.rename l (R := Polynomial ℤ)).toRingHom) hl)).trans
        (blockPresentationMap_toRingHom _ _).symm)
  exact (hr y).trans (congrArg (fun g => (csc349_towerAt R ℓ b n).res
    (ToricPresentation.fractionalMap g y)) he)

private theorem csc349_levelCoordinate_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    csc349_levelCoordinate R ℓ b n (((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).map θ x) =
      (Index.ringMap (csc349_towerDegree R ℓ θ n)).hom (csc349_levelCoordinate R ℓ a n x) := by
  let F := Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))
  have h1 : lim.map (F.map (X := (ℓ, a)) (Y := (ℓ, b)) (𝟙 ℓ, θ)) ≫
      limit.π (F.obj (ℓ, b)) (OrderDual.toDual n.succPNat) =
      limit.π (F.obj (ℓ, a)) (OrderDual.toDual n.succPNat) ≫
        (ChartSite.levelModules (chartAlgebras R)).map
          (Index.toTowerMap (csc349_towerDegree R ℓ θ n)) :=
    limMap_π _ _
  exact (ConcreteCategory.congr_hom h1 x).trans
    (chartAlgebras_map_apply (csc349_towerDegree R ℓ θ n) (csc349_levelCoordinate R ℓ a n x))

private theorem csc349_stageComponent_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a)
    (y : (csc349_towerAt R ℓ a n).presentation.toAmbient.Bf (csc349_towerAt R ℓ a n).presentation.J)
    (hy : (csc349_towerAt R ℓ a n).res y = csc349_levelCoordinate R ℓ a n x) :
    ((ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
      (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (csc349_stageValue R ℓ a x)).val n) =
      csc349_levelResidue R ℓ b n ((csc349_towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y)) :=
  congrArg (Ideal.quotientMap _ _ _) (congrArg (csc349_levelResidue R ℓ a n) hy.symm)

private theorem csc349_stageValue_map {a b : SimplexCategory} (θ : a ⟶ b)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    csc349_stageValue R ℓ b (((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).map θ x) =
      ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
        (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (csc349_stageValue R ℓ a x) := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨y, hy⟩ := Index.res_surjective _ (csc349_levelCoordinate R ℓ a n x)
  refine Eq.trans ?_ (csc349_stageComponent_map R ℓ θ n x y hy).symm
  exact congrArg (csc349_levelResidue R ℓ b n) ((csc349_levelCoordinate_map R ℓ θ n x).trans
    ((congrArg (Index.ringMap (csc349_towerDegree R ℓ θ n)).hom hy.symm).trans
      (csc349_towerDegree_spec R ℓ θ n y)))

/-- The maps `lim_r B^a_{V,r} → 𝒟_ℋ(P_V(a), J_V(a))` are compatible with the cosimplicial operators.
-/
private def csc349_chartStageMap :
    (ChartSite.completedLevels (chartAlgebras R)).obj ℓ ⟶ csc349_labelNerve R ℓ where
  app := csc349_stageComponent R ℓ
  naturality a b θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact csc349_stageValue_map R ℓ θ x

/-- The map from the cosimplicial module `a ↦ lim_r B^a_{V,r}` of a chart with generators `ℓ` to the
common nerve `E^•(A_V)` of equation (I.1.6.1.2): `csc349_stageComponent` followed by the inclusion of the
generating set into the filtered colimit. -/
private def csc349_chartNerveMap : (ChartSite.completedLevels (chartAlgebras R)).obj ℓ ⟶
    csc349_nerve.obj (R.obj ℓ.chart) :=
  csc349_chartStageMap R ℓ ≫ Functor.whiskerRight
    (colimit.ι (stages habiroData (R.obj ℓ.chart)) ℓ.generators)
    (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))

end Stage

section Values

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')

private def csc349_towerLabel (a : SimplexCategory) (n : ℕ) :
    csc349_towerAt R ℓ' a n ⟶ csc349_towerAt R ℓ a n := ⟨⟨g, le_refl _⟩, 𝟙 a⟩

private theorem csc349_levelCoordinate_label (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    csc349_levelCoordinate R ℓ' a n (((ChartSite.completedLevels (chartAlgebras R)).map g).app a x) =
      (Index.ringMap (csc349_towerLabel R g a n)).hom (csc349_levelCoordinate R ℓ a n x) := by
  let F := Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))
  have h1 : lim.map (F.map (X := (ℓ, a)) (Y := (ℓ', a)) (g, 𝟙 a)) ≫
      limit.π (F.obj (ℓ', a)) (OrderDual.toDual n.succPNat) =
      limit.π (F.obj (ℓ, a)) (OrderDual.toDual n.succPNat) ≫
        (ChartSite.levelModules (chartAlgebras R)).map
          (Index.toTowerMap (csc349_towerLabel R g a n)) :=
    limMap_π _ _
  exact (ConcreteCategory.congr_hom h1 x).trans
    (chartAlgebras_map_apply (csc349_towerLabel R g a n) (csc349_levelCoordinate R ℓ a n x))

private theorem csc349_stageValue_label (a : SimplexCategory)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    csc349_stageValue R ℓ' a (((ChartSite.completedLevels (chartAlgebras R)).map g).app a x) =
      ((stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels).app a).hom
        (csc349_stageValue R ℓ a x) := by
  obtain ⟨p, hp, hl, he⟩ := substitution_app habiroData (stage (R.obj ℓ.chart) ℓ.generators)
    (stage (R.obj ℓ'.chart) ℓ'.generators) _ (labelMap (R.map g.base) ℓ.generators ℓ'.generators
      g.labels) (stage_eval_labelMap (R.map g.base) ℓ.generators ℓ'.generators g.labels) a
  have he' : ((stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels).app a).hom
      (csc349_stageValue R ℓ a x) = ToricPresentation.habiroEnvelopeRingHom p (csc349_stageValue R ℓ a x) :=
    congrArg (fun t : (cech habiroData (stage (R.obj ℓ.chart) ℓ.generators)).obj a ⟶
      (cech habiroData (stage (R.obj ℓ'.chart) ℓ'.generators)).obj a =>
        t.hom (csc349_stageValue R ℓ a x)) he
  refine Eq.trans (Subtype.ext (funext fun n => ?_)) he'.symm
  obtain ⟨y, hy⟩ := Index.res_surjective _ (csc349_levelCoordinate R ℓ a n x)
  obtain ⟨q, hq, hr⟩ := Index.ringMap_spec (csc349_towerLabel R g a n)
  have hqp : q = p := csc349_presentationMap_ext (hq.trans hl.symm)
  have h1 : (ToricPresentation.habiroEnvelopeRingHom p (csc349_stageValue R ℓ a x)).val n =
      csc349_levelResidue R ℓ' a n ((csc349_towerAt R ℓ' a n).res (ToricPresentation.fractionalMap p y)) :=
    congrArg (Ideal.quotientMap _ _ _) (congrArg (csc349_levelResidue R ℓ a n) hy.symm)
  refine Eq.trans ?_ h1.symm
  refine congrArg (csc349_levelResidue R ℓ' a n) ((csc349_levelCoordinate_label R g a n x).trans ?_)
  refine (congrArg (Index.ringMap (csc349_towerLabel R g a n)).hom hy.symm).trans
    ((hr y).trans ?_)
  exact congrArg (fun p => (csc349_towerAt R ℓ' a n).res (ToricPresentation.fractionalMap p y)) hqp

/-- Paper: Complete Theorem I.1.6.3.1, p. 43, and (I.1.6.1.2), p. 42. The maps `csc349_chartNerveMap` are
natural: an arrow `u : U' → U` of charts with `u^*V ⊆ V'` acts by the substitution `X_v ↦ X_{u^*v}`
on both sides. -/
private theorem csc349_chartNerveMap_natural :
    (ChartSite.completedLevels (chartAlgebras R)).map g ≫ csc349_chartNerveMap R ℓ' =
      csc349_chartNerveMap R ℓ ≫ csc349_nerve.map (R.map g.base) := by
  let U := forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro)
  have h1 : (ChartSite.completedLevels (chartAlgebras R)).map g ≫ csc349_chartStageMap R ℓ' =
      csc349_chartStageMap R ℓ ≫ Functor.whiskerRight
        (stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels) U := by
    ext a x
    exact csc349_stageValue_label R g a x
  have h2 := congrArg (fun t => Functor.whiskerRight t U)
    (ι_commonMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (csc349_chartStageMap R ℓ ≫ ·) h2.symm

end Values

-- The inverse is determined at precision r by the H-coordinate at 3r.
-- Surjectivity uses the positive coordinates of the inverse of GHEquiv.
section StageIso

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) (a : SimplexCategory)

private theorem csc349_coord (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) (r : ℕ+) :
    Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
      ((csc349_stageValue R ℓ a x).val (3 * r.val)) =
      limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)) (OrderDual.toDual r) x := by
  let n := 3 * r.val
  have hr : r ≤ n.succPNat := by
    change r.val ≤ 3 * r.val + 1
    omega
  obtain ⟨y, hy⟩ := Index.res_surjective _ (csc349_levelCoordinate R ℓ a n x)
  have h := ConcreteCategory.congr_hom (limit.w ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (homOfLE hr : OrderDual.toDual n.succPNat ⟶ OrderDual.toDual r)) x
  refine Eq.trans ?_ h
  exact (congrArg (fun z => Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
    (csc349_levelResidue R ℓ a n z)) hy.symm).trans
      ((Index.ringMap_precision ℓ a hr y).symm.trans
        (congrArg (Index.ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := csc349_towerAt R ℓ a n)
          ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩).hom hy))

private theorem csc349_stage_surj (z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GSystem.limit) :
    ∃ x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a, csc349_stageValue R ℓ a x = ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GHEquiv z := by
  let T := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget ModH) (limit.isLimit T))
  let B := ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional
  let s : (T ⋙ forget ModH).sections := by
    refine ⟨fun r => z.val (OrderDual.ofDual r).val, ?_⟩
    intro i j f
    have h : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom f
    refine Eq.trans ?_ (B.GSystem.compat z (show (OrderDual.ofDual j).val ≤
      (OrderDual.ofDual i).val from h))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (OrderDual.ofDual i).val)
    exact (congrArg (Index.ringMap (X := ⟨⟨ℓ, OrderDual.ofDual j⟩, a⟩)
      (Y := ⟨⟨ℓ, OrderDual.ofDual i⟩, a⟩) ⟨⟨𝟙 ℓ, h⟩, 𝟙 a⟩).hom hy.symm).trans
        ((Index.ringMap_precision ℓ a h y).trans
          (congrArg (Ideal.Quotient.factor (B.GSystem.anti (show (OrderDual.ofDual j).val ≤ (OrderDual.ofDual i).val from h))) hy))
  refine ⟨e.symm s, Subtype.ext (funext fun n => ?_)⟩
  have h : csc349_levelCoordinate R ℓ a n (e.symm s) = z.val (n+1) :=
    congrArg (fun t => t.val (OrderDual.toDual n.succPNat)) (e.apply_symm_apply s)
  refine (congrArg (csc349_levelResidue R ℓ a n) h).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (n+1))
  have hz := (congrArg (Ideal.Quotient.factor (B.GSystem.anti n.le_succ)) hy).trans
    (B.GSystem.compat z n.le_succ)
  exact (congrArg (csc349_levelResidue R ℓ a n) hy.symm).trans
    (congrArg (Ideal.quotientMap _ (RingHom.id _)
      (B.G_le_H n)) hz)

private theorem csc349_stage_iso : IsIso (csc349_chartStageMap R ℓ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun b => (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    refine Concrete.limit_ext ((Functor.curry.obj (ChartSite.levelModules
      (chartAlgebras R))).obj (ℓ, b)) x y fun r => ?_
    exact (csc349_coord R ℓ b x (OrderDual.ofDual r)).symm.trans
      ((congrArg (fun z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.HSystem.limit => Ideal.Quotient.factor
        (((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.H_three_le_G
          (OrderDual.ofDual r).val) (z.val (3 * (OrderDual.ofDual r).val)))
        (show csc349_stageValue R ℓ b x = csc349_stageValue R ℓ b y from h)).trans
          (csc349_coord R ℓ b y (OrderDual.ofDual r)))
  · intro y
    obtain ⟨z, hz⟩ := ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.GHEquiv.surjective y
    obtain ⟨x, hx⟩ := csc349_stage_surj R ℓ b z
    exact ⟨x, hx.trans hz⟩

end StageIso

-- Enumerating a generating set gives a list without repetitions. Its substitution
-- to the set of values is invertible even before totalization.
section Independence

local notation "S" => Polynomial ℤ
local notation "N" => Scholze.RelNormalization.functor Habiro
local notation "Tot" => ((N) ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
open scoped Classical

private theorem csc349_subst_inverse {n m : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (P : ToricPresentation n T) (Q : ToricPresentation m T)
    (v : Fin n → Fin m) (w : Fin m → Fin n)
    (hv : ∀ i, (AlgHom.id S T) (P.ε (MvPolynomial.X i)) = Q.ε (MvPolynomial.X (v i)))
    (hw : ∀ i, (AlgHom.id S T) (Q.ε (MvPolynomial.X i)) = P.ε (MvPolynomial.X (w i)))
    (h : ∀ i, w (v i) = i) :
    substitution habiroData P Q (AlgHom.id S T) v hv ≫
      substitution habiroData Q P (AlgHom.id S T) w hw = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ?_)
  obtain ⟨f, hf, ef, af⟩ := substitution_app habiroData P Q _ v hv a
  obtain ⟨g, hg, eg, ag⟩ := substitution_app habiroData Q P _ w hw a
  refine (congrArg₂ (· ≫ ·) af ag).trans ?_
  refine (habiroData.map_eq_comp f g _ hf hg (id_mem_J (P.blocks a.len)) ?_).symm.trans
    (habiroData.map_id _)
  apply csc349_presentationMap_ext
  refine RingHom.ext fun x => ?_
  have hc : (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  rw [hc, ef, eg]
  let u : Fin ((a.len+1)*n) → Fin ((a.len+1)*m) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)
  let u' : Fin ((a.len+1)*m) → Fin ((a.len+1)*n) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, w (finProdFinEquiv.symm t).2)
  have he : u' ∘ u = id := by
    funext t
    simp only [Function.comp_apply, u, u', Equiv.symm_apply_apply, h, Prod.mk.eta,
      Equiv.apply_symm_apply, id_eq]
  change TauCeti.PreLambdaHom.id _ x = MvPolynomial.rename u' (MvPolynomial.rename u x)
  rw [TauCeti.PreLambdaHom.coe_id, id_eq, MvPolynomial.rename_rename, he, MvPolynomial.rename_id_apply]

private theorem csc349_subst_iso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (hi : Function.Injective V) :
    IsIso (listToValues A V hV) := by
  let W := listValues A V hV
  let v := listValueIndex A V hV
  have val (i : Fin n) : (W.val.equivFin.symm (v i)).val = V i :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)
  have bij : Function.Bijective v := by
    refine ⟨fun i j e => hi ((val i).symm.trans
      ((congrArg (fun k => (W.val.equivFin.symm k).val) e).trans (val j))), fun j => ?_⟩
    have hj : (W.val.equivFin.symm j).val ∈ Finset.univ.image V := by
      rw [← listValues_val A V hV]
      exact (W.val.equivFin.symm j).property
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp hj
    exact ⟨i, W.val.equivFin.symm.injective (Subtype.ext ((val i).trans he))⟩
  let e := Equiv.ofBijective v bij
  let P := listPresentation A V hV
  let Q := stage A W
  have hv := listValueIndex_eval A V hV
  have hw (j) : (AlgHom.id S _) (Q.ε (MvPolynomial.X j)) = P.ε (MvPolynomial.X (e.symm j)) :=
    (congrArg (fun k => Q.ε (MvPolynomial.X k)) (e.apply_symm_apply j).symm).trans
      (hv (e.symm j)).symm
  exact ⟨substitution habiroData Q P (AlgHom.id S _) e.symm hw,
    csc349_subst_inverse P Q v e.symm hv hw e.symm_apply_apply,
    csc349_subst_inverse Q P e.symm v hw hv e.apply_symm_apply⟩

private theorem csc349_stage_independent (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀) ≫
      cyclotomicCompletionUnit.app ((Tot).obj (cosimplicialModule habiroData A)) ≫
      cyclotomicCompletionFunctor.map (normalizedCommonInclusion A)) := by
  let V : Fin W.val.card → A.obj := fun i => (W.val.equivFin.symm i).val
  have hr : Set.range V = (W.val : Set A.obj) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (W.val.equivFin.symm i).property,
      fun hx => ⟨W.val.equivFin ⟨x, hx⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩⟩
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := by rw [hr]; exact W.property
  have he : listValues A V hV = W := by
    refine Subtype.ext ?_
    rw [listValues_val]
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr])
  have hi := csc349_subst_iso A V hV (Subtype.val_injective.comp W.val.equivFin.symm.injective)
  have h := isIso_listToHabiro A V hV
  rw [listToHabiro, Functor.whiskerRight_comp, Functor.map_comp] at h
  have hi' : IsIso ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀)) :=
    (Tot).map_isIso _
  have h' := (isIso_comp_left_iff ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀))
    (_ ≫ _)).mp ((congrArg IsIso (Category.assoc _ _ _)).mp h)
  rw [← he]
  exact h'

end Independence

private theorem csc349_extend {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

section Normalization

open Scholze.RelNormalization

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

private def csc349_normalizedIncl (M : CosimplicialObject ModH) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ⟶ M.obj (.mk a) :=
  ModuleCat.ofHom (Submodule.subtype (ChartSite.cosimplicialNormSubmodule M a))

private def csc349_term (M : CosimplicialObject ModH) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ≅ (complex M).X a := by
  cases a <;> exact Iso.refl _

private theorem csc349_term_spec (M : CosimplicialObject ModH) (a : ℕ) :
    (csc349_term M a).hom ≫ (inclusion M).f a = csc349_normalizedIncl M a := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (inclusion_apply M a ((csc349_term M a).hom x)).trans ?_
  cases a <;> rfl

private theorem csc349_norm_d (a : ℕ) :
    ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫
      csc349_normalizedIncl _ (a + 1) =
    csc349_normalizedIncl _ a ≫
      ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) := by
  have h1 : ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫ csc349_normalizedIncl _ (a + 1) = csc349_normalizedIncl _ a ≫
        ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    unfold ChartSite.normalizedCochains
    dsimp only [CochainComplex.of]
    rw [CochainComplex.of_d]
    rfl
  have h2 : ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) =
      ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    refine (CochainComplex.of_d _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD
      ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)) a).trans (ModuleCat.hom_ext ?_)
    simp only [ChartSite.cosimplicialCofaceSum, AlgebraicTopology.AlternatingCofaceMapComplex.objD,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul, CosimplicialObject.δ, ModuleCat.hom_ofHom]
  exact h1.trans (congrArg (csc349_normalizedIncl _ a ≫ ·) h2.symm)

private theorem csc349_norm_iso :
    let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
    let K := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
    ∃ k : ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ≅
        (complex M).extend upNat, ∀ a : ℕ,
      k.hom.f a ≫ ((complex M).extendXIso upNat (i := a) rfl).hom =
        (K.extendXIso upNat (i := a) rfl).hom.app ℓ ≫ (csc349_term M a).hom := by
  intro M K
  refine csc349_extend ((evaluation _ ModH).obj ℓ) K (complex M) (csc349_term M) ?_
  intro a
  have hm : Mono ((inclusion M).f (a+1)) := (ModuleCat.mono_iff_injective _).mpr
    (fun x y e => Subtype.ext ((inclusion_apply M _ x).symm.trans (e.trans (inclusion_apply M _ y))))
  apply (cancel_mono ((inclusion M).f (a+1))).mp
  erw [Category.assoc, Category.assoc, ← (inclusion M).comm, ← Category.assoc,
    csc349_term_spec, csc349_term_spec]
  exact (csc349_norm_d R ℓ a).symm

private def csc349_chartCochainMap :
    ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ⟶
      ((AltH).obj (csc349_nerve.obj (R.obj ℓ.chart))).extend upNat :=
  (csc349_norm_iso R ℓ).choose.hom ≫ HomologicalComplex.extendMap
    (Scholze.RelNormalization.map (csc349_chartNerveMap R ℓ) ≫
      inclusion (csc349_nerve.obj (R.obj ℓ.chart))) upNat

private theorem csc349_chartCochainMap_f (a : ℕ) :
    (csc349_chartCochainMap R ℓ).f a ≫
        (((AltH).obj (csc349_nerve.obj (R.obj ℓ.chart))).extendXIso upNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
        upNat (i := a) rfl).hom.app ℓ ≫ csc349_normalizedIncl _ a ≫ (csc349_chartNerveMap R ℓ).app (.mk a) := by
  let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
  have h := (csc349_norm_iso R ℓ).choose_spec a
  erw [csc349_chartCochainMap, map_inclusion, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ upNat (i := a) (i' := (a : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, HomologicalComplex.comp_f]
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (csc349_term M a).hom,
    csc349_term_spec]
  rfl

end Normalization

section Values

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')

private theorem csc349_cochain_natural_f (a : ℕ) :
    ((ChartSite.cechDiagram (chartAlgebras R)).obj.X a).map g ≫ (csc349_chartCochainMap R ℓ').f a =
      (csc349_chartCochainMap R ℓ).f a ≫ (HomologicalComplex.extendMap
        ((AltH).map (csc349_nerve.map (R.map g.base))) upNat).f a := by
  let N := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
  let e (A : SmoothZ) := ((AltH).obj (csc349_nerve.obj A)).extendXIso upNat (i := a) rfl
  have h1 := HomologicalComplex.extendMap_f ((AltH).map (csc349_nerve.map (R.map g.base))) upNat
    (i := a) (i' := (a : ℤ)) rfl
  have h2 := congrArg (fun t => t.app (.mk a)) (csc349_chartNerveMap_natural R g)
  have h3 : (N.X a).map g ≫ csc349_normalizedIncl _ a = csc349_normalizedIncl _ a ≫
      ((ChartSite.completedLevels (chartAlgebras R)).map g).app (.mk a) := by rfl
  have h4 := (N.extendXIso upNat (i := a) rfl).hom.naturality g
  refine (cancel_mono (e (R.obj ℓ'.chart)).hom).mp ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (csc349_chartCochainMap_f R ℓ' a)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))))).trans ?_)
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t ≫ _) h1).trans ?_))
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (csc349_chartCochainMap_f R ℓ a)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

private theorem csc349_cochain_natural :
    (ChartSite.cechDiagram (chartAlgebras R)).obj.asFunctor.map g ≫ csc349_chartCochainMap R ℓ' =
      csc349_chartCochainMap R ℓ ≫ HomologicalComplex.extendMap
        ((AltH).map (csc349_nerve.map (R.map g.base))) upNat := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    exact csc349_cochain_natural_f R g a
  · have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
        (chartAlgebras R))).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ℓ).eq_of_src _ _

private def csc349_unitMap :
    totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⟶
      habiroCohomologyComplex :=
  Functor.whiskerLeft (totalComplexFunctor habiroData ⋙
    ComplexShape.embeddingUpNat.extendFunctor ModH) cyclotomicCompletionComplexUnit

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56 ("the natural map `C_V(A_U) → C_ℋ(A_U)`"). The
natural map from the complexes `C_V(A_U) = Tot(a ↦ lim_r B^a_{U,V,r})` over the pairs `(U, V)` to
the affine rule `C_ℋ(A_U)`: `csc349_chartCochainMap` followed by the completion of the cochains of
`E^•(A_U)`. -/
private def csc349_labelToRule : (ChartSite.cechDiagram (chartAlgebras R)).obj.asFunctor ⟶
    projection R ⋙ R ⋙ habiroCohomologyComplex where
  app ℓ := csc349_chartCochainMap R ℓ ≫ csc349_unitMap.app (R.obj ℓ.chart)
  naturality ℓ ℓ' g := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (csc349_cochain_natural R g)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (csc349_chartCochainMap R ℓ ≫ ·) (csc349_unitMap.naturality (R.map g.base))

end Values

section LabelIso

local notation "Tot" => (Scholze.RelNormalization.functor Habiro ⋙
  ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)

private theorem csc349_strict (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀) ≫
      normalizedCommonInclusion A ≫ DerivedCategory.Q.map (csc349_unitMap.app A)) := by
  obtain ⟨e, he⟩ := cyclotomicCompletionComplex_comparison.exists
  let K := ((totalComplexFunctor habiroData).obj A).extend upNat
  have hu : cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A) ≫ e.hom.app K =
      DerivedCategory.Q.map (csc349_unitMap.app A) := congr_app he K
  have h := csc349_stage_independent A W
  erw [← normalizedCommonInclusion_unit A] at h
  erw [← hu, ← Category.assoc (normalizedCommonInclusion A), ← Category.assoc]
  exact IsIso.comp_isIso' h (inferInstanceAs (IsIso (e.hom.app K)))

private theorem csc349_label_iso {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso (DerivedCategory.Q.map ((csc349_labelToRule R).app ℓ)) := by
  let A := R.obj ℓ.chart
  let k := (csc349_norm_iso R ℓ).choose
  let t := csc349_chartStageMap R ℓ
  let u := Functor.whiskerRight (colimit.ι (stages habiroData A) ℓ.generators) U₀
  let i := Scholze.RelNormalization.inclusion (cosimplicialModule habiroData A)
  have ht : IsIso t := csc349_stage_iso R ℓ
  have hh : IsIso (DerivedCategory.Q.map k.hom ≫ (Tot).map t ≫ (Tot).map u ≫
      (Qℕ).map i ≫ DerivedCategory.Q.map (csc349_unitMap.app A)) :=
    IsIso.comp_isIso' (DerivedCategory.Q.map_isIso k.hom)
      (IsIso.comp_isIso' ((Tot).map_isIso t) (csc349_strict A ℓ.generators))
  have he : (csc349_labelToRule R).app ℓ =
      (k.hom ≫ ((upNat).extendFunctor ModH).map
        ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i)) ≫
          csc349_unitMap.app A := by rfl
  erw [he, DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Qℕ).map
      ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i)) ≫
      DerivedCategory.Q.map (csc349_unitMap.app A)) from this
  erw [Functor.map_comp (Qℕ)]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Tot).map (t ≫ u) ≫ (Qℕ).map i) ≫
      DerivedCategory.Q.map (csc349_unitMap.app A)) from this
  erw [Functor.map_comp (Tot), Category.assoc, Category.assoc, Category.assoc]
  exact hh

end LabelIso

section Diagrams

local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ

variable {C : Type} [SmallCategory C]

/-- A diagram of complexes of `ℋ`-modules as a complex of diagrams. -/
private def csc349_diagramComplex (G : C ⥤ Cx) : CochainComplex (C ⥤ ModuleCat.{0} Habiro) ℤ where
  X n := G ⋙ HomologicalComplex.eval _ _ n
  d i j := { app := fun c => (G.obj c).d i j, naturality := fun _ _ g => (G.map g).comm i j }
  shape i j hij := NatTrans.ext (funext fun c => (G.obj c).shape i j hij)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun c => (G.obj c).d_comp_d i j k)

/-- A map of diagrams of complexes as a map of complexes of diagrams. -/
private def csc349_toDiagramComplex {K : CochainComplex (C ⥤ ModuleCat.{0} Habiro) ℤ} {G : C ⥤ Cx}
    (α : K.asFunctor ⟶ G) : K ⟶ csc349_diagramComplex G where
  f n := { app := fun c => (α.app c).f n
           naturality := fun _ _ g => congrArg (fun t => t.f n) (α.naturality g) }
  comm' i j _ := NatTrans.ext (funext fun c => (α.app c).comm i j)

/-- The limit of a diagram of complexes maps to the complex of the limits in each degree. -/
private def csc349_limitToLim (G : C ⥤ Cx) : limit G ⟶
    ((lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).mapHomologicalComplex (.up ℤ)).obj
      (csc349_diagramComplex G) where
  f n := limit.post G (HomologicalComplex.eval _ _ n)
  comm' i j _ := by
    refine limit.hom_ext fun c => ?_
    have h1 : limit.post G (HomologicalComplex.eval _ _ i) ≫ lim.map ((csc349_diagramComplex G).d i j) ≫
        limit.π (G ⋙ HomologicalComplex.eval _ _ j) c =
        (limit.π G c).f i ≫ (G.obj c).d i j :=
      (congrArg (_ ≫ ·) (limMap_π _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (G.obj c).d i j) (limit.post_π G (HomologicalComplex.eval _ _ i) c)))
    have h2 : (limit G).d i j ≫ limit.post G (HomologicalComplex.eval _ _ j) ≫
        limit.π (G ⋙ HomologicalComplex.eval _ _ j) c = (limit G).d i j ≫ (limit.π G c).f j :=
      congrArg (_ ≫ ·) (limit.post_π G (HomologicalComplex.eval _ _ j) c)
    exact (Category.assoc _ _ _).trans (h1.trans (((limit.π G c).comm i j).trans
      (h2.symm.trans (Category.assoc _ _ _).symm)))

/-- A diagram of complexes which is uniformly bounded below, as a bounded below complex of
diagrams. -/
private def csc349_diagramPlus (G : C ⥤ Cx) (hG : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n)) :
    CochainComplex.Plus (C ⥤ ModuleCat.{0} Habiro) :=
  ⟨csc349_diagramComplex G, by
    obtain ⟨m, hm⟩ := hG
    exact ⟨m, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (Functor.isZero_iff _).mpr fun c => hm n hn c⟩⟩

/-- The map from the limit to the derived limit, for a uniformly bounded below diagram. -/
private def csc349_limitToDerivedLimit (G : C ⥤ Cx)
    (hG : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n)) : DerivedCategory.Q.obj (limit G) ⟶
    DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit Habiro C).obj
      (DerivedCategory.Plus.Q.obj (csc349_diagramPlus G hG))) :=
  DerivedCategory.Q.map (csc349_limitToLim G) ≫ DerivedCategory.Plus.ι.map
    ((lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).rightDerivedFunctorPlusUnit.app (csc349_diagramPlus G hG))

end Diagrams

section

private theorem csc349_filtered_lan {I J : Type} [SmallCategory I] [SmallCategory J] (b : I ⥤ J)
    (hb : ∀ j, IsFiltered (CostructuredArrow b j)) :
    (b.lan : (I ⥤ ModuleCat.{0} Habiro) ⥤ (J ⥤ ModuleCat.{0} Habiro)).PreservesMonomorphisms := by
  let L : (I ⥤ ModuleCat.{0} Habiro) ⥤ (J ⥤ ModuleCat.{0} Habiro) := b.lan
  have : PreservesFiniteLimits L := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro K _ _
    apply preservesLimitsOfShape_of_evaluation L K
    intro j
    have := hb j
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim (ModuleCat.{0} Habiro) b j).symm
  exact inferInstanceAs L.PreservesMonomorphisms

private theorem csc349_limit_unit {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [EnoughInjectives A] (T : A ⥤ B) [T.Additive] (K : CochainComplex.Plus A)
    (hK : ∀ n, Injective (K.obj.X n)) : IsIso (T.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨m, hm⟩ := K.property
  let L : CochainComplex (InjectiveObject A) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective A) K.obj hK
  have hL : L.IsStrictlyGE m :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L (InjectiveObject.ι A) m).mp hm
  let J : CochainComplex.Plus (InjectiveObject A) := ⟨L, m, hL⟩
  exact inferInstanceAs (IsIso (T.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι A).mapCochainComplexPlus.obj J)))

private theorem csc349_limitToLim_iso {C : Type} [SmallCategory C]
    (G : C ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ) : IsIso (csc349_limitToLim G) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  exact inferInstanceAs
    (IsIso (limit.post G (HomologicalComplex.eval (ModuleCat.{0} Habiro) (.up ℤ) n)))

end

-- Compare the maps to each index before passing to the unbounded derived category.
section Projections
variable {C : Type} [SmallCategory C]
local notation "Cx" => CochainComplex ModH ℤ

private theorem csc349_natural {K L : CochainComplex.Plus (C ⥤ ModH)} (f : K ⟶ L) (c : C) :
    ChartSite.derivedLimitAt Habiro K c ≫
      DerivedCategory.Plus.Q.map ((ChartSite.complexAt Habiro c).map f) =
      (ChartSite.derivedLimit Habiro C).map (DerivedCategory.Plus.Q.map f) ≫
        ChartSite.derivedLimitAt Habiro L c := by
  erw [ChartSite.derivedLimitAt_def, ChartSite.derivedLimitAt_def, Category.assoc,
    ← Category.assoc ((ChartSite.derivedLimit Habiro C).map _)]
  refine Eq.trans ?_ (congrArg (· ≫ (ChartSite.derivedEvaluationIso Habiro L c).inv)
    ((NatTrans.rightDerivedFunctorPlus (ChartSite.limProjection Habiro c)).naturality
      (DerivedCategory.Plus.Q.map f))).symm
  erw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  apply (Iso.inv_comp_eq (ChartSite.derivedEvaluationIso Habiro K c)).mpr
  erw [← Category.assoc]
  exact (Iso.eq_comp_inv (ChartSite.derivedEvaluationIso Habiro L c)).mpr
    (((evaluation C ModH).obj c).rightDerivedFunctorPlusUnit.naturality f)

private theorem csc349_proj (G : C ⥤ Cx) (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (c : C) :
    csc349_limitToDerivedLimit G hb ≫ DerivedCategory.Plus.ι.map
      (ChartSite.derivedLimitAt Habiro (csc349_diagramPlus G hb) c) =
        DerivedCategory.Q.map (limit.π G c) := by
  erw [csc349_limitToDerivedLimit, Category.assoc, ← Functor.map_comp, ChartSite.derivedLimitAt_unit]
  let u := ((NatTrans.mapCochainComplexPlus (ChartSite.limProjection Habiro c)).app
    (csc349_diagramPlus G hb)).hom
  have hu : csc349_limitToLim G ≫ u = limit.π G c :=
    HomologicalComplex.hom_ext _ _ fun n => limit.post_π G (HomologicalComplex.eval _ _ n) c
  exact (DerivedCategory.Q.map_comp (csc349_limitToLim G) u).symm.trans
    (congrArg DerivedCategory.Q.map hu)

private theorem csc349_compare (K : CochainComplex.Plus (C ⥤ ModH)) (G : C ⥤ Cx)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (hi : ∀ n, Injective ((csc349_diagramPlus G hb).obj.X n))
    (α : K.obj.asFunctor ⟶ G) (hα : ∀ c, IsIso (DerivedCategory.Q.map (α.app c))) :
    ∃ e : DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit Habiro C).obj
      (DerivedCategory.Plus.Q.obj K)) ≅ DerivedCategory.Q.obj (limit G), ∀ c,
      DerivedCategory.Plus.ι.map (ChartSite.derivedLimitAt Habiro K c) ≫
        DerivedCategory.Q.map (α.app c) = e.hom ≫ DerivedCategory.Q.map (limit.π G c) := by
  let L := csc349_diagramPlus G hb
  let f : K ⟶ L := ObjectProperty.homMk (csc349_toDiagramComplex α)
  have hq : QuasiIso f.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (α.app c)).mp (hα c)
  have h : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hq
  have ht : IsIso (csc349_limitToDerivedLimit G hb) := by
    have hlim := csc349_limitToLim_iso G
    have hunit := csc349_limit_unit (lim : (C ⥤ ModH) ⥤ _) L hi
    rw [csc349_limitToDerivedLimit]
    exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _ hlim)
      (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.ι _ hunit)
  let j := asIso (csc349_limitToDerivedLimit G hb)
  refine ⟨DerivedCategory.Plus.ι.mapIso ((ChartSite.derivedLimit Habiro C).mapIso
    (asIso (DerivedCategory.Plus.Q.map f))) ≪≫ j.symm, fun c => ?_⟩
  have hn := congrArg DerivedCategory.Plus.ι.map (csc349_natural f c)
  rw [Functor.map_comp, Functor.map_comp] at hn
  refine hn.trans ?_
  have hp : j.inv ≫ DerivedCategory.Q.map (limit.π G c) =
      DerivedCategory.Plus.ι.map (ChartSite.derivedLimitAt Habiro L c) :=
    (Iso.inv_comp_eq j).mpr (csc349_proj G hb c).symm
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hp]
  rfl

end Projections

/-- Filtered comma categories make restriction preserve injective diagrams. -/
private theorem csc349_injective (M : HyperModel ⊥ (chartRule X)) (n : ℤ) :
    Injective ((csc349_diagramComplex (forgetGenerators X ⋙ M.val)).X n) := by
  let p := projection (etaleRings X)
  let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  have hp := csc349_filtered_lan p (Masullo.ADII.Site.ChartLabels.filtered (etaleRings X))
  exact (p.lanAdjunction ModH).map_injective _
    ((e.symm.toAdjunction.whiskerLeft ModH).map_injective _
      ((sheafificationAdjunction (⊥ : GrothendieckTopology X.obj.AffineEtale) ModH).map_injective _
        (M.injective n)))

private theorem csc349_unit (M : HyperModel ⊥ (chartRule X)) (U : X.obj.AffineEtaleᵒᵖ) :
    IsIso (DerivedCategory.Q.map (M.unit.app U)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (M.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

end LabelComparison

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56. "the natural map `C_V(A_U) → C_ℋ(A_U)` is an
equivalence", and "the projection forgetting `V` is initial for limits". There are isomorphisms
`κ : C_V(A_U) ≅ C_ℋ(A_U)` in the derived category of `ℋ`-modules, natural in the pair `(U, V)`, and an
isomorphism `e` of `R lim_{(U,V)} C_V(A_U)` with `R lim_{U → X} C_ℋ(A_U)`. Under `κ` and `e` the
projection to the value at `(U, V)` is the projection to the value at `U`.

The derived limit over `U` is computed by an injective model `M` of the affine rule `U ↦ C_ℋ(A_U)` as a
diagram on the affine étale charts, as in §I.2.3.1.

Forward proof: Theorem I.1.6.3.1 for `κ`, and `etale_initial` for the passage to the limit over `U`. -/
theorem labels_iso_affineRule (M : HyperModel ⊥ (chartRule X)) :
    ∃ (κ : labelFunctor X ≅ forgetGenerators X ⋙ chartRule X ⋙ DerivedCategory.Q)
      (e : DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit Habiro (Label (etaleRings X))).obj
        (DerivedCategory.Plus.Q.obj (labelComplex X))) ≅ M.sections),
      ∀ ℓ : Label (etaleRings X),
        labelProjection X ℓ ≫ κ.hom.app ℓ ≫
            DerivedCategory.Q.map (M.unit.app (op (labelChart ℓ))) =
          e.hom ≫ DerivedCategory.Q.map (limit.π M.val (op (labelChart ℓ))) := by
  let p := forgetGenerators X
  let k : (labelComplex X).obj.asFunctor ⟶ p ⋙ chartRule X := csc349_labelToRule (etaleRings X)
  have hk (ℓ) : IsIso (DerivedCategory.Q.map (k.app ℓ)) := csc349_label_iso (etaleRings X) ℓ
  let κ : labelFunctor X ≅ p ⋙ chartRule X ⋙ DerivedCategory.Q :=
    @asIso _ _ _ _ (Functor.whiskerRight k DerivedCategory.Q)
      ((NatTrans.isIso_iff_isIso_app _).mpr hk)
  let α := k ≫ Functor.whiskerLeft p M.unit
  have hα (ℓ) : IsIso (DerivedCategory.Q.map (α.app ℓ)) := by
    rw [NatTrans.comp_app, Functor.map_comp]
    exact IsIso.comp_isIso' (hk ℓ) (csc349_unit X M (p.obj ℓ))
  have hb : ∃ m : ℤ, ∀ n < m, ∀ ℓ, IsZero (((p ⋙ M.val).obj ℓ).X n) :=
    M.bounded.imp fun _ hm n hn ℓ => hm n hn (p.obj ℓ)
  obtain ⟨e, he⟩ := csc349_compare (labelComplex X) (p ⋙ M.val) hb (csc349_injective X M) α hα
  have hpre : IsIso (limit.pre M.val p) := Functor.Initial.limit_pre_isIso p
  let j := DerivedCategory.Q.mapIso (asIso (limit.pre M.val p))
  refine ⟨κ, e ≪≫ j.symm, fun ℓ => ?_⟩
  have hj : j.inv ≫ DerivedCategory.Q.map (limit.π M.val (p.obj ℓ)) =
      DerivedCategory.Q.map (limit.π (p ⋙ M.val) ℓ) := by
    apply (Iso.inv_comp_eq j).mpr
    exact ((DerivedCategory.Q.map_comp _ _).symm.trans
      (congrArg DerivedCategory.Q.map (limit.pre_π M.val p ℓ))).symm
  refine (congrArg (labelProjection X ℓ ≫ ·)
    (DerivedCategory.Q.map_comp (k.app ℓ) (M.unit.app (p.obj ℓ))).symm).trans ?_
  exact (he ℓ).trans ((congrArg (e.hom ≫ ·) hj.symm).trans (Category.assoc _ _ _).symm)

/-! ### The two equivalences -/

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, equation (I.2.1.2.1), first line:
`RΓ(Cris_q(X), O_{q,X}) ≃ R lim_{U → X} C_ℋ(A_U)`, in the derived category of `ℋ`-modules. "The first
limit is taken in the direction of restriction over all affine schemes étale over `X`." It is computed
by an injective model `M` of the affine rule `U ↦ C_ℋ(A_U)`. The isomorphism is the composite of those
of `cohomology_iso_labels` and `labels_iso_affineRule`, which record its values on the charts. The
natural multiplicative form of the comparison is `comparison_natural_mul` in `Comparison.lean`. -/
theorem cohomology_iso_affineRule (M : HyperModel ⊥ (chartRule X)) :
    Nonempty (DerivedCategory.Plus.ι.obj (cohomology X) ≅ M.sections) := by
  obtain ⟨-, e, -⟩ := cohomology_iso_labels X
  obtain ⟨-, e', -⟩ := labels_iso_affineRule X M
  exact ⟨DerivedCategory.Plus.ι.mapIso e ≪≫ e'⟩

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3). The first of the three values of the affine
rule is the cohomology of the structure sheaf on the `q`-crystalline site, as an object of the derived
category of `ℋ`-modules. -/
theorem threeValues_site_iso (T : ThreeValues X) :
    Nonempty (T.site.sections ≅ DerivedCategory.Plus.ι.obj (cohomology X)) :=
  (cohomology_iso_affineRule X T.site).map Iso.symm

section Affine

/-- For the trivial topology the unit of a model is a quasi-isomorphism at every chart. -/
private theorem qsite_unit_isIso {C : Type*} [Category* C] {F : Cᵒᵖ ⥤ CochainComplex ModH ℤ}
    (M : HyperModel ⊥ F) (c : Cᵒᵖ) : IsIso (DerivedCategory.Q.map (M.unit.app c)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hs (P : Cᵒᵖ ⥤ ModH) : Presheaf.IsSheaf ⊥ P := Presheaf.isSheaf_bot P
  have hW := M.isLocal n
  obtain ⟨g, hg⟩ := (hW _ (hs _)).2 (𝟙 (homologyPresheaf F n))
  have hg' : g ≫ Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor _ _ n) =
      𝟙 (homologyPresheaf M.val n) := by
    refine (hW _ (hs _)).1 ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨g.app c, congrArg (fun t => t.app c) hg, congrArg (fun t => t.app c) hg'⟩

private theorem qsite_affineEtale_hom_ext {T : Scheme.{0}} {V U : T.AffineEtale} (hU : IsIso U.hom)
    (m m' : V ⟶ U) : m = m' := by
  have h : Spec.map m.left.unop = Spec.map m'.left.unop :=
    (cancel_mono U.hom).1 ((ChartSite.EtaleChart.affineEtale_w m).trans
      (ChartSite.EtaleChart.affineEtale_w m').symm)
  exact MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj (Spec.map_injective h))

/-- An affine étale `T`-scheme isomorphic to `T` is final. -/
private theorem qsite_isTerminal {T : Scheme.{0}} (U : T.AffineEtale) (hU : IsIso U.hom) :
    Nonempty (IsTerminal U) := by
  have h (V : T.AffineEtale) : Nonempty (V ⟶ U) := by
    refine ⟨MorphismProperty.CostructuredArrow.homMk (Spec.preimage (V.hom ≫ inv U.hom)).op
      trivial ?_⟩
    refine (congrArg (· ≫ U.hom) (Spec.map_preimage (V.hom ≫ inv U.hom))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (V.hom ≫ ·) (IsIso.inv_hom_id U.hom)).trans
      (Category.comp_id _))
  exact ⟨IsTerminal.ofUniqueHom (fun V => (h V).some)
    (fun V m => qsite_affineEtale_hom_ext hU m _)⟩

variable {X}

/-- If `X` is affine, the value at `U = X` of the affine rule is its derived limit: "for `X` affine,
the identity of `X` is initial in the remaining category" (p. 56). -/
private theorem qsite_projection_isIso (M : HyperModel ⊥ (chartRule X)) (U : X.obj.AffineEtale)
    (hU : IsIso U.hom) : IsIso (DerivedCategory.Q.map (limit.π M.val (op U))) := by
  obtain ⟨hT⟩ := qsite_isTerminal U hU
  have h1 : IsIso (limit.π M.val (op U)) := isIso_π_of_isInitial (initialOpOfTerminal hT) M.val
  exact DerivedCategory.Q.map_isIso _

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56. "The second follows since, for `X` affine, the
identity of `X` is initial in the remaining category": if `U → X` is an isomorphism, the derived limit
over the pairs is its value `C_V(A_U)` at `(U, V)`. -/
theorem labelProjection_isIso (ℓ : Label (etaleRings X)) (h : IsIso (labelChart ℓ).hom) :
    IsIso (labelProjection X ℓ) := by
  obtain ⟨T⟩ := exists_threeValues X
  obtain ⟨κ, e, hκ⟩ := labels_iso_affineRule X T.site
  have h1 := qsite_unit_isIso T.site (op (labelChart ℓ))
  have h2 := qsite_projection_isIso T.site (labelChart ℓ) h
  have h3 : IsIso (κ.hom.app ℓ ≫ DerivedCategory.Q.map (T.site.unit.app (op (labelChart ℓ)))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h1
  have h4 : IsIso (e.hom ≫ DerivedCategory.Q.map (limit.π T.site.val (op (labelChart ℓ)))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h2
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h3 ((congrArg IsIso (hκ ℓ)).mpr h4)

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, equation (I.2.1.2.1), second line:
`RΓ(Cris_q(Spec(A)), O_{q,Spec(A)}) ≃ C_ℋ(A)` in the derived category of `ℋ`-modules, for `A` smooth
over `ℤ`. Here `X` is any scheme with an isomorphism `X ≅ Spec(A)`. -/
theorem cohomology_affine (A : SmoothZ) (e : X.obj ≅ Spec A.obj) :
    Nonempty (DerivedCategory.Plus.ι.obj (cohomology X) ≅
      DerivedCategory.Q.obj (habiroCohomologyComplex.obj A)) := by
  obtain ⟨T⟩ := exists_threeValues X
  obtain ⟨i⟩ := cohomology_iso_affineRule X T.site
  let U : X.obj.AffineEtale := Scheme.AffineEtale.mk e.inv
  have h1 := qsite_unit_isIso T.site (op U)
  have h2 := qsite_projection_isIso T.site U (inferInstanceAs (IsIso e.inv))
  exact ⟨i ≪≫ @asIso _ _ _ _ _ h2 ≪≫ (@asIso _ _ _ _ _ h1).symm⟩

end Affine

end Masullo.Complete.CrystallineSite
