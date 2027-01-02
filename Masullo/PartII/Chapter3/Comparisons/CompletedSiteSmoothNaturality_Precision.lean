module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStrings
public import Masullo.PartII.Chapter3.Relative.SmoothSiteEtalePullback

/-!
# The precision comparison and the strings on all smooth tests

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Lemma II.2.1.2.1, p. 159. The diagram of the
rings `B^a_{V,r}` makes sense on every category `C` with a functor to the presentations of smooth
`A₀`-algebras. The two cases we need are the presentations `(U, V)` of the small étale site of `X`
and the smooth tests `(U → X, V)`, where `U → X` is any map from a smooth affine `A₀`-scheme.

For such a diagram we have the explicit comparison `precisionComparison` and cochains on strings.
Both commute with restriction along an arbitrary functor `C' ⥤ C` over the presentations. In
particular they commute with composition `(U → Y, V) ↦ (U → Y → X, V)` for an arbitrary map
`g : Y ⟶ X` of smooth `A₀`-schemes. No pullback before completion on `C_A^fac` is used.
On the affine étale charts of `X` the map to cochains on strings is `siteStringsArrow`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements StringCobar PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

universe u

/-- The product of an essentially small category with the simplex category is essentially small. -/
theorem essentiallySmall_degrees (C : Type (u + 1)) [Category.{u} C] [EssentiallySmall.{u} C] :
    EssentiallySmall.{u} (C × SimplexCategory) := by
  let e := equivSmallModel.{u} C
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} C × ℕ) : C × SimplexCategory := (e.inverse.obj x.1, .mk x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (C × SimplexCategory)).obj y
  refine ⟨(e.functor.obj i.1, i.2.len), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

/-- Restricting a diagram in two variables along `w` in the first variable commutes with currying.
Every component is an identity. -/
@[expose] def curryReindex {L L' P E : Type*} [Category* L] [Category* L'] [Category* P]
    [Category* E] (w : L' ⥤ L) (M : L × P ⥤ E) :
    w ⋙ Functor.curry.obj M ⟶ Functor.curry.obj (w.prod (𝟭 P) ⋙ M) where
  app i :=
    { app := fun r => 𝟙 (M.obj (w.obj i, r))
      naturality := fun r s g => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact congrArg (fun t => M.map (X := (w.obj i, r)) (Y := (w.obj i, s)) (t, g))
          (w.map_id i).symm }
  naturality _ _ _ := NatTrans.ext (funext fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

section Strings

variable {A : Type u} [CommRing A] {L L' : Type (u + 1)} [Category.{u} L] [Category.{u} L']
  {D : L × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A} {D' : L' × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A} (w : L' ⥤ L)
  (α : w.prod (𝟭 ℕ+ᵒᵈ) ⋙ D ≅ D')

/-- The map of factorial limits induced by an identification `D ∘ w ≅ D'` of diagrams of rings. -/
@[expose] def limitsReindex : w ⋙ (precisionLimit A L).obj (ChartSite.levelModules D) ⟶
    (precisionLimit A L').obj (ChartSite.levelModules D') :=
  Functor.whiskerRight (curryReindex w (ChartSite.levelModules D) ≫
    Functor.curry.map (levelsReindex (w.prod (𝟭 ℕ+ᵒᵈ)) α)) (lim ⋙ projectionLift A)

/-- The map of factorial limits is compatible with the projections to every factorial order. -/
theorem limitsReindex_π (i : L') (r : ℕ+ᵒᵈ) :
    (limitsReindex w α).app i ≫ (projectionLift A).map (limit.π
        ((Functor.curry.obj (ChartSite.levelModules D')).obj i) r) =
      (projectionLift A).map (limit.π ((Functor.curry.obj
        (ChartSite.levelModules D)).obj (w.obj i)) r) ≫
        (projectionLift A).map ((levelsReindex (w.prod (𝟭 ℕ+ᵒᵈ)) α).app (i, r)) :=
  ((projectionLift A).map_comp _ _).symm.trans ((congrArg (projectionLift A).map
    ((limMap_π _ r).trans (congrArg (_ ≫ ·) (Category.id_comp _)))).trans
      ((projectionLift A).map_comp _ _))

/-- The identification of diagrams of rings gives an isomorphism of diagrams of modules. -/
theorem levelsReindex_isIso : IsIso (levelsReindex (w.prod (𝟭 ℕ+ᵒᵈ)) α) :=
  (Functor.isoWhiskerRight α
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A))).isIso_hom

variable [EssentiallySmall.{u} L] [EssentiallySmall.{u} L']
  [EssentiallySmall.{u} (L × ℕ+ᵒᵈ)] [EssentiallySmall.{u} (L' × ℕ+ᵒᵈ)]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The cohomology of the site of charts of a diagram of
rings, mapped to cochains on strings by the explicit precision comparison. For `levelFunctor` it is
`siteStringsArrow`. -/
@[expose] def diagramStrings (D : L × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : StringCobar.SurjectivePrecision (ChartSite.levelModules D)) :
    (raisePlus A).obj (ChartSite.siteCohomology D) ⟶
      Q.obj (stringPlus ((precisionLimit A L).obj (ChartSite.levelModules D))) :=
  (raisePlus A).map (precisionComparison D).hom ≫ precisionStrings (ChartSite.levelModules D) hD

/-- The map to cochains on strings is an isomorphism. -/
theorem diagramStrings_isIso (D : L × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : StringCobar.SurjectivePrecision (ChartSite.levelModules D)) :
    IsIso (diagramStrings D hD) :=
  IsIso.comp_isIso' ((raisePlus A).mapIso (precisionComparison D)).isIso_hom
    (precisionStrings_isIso _ _)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The value of `diagramStrings` at the constant string at
`i` and at the factorial order `r` is the derived projection to the ring `D(i, r)`. -/
theorem diagramStrings_point (hD : StringCobar.SurjectivePrecision (ChartSite.levelModules D))
    (i : L) (r : ℕ+ᵒᵈ) :
    diagramStrings D hD ≫ Q.map (stringPoint
        ((precisionLimit A L).obj (ChartSite.levelModules D)) i ≫
          zeroHom ((precisionValue i r).app (ChartSite.levelModules D))) =
      (raisePlus A).map ((precisionComparison D).hom ≫ (limitProjection A (i, r)).app
          (ChartSite.inDegreeZero (ChartSite.levelModules D))) ≫
        (exactFactor (ModuleCat.uliftFunctor.{u + 1, u} A)).inv.app
          ((valueAt A (L × ℕ+ᵒᵈ) (i, r)).mapCochainComplexPlus.obj
            (ChartSite.inDegreeZero (ChartSite.levelModules D))) ≫
          Q.map (zeroMap (raisedValue A i r) (X := ChartSite.levelModules D) (𝟙 _)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (precisionStrings_point (ChartSite.levelModules D) i r hD)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((raisePlus A).map_comp _ _).symm)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The maps from the cohomology of the sites to cochains
on strings commute with restriction along `w`, for every identification `D ∘ w ≅ D'`. -/
theorem diagramStrings_reindex
    (hD : StringCobar.SurjectivePrecision (ChartSite.levelModules D))
    (hD' : StringCobar.SurjectivePrecision (ChartSite.levelModules D')) :
    diagramStrings D hD ≫ Q.map (stringPullPlus w (limitsReindex w α)) =
      (raisePlus A).map (derivedRestriction (reindexCharts (w.prod (𝟭 ℕ+ᵒᵈ)) α)
        (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D')
        (Q.map (complexReindex (w.prod (𝟭 ℕ+ᵒᵈ)) α))) ≫ diagramStrings D' hD' := by
  have h₁ := precisionStrings_reindex w (levelsReindex (w.prod (𝟭 ℕ+ᵒᵈ)) α) hD hD'
    (levelsReindex_isIso w α) (limitsReindex w α) (limitsReindex_π w α)
  have h₂ := congrArg (raisePlus A).map (precisionComparison_reindex (w.prod (𝟭 ℕ+ᵒᵈ)) α)
  have h₂ := ((raisePlus A).map_comp _ _).symm.trans (h₂.trans ((raisePlus A).map_comp _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact Category.assoc _ _ _

end Strings

section Diagrams

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  (F : C ⥤ Presentation (A ⧸ G.I)) (v : C' ⥤ C)
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The diagram of rings `(c, a, r) ↦ B^a_{V,r}` for
the presentations `F(c) = (R, V)` of smooth `A₀`-algebras. -/
@[expose] def testLevels : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  (F.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ Presentation.levels N k

/-- The restriction of indices along a functor of tests, fixing the cosimplicial degree and the
precision. -/
@[expose] def testIndex : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ (C × SimplexCategory) × ℕ+ᵒᵈ :=
  (v.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)

/-- The diagram of rings on `C'` is the restriction of the diagram on `C`. -/
@[expose] def testLevelsReindex :
    testIndex v ⋙ testLevels F N k ≅ testLevels (v ⋙ F) N k := Iso.refl _

private theorem transition_surjective (c : Presentation (A ⧸ G.I)) (a : SimplexCategory) (r : ℕ+) :
    Function.Surjective (Presentation.levelMap N k (𝟙 c) (𝟙 a) (PNat.lt_add_right r 1).le).hom := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ y, ?_⟩
  refine (Presentation.levelMap_mk N k (𝟙 c) (𝟙 a) (PNat.lt_add_right r 1).le y).trans
    (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := c.Variables a.len)) y.val

private theorem testLevels_transition (c : C) (a : SimplexCategory) (r : ℕ+) :
    Function.Surjective (Presentation.levelMap N k (F.map (𝟙 c)) (𝟙 a)
      (PNat.lt_add_right r 1).le).hom := by
  rw [F.map_id]
  exact transition_surjective N k (F.obj c) a r

/-- Paper: Complete Lemma II.2.1.2.1, p. 159 (setup). The maps `B^a_{V,r+1} → B^a_{V,r}` of the
diagram of rings are surjective. -/
theorem testLevels_surjective : ChartSite.SurjectivePrecision (testLevels F N k) :=
  fun c a r => testLevels_transition F N k c a r

/-- The maps `B^a_{V,r+1} → B^a_{V,r}` of the diagram of modules are surjective. -/
theorem testModules_surjective :
    StringCobar.SurjectivePrecision (ChartSite.levelModules (testLevels F N k)) :=
  fun c r => testLevels_transition F N k c.1 c.2 r

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The diagram of the factorial limits
`lim_r B^a_{V,r}`, in the next universe. On the charts of `X` it is `origDiagram`. -/
@[expose] def testLimits : C × SimplexCategory ⥤ ModuleCat.{u + 1} A :=
  (precisionLimit A (C × SimplexCategory)).obj (ChartSite.levelModules (testLevels F N k))

/-- The factorial limits on `C'` are the restriction of those on `C`. -/
@[expose] def testLimitsReindex :
    v.prod (𝟭 SimplexCategory) ⋙ testLimits F N k ⟶ testLimits (v ⋙ F) N k :=
  limitsReindex (v.prod (𝟭 SimplexCategory)) (testLevelsReindex F v N k)

variable [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The cohomology of the site of charts of the diagram of
rings on `C`. -/
@[expose] def testSite : DerivedCategory.Plus (ModuleCat.{u} A) :=
  haveI := essentiallySmall_degrees C
  ChartSite.siteCohomology (testLevels F N k)

/-- Restriction of the cohomology of the sites along a functor `v : C' ⥤ C` over the presentations.
It is the derived functor of restriction of sections. -/
@[expose] def testSiteRestriction : testSite F N k ⟶ testSite (v ⋙ F) N k :=
  haveI := essentiallySmall_degrees C
  haveI := essentiallySmall_degrees C'
  derivedRestriction (reindexCharts (testIndex v) (testLevelsReindex F v N k))
    (ChartSite.EtaleChart.topology (testLevels F N k))
    (ChartSite.EtaleChart.topology (testLevels (v ⋙ F) N k))
    (Q.map (complexReindex (testIndex v) (testLevelsReindex F v N k)))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived limit of the rings `B^a_{V,r}` over all
tests, all cosimplicial degrees and all factorial orders. -/
@[expose] def testValues : DerivedCategory.Plus (ModuleCat.{u} A) :=
  haveI := essentiallySmall_degrees C
  (ChartSite.derivedLimit A ((C × SimplexCategory) × ℕ+ᵒᵈ)).obj
    (Q.obj (ChartSite.inDegreeZero (ChartSite.levelModules (testLevels F N k))))

/-- Restriction of the derived limits of the rings along `v`. -/
@[expose] def testValuesRestriction : testValues F N k ⟶ testValues (v ⋙ F) N k :=
  haveI := essentiallySmall_degrees C
  haveI := essentiallySmall_degrees C'
  (limitPullback A (testIndex v)).app
      (ChartSite.inDegreeZero (ChartSite.levelModules (testLevels F N k))) ≫
    (ChartSite.derivedLimit A ((C' × SimplexCategory) × ℕ+ᵒᵈ)).map
      (Q.map (zeroMap (reindex A (testIndex v))
        (levelsReindex (testIndex v) (testLevelsReindex F v N k))))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The explicit precision comparison of the site of the
diagram on `C` with the derived limit over all indices. -/
@[expose] def testPrecision : testSite F N k ≅ testValues F N k :=
  haveI := essentiallySmall_degrees C
  precisionComparison (testLevels F N k)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The precision comparisons commute with restriction
along every functor of tests. -/
theorem testPrecision_reindex :
    (testPrecision F N k).hom ≫ testValuesRestriction F v N k =
      testSiteRestriction F v N k ≫ (testPrecision (v ⋙ F) N k).hom :=
  have := essentiallySmall_degrees C
  have := essentiallySmall_degrees C'
  precisionComparison_reindex (testIndex v) (testLevelsReindex F v N k)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The cohomology of the site of a diagram of tests,
mapped to cochains on strings of tests by the explicit precision comparison. -/
@[expose] def testSiteStrings :
    (raisePlus A).obj (testSite F N k) ⟶ Q.obj (stringPlus (testLimits F N k)) :=
  haveI := essentiallySmall_degrees C
  diagramStrings (testLevels F N k) (testModules_surjective F N k)

/-- The map from the cohomology of the site to cochains on strings is an isomorphism. -/
theorem testSiteStrings_isIso : IsIso (testSiteStrings F N k) :=
  have := essentiallySmall_degrees C
  diagramStrings_isIso _ _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The maps from the cohomology of the sites to cochains
on strings commute with restriction along every functor of tests. -/
theorem testSiteStrings_reindex :
    testSiteStrings F N k ≫ Q.map (stringPullPlus (v.prod (𝟭 SimplexCategory))
        (testLimitsReindex F v N k)) =
      (raisePlus A).map (testSiteRestriction F v N k) ≫ testSiteStrings (v ⋙ F) N k :=
  have := essentiallySmall_degrees C
  have := essentiallySmall_degrees C'
  diagramStrings_reindex (v.prod (𝟭 SimplexCategory)) (testLevelsReindex F v N k)
    (testModules_surjective F N k) (testModules_surjective (v ⋙ F) N k)

end Diagrams

/-! ### All smooth tests, and the affine étale charts -/

section Smooth

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y Z : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f' : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {f'' : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

variable (f) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The cohomology of the site of charts of the diagram
of rings on all smooth tests `(U → X, V)`, as cochains on strings of smooth tests. -/
@[expose] def smoothStrings :
    (raisePlus A).obj (testSite (SmoothChart.toPresentation f) N k) ⟶
      Q.obj (stringPlus (testLimits (SmoothChart.toPresentation f) N k)) :=
  testSiteStrings (SmoothChart.toPresentation f) N k

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Composition of the smooth tests of `Y` with an
arbitrary map `g : Y ⟶ X` over `A₀`, on the cohomology of the diagrams of rings. -/
@[expose] def smoothRestriction (g : Y ⟶ X) (w : g ≫ f = f') :
    testSite (SmoothChart.toPresentation f) N k ⟶ testSite (SmoothChart.toPresentation f') N k :=
  testSiteRestriction (SmoothChart.toPresentation f) (SmoothChart.postcompose g w) N k

/-- Composition of the smooth tests of `Y` with `g : Y ⟶ X`, on the derived limits of the rings. -/
@[expose] def smoothValuesRestriction (g : Y ⟶ X) (w : g ≫ f = f') :
    testValues (SmoothChart.toPresentation f) N k ⟶
      testValues (SmoothChart.toPresentation f') N k :=
  testValuesRestriction (SmoothChart.toPresentation f) (SmoothChart.postcompose g w) N k

/-- Composition of the smooth tests of `Y` with `g : Y ⟶ X`, on cochains on strings. -/
@[expose] def smoothStringPull (g : Y ⟶ X) (w : g ≫ f = f') :
    stringPlus (testLimits (SmoothChart.toPresentation f) N k) ⟶
      stringPlus (testLimits (SmoothChart.toPresentation f') N k) :=
  stringPullPlus ((SmoothChart.postcompose g w).prod (𝟭 SimplexCategory))
    (testLimitsReindex (SmoothChart.toPresentation f) (SmoothChart.postcompose g w) N k)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The explicit precision comparison on all smooth
tests is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem smoothPrecision_natural (g : Y ⟶ X) (w : g ≫ f = f') :
    (testPrecision (SmoothChart.toPresentation f) N k).hom ≫ smoothValuesRestriction N k g w =
      smoothRestriction N k g w ≫ (testPrecision (SmoothChart.toPresentation f') N k).hom :=
  testPrecision_reindex (SmoothChart.toPresentation f) (SmoothChart.postcompose g w) N k

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison with cochains on strings of smooth
tests is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem smoothStrings_natural (g : Y ⟶ X) (w : g ≫ f = f') :
    smoothStrings f N k ≫ Q.map (smoothStringPull N k g w) =
      (raisePlus A).map (smoothRestriction N k g w) ≫ smoothStrings f' N k :=
  testSiteStrings_reindex (SmoothChart.toPresentation f) (SmoothChart.postcompose g w) N k

variable (f) [Smooth f]

/-- The affine étale charts of `X` as smooth tests, with the cosimplicial degree and the precision. -/
@[expose] def chartIndex : Masullo.PartII.Chapter2.Index f ⥤
    (SmoothChart f × SimplexCategory) × ℕ+ᵒᵈ :=
  ((SmoothChart.ofEtale f).prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)

/-- Restriction of the diagram of rings from all smooth tests to the affine étale charts gives
`levelFunctor`; every component is an identity. -/
@[expose] def smoothChartsIso :
    chartIndex f ⋙ testLevels (SmoothChart.toPresentation f) N k ≅ levelFunctor f N k :=
  levelsComparison f N k

/-- Restriction from the site of the diagram of all smooth tests to the uncompleted site of `X`. -/
@[expose] def smoothToSite :
    testSite (SmoothChart.toPresentation f) N k ⟶ siteCohomology f N k :=
  haveI := essentiallySmall_degrees (SmoothChart f)
  derivedRestriction (reindexCharts (chartIndex f) (smoothChartsIso f N k))
    (ChartSite.EtaleChart.topology (testLevels (SmoothChart.toPresentation f) N k))
    (ChartSite.EtaleChart.topology (levelFunctor f N k))
    (Q.map (complexReindex (chartIndex f) (smoothChartsIso f N k)))

/-- The factorial limits on the affine étale charts are `origDiagram`. -/
@[expose] def smoothLimitsRestriction :
    (SmoothChart.ofEtale f).prod (𝟭 SimplexCategory) ⋙
      testLimits (SmoothChart.toPresentation f) N k ⟶ origDiagram f N k :=
  limitsReindex ((SmoothChart.ofEtale f).prod (𝟭 SimplexCategory)) (smoothChartsIso f N k)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Restricted to the affine étale charts of `X`, the
comparison with strings of smooth tests is the comparison `siteStringsArrow` of the uncompleted
site. -/
theorem smoothStrings_charts :
    smoothStrings f N k ≫ Q.map (stringPullPlus ((SmoothChart.ofEtale f).prod (𝟭 SimplexCategory))
        (smoothLimitsRestriction f N k)) =
      (raisePlus A).map (smoothToSite f N k) ≫ siteStringsArrow f N k :=
  have := essentiallySmall_degrees (SmoothChart f)
  diagramStrings_reindex ((SmoothChart.ofEtale f).prod (𝟭 SimplexCategory)) (smoothChartsIso f N k)
    (testModules_surjective (SmoothChart.toPresentation f) N k) (levelModules_surjective f N k)

end Smooth

end Masullo.ADIV.CompletedEtaleComparison
