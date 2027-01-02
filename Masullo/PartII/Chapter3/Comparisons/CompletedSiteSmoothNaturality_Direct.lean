module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Universal
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality_Tests

/-!
# The map from smooth tests to the uncompleted site out of the chart complexes

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Lemma II.2.1.2.1, p. 159. From the derived
limit of the complexes `C_{H_A,V}(R)` over the smooth tests of `X` we construct `testDirect`, a map
to the cohomology of the site of the diagram of tests. It uses the one choice `universalComparison`
for all diagrams. It is an isomorphism, natural for an arbitrary map `g : Y ⟶ X`, and compatible
with restriction to the affine étale charts.

The map `testsToSite` used for the second equivalence ends with the inverse of the comparison chosen
for `facToEt`. Composition with that comparison cancels the choice, and the remaining chart complex
maps to the site by `chartDirect`. The comparison of the two maps is in
`CompletedSiteSmoothNaturality_Witness`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimewiseComparisonUncompleted StringCobar
open DerivedCategory.Plus (Q)
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

universe u

section Paste

variable {T : Type*} [Category* T]

-- Invert the two comparisons in a commutative square.
private theorem invert_square {S S' P P' K K' : T} (e : S ≅ P) (e' : S' ≅ P') {ρ : S ⟶ S'}
    {l : P ⟶ K} {m : K ⟶ P'} {a : K' ⟶ P} {c : K' ⟶ P'}
    (h : e.hom ≫ l ≫ m = ρ ≫ e'.hom) (h₁ : a ≫ l ≫ m = c) :
    (a ≫ e.inv) ≫ ρ = c ≫ e'.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc, h₁]

end Paste

section Tests

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  (F : C ⥤ Presentation (A ⧸ G.I)) (v : C' ⥤ C)

/-- The derived limit over tests of the complexes `C_{H_A,V}(R)`, before completion. For the smooth
tests of `X` it is the value of `testLimit X`. -/
@[expose] def testComplex : DerivedCategory.Plus (ModuleCat.{u} A) :=
  (derivedLimit A C).obj (Q.obj ((reindex A F).mapCochainComplexPlus.obj (beforeCompletion N k)))

/-- Restriction of the derived limits of the complexes along a functor of tests. -/
@[expose] def testComplexRestriction : testComplex N k F ⟶ testComplex N k (v ⋙ F) :=
  (limitPullback A v).app ((reindex A F).mapCochainComplexPlus.obj (beforeCompletion N k))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map from the derived limit of the complexes of
the tests to the cohomology of the site of the diagram of tests, by the comparison chosen for all
diagrams at once. -/
@[expose] def testDirect : testComplex N k F ⟶ testSite F N k :=
  (derivedLimit A C).map (Q.map (testCech N k F)) ≫
    (universalComparison (testLevels F N k) (testLevels_surjective F N k)).inv

/-- The map `testDirect` is an isomorphism. -/
theorem testDirect_isIso : IsIso (testDirect N k F) := by
  have := testCech_isIso N k F
  have h : IsIso (Q.map (testCech N k F)) := inferInstance
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) (Iso.isIso_inv _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For an arbitrary functor `v` of tests and an
identification `D' ≅ D ∘ v`, the map `testDirect` followed by restriction to the site of `D'` is
computed on the complexes of `D'`. -/
theorem testDirect_restrict {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (α : testIndex v ⋙ testLevels F N k ≅ D') (hD' : ChartSite.SurjectivePrecision D')
    (s : (reindex A (v ⋙ F)).mapCochainComplexPlus.obj (beforeCompletion N k) ⟶
      ChartSite.cechDiagram D')
    (hs : (reindex A v).mapCochainComplexPlus.map (testCech N k F) ≫ cechPull v α = s) :
    haveI := essentiallySmall_degrees C
    haveI := essentiallySmall_degrees C'
    testDirect N k F ≫ derivedRestriction (reindexCharts (testIndex v) α)
        (ChartSite.EtaleChart.topology (testLevels F N k)) (ChartSite.EtaleChart.topology D')
        (Q.map (complexReindex (testIndex v) α)) =
      testComplexRestriction N k F v ≫ (derivedLimit A C').map (Q.map s) ≫
        (universalComparison D' hD').inv := by
  have h := universalComparison_reindex v α (testLevels_surjective F N k) hD'
  have h₁ := (limitPullback A v).naturality (testCech N k F)
  have h₂ : (derivedLimit A C).map (Q.map (testCech N k F)) ≫
      (limitPullback A v).app (ChartSite.cechDiagram (testLevels F N k)) ≫
        (derivedLimit A C').map (Q.map (cechPull v α)) =
      testComplexRestriction N k F v ≫ (derivedLimit A C').map (Q.map s) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact ((Q ⋙ derivedLimit A C').map_comp _ _).symm.trans
      (congrArg (Q ⋙ derivedLimit A C').map hs)
  have h₃ := invert_square (universalComparison (testLevels F N k) (testLevels_surjective F N k))
    (universalComparison D' hD') h h₂
  exact h₃.trans (Category.assoc _ _ _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The maps `testDirect` are natural for every functor
of tests. -/
theorem testDirect_reindex :
    testDirect N k F ≫ testSiteRestriction F v N k =
      testComplexRestriction N k F v ≫ testDirect N k (v ⋙ F) :=
  testDirect_restrict N k F v (testLevelsReindex F v N k) (testLevels_surjective (v ⋙ F) N k)
    (testCech N k (v ⋙ F)) (testCech_reindex N k F v)

end Tests

/-! ### Smooth tests and affine étale charts of one scheme -/

section Charts

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

attribute [local instance] SmoothOver.smooth

local notation "upN" => ComplexShape.embeddingUpNat

private theorem completedComparison_π (c : Chart X.structureMap) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((completedComparison X.structureMap N k).app c).app (.mk a) ≫ limit.π ((Functor.curry.obj
      (ChartSite.levelModules (levelFunctor X.structureMap N k))).obj (c, .mk a)) r =
    (algebraModule A).map (limit.π ((Functor.curry.obj (Presentation.levels N k)).obj
      ((Chart.toPresentation (f := X.structureMap)).obj c, .mk a)) r) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((limMap_π _ r).trans (Category.comp_id _))).trans ?_
  exact limit.post_π _ _ r

/-- The identification `chartDiagramIso` does not change the values in the rings `B^a_{U,V,r}`. -/
theorem chartDiagramIso_projectDegree (c : Chart X.structureMap) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((chartDiagramIso X.structureMap N k).hom.hom.f a).app c ≫
        ChartSite.projectDegree (levelFunctor X.structureMap N k) c a r =
      presentationDegree N k ((Chart.toPresentation (f := X.structureMap)).obj c) a r := by
  let V := (Chart.toPresentation (f := X.structureMap)).obj c
  let e := ((presentationCochains N k).extendXIso upN (i := a) rfl).app V
  have h := NatTrans.congr_app (chartDiagramIso_f N k X a) c
  have hπ := completedComparison_π N k X c a r
  refine (cancel_epi e.inv).mp (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  let N' := normalizedCochains (completedLevels X.structureMap N k)
  let y := (((chartCochains X.structureMap N k).hom.f a).app c).hom x
  have hy := ConcreteCategory.congr_hom h x
  have hz := ConcreteCategory.congr_hom ((N'.extendXIso upN (i := a) rfl).app c).inv_hom_id y
  have hx := ConcreteCategory.congr_hom e.inv_hom_id x
  refine (congrArg (ChartSite.projectDegree (levelFunctor X.structureMap N k) c a r).hom hy).trans ?_
  refine (congrArg (fun t => (limit.π ((Functor.curry.obj (ChartSite.levelModules
    (levelFunctor X.structureMap N k))).obj (c, .mk a)) r).hom (Subtype.val t)) hz).trans ?_
  refine (ConcreteCategory.congr_hom hπ x.val).trans ?_
  exact (congrArg (fun t => ((algebraModule A).map (limit.π ((Functor.curry.obj
    (Presentation.levels N k)).obj (V, .mk a)) r)).hom (Subtype.val t)) hx).symm

/-- On the affine étale charts of `X` the complexes of the smooth tests are those of
`chartDiagramIso`. -/
theorem testCech_charts :
    (reindex A (SmoothChart.ofEtale X.structureMap)).mapCochainComplexPlus.map
        (testCech N k (SmoothChart.toPresentation X.structureMap)) ≫
      cechPull (SmoothChart.ofEtale X.structureMap) (smoothChartsIso X.structureMap N k) =
        (chartDiagramIso X.structureMap N k).hom := by
  refine cech_hom_ext (D := levelFunctor X.structureMap N k) fun c a r => ?_
  refine Eq.trans ?_ (chartDiagramIso_projectDegree N k X c a r).symm
  have h₁ := cechPull_projectDegree (SmoothChart.ofEtale X.structureMap)
    (smoothChartsIso X.structureMap N k) c a r
  have h₂ := testCech_projectDegree N k (SmoothChart.toPresentation X.structureMap)
    ((SmoothChart.ofEtale X.structureMap).obj c) a r
  refine (Category.assoc (((testCech N k (SmoothChart.toPresentation X.structureMap)).hom.f a).app
    ((SmoothChart.ofEtale X.structureMap).obj c)) _ _).trans ?_
  refine (congrArg (_ ≫ ·) h₁).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact Category.comp_id _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map from the chart complexes of `X` to
`C_A^fac(X)`, by the comparison chosen for all diagrams at once. -/
@[expose] def chartDirect : testComplex N k (Chart.toPresentation (f := X.structureMap)) ⟶
    siteCohomology X.structureMap N k :=
  (derivedLimit A (Chart X.structureMap)).map
      (Q.map (chartDiagramIso X.structureMap N k).hom) ≫
    (universalComparison (C := Chart X.structureMap) (levelFunctor X.structureMap N k)
      (levelFunctor_surjectivePrecision X.structureMap N k)).inv

/-- The map `chartDirect` is an isomorphism. -/
theorem chartDirect_isIso : IsIso (chartDirect N k X) :=
  IsIso.comp_isIso' (Functor.map_isIso _ _) (Iso.isIso_inv _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map from the smooth tests of `X` to
`C_A^fac(X)` which is natural for all diagrams: restrict to the affine étale charts and apply
`chartDirect`. -/
@[expose] def directToSite : (testLimit X).obj (beforeCompletion N k) ⟶
    siteCohomology X.structureMap N k :=
  testComplexRestriction N k (SmoothChart.toPresentation X.structureMap)
    (SmoothChart.ofEtale X.structureMap) ≫ chartDirect N k X

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `directToSite` is the isomorphism with the
site of all smooth tests, followed by restriction to the uncompleted site of `X`. -/
theorem testDirect_charts :
    testDirect N k (SmoothChart.toPresentation X.structureMap) ≫ smoothToSite X.structureMap N k =
      directToSite N k X :=
  testDirect_restrict N k (SmoothChart.toPresentation X.structureMap)
    (SmoothChart.ofEtale X.structureMap) (smoothChartsIso X.structureMap N k)
    (levelFunctor_surjectivePrecision X.structureMap N k) _ (testCech_charts N k X)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For an arbitrary map `g : Y ⟶ X` of smooth
`A₀`-schemes, composition of smooth tests with `g` commutes with `testDirect`. -/
theorem testDirect_natural {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))} (g : Y ⟶ X) :
    (testRestriction g).app (beforeCompletion N k) ≫
        testDirect N k (SmoothChart.toPresentation Y.structureMap) =
      testDirect N k (SmoothChart.toPresentation X.structureMap) ≫
        smoothRestriction N k (SmoothOver.map g) (SmoothOver.map_structureMap g) :=
  (testDirect_reindex N k (SmoothChart.toPresentation X.structureMap)
    (SmoothChart.postcompose (SmoothOver.map g) (SmoothOver.map_structureMap g))).symm

end Charts

end Masullo.ADIV.CompletedEtaleComparison
