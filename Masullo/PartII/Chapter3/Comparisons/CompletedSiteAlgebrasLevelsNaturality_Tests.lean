module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsNaturality_Diagrams
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Completion
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Direct

/-!
# The comparison through strings on all smooth tests

Paper: Complete Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.4, pp. 205–206. For a diagram of
presentations of smooth `A₀`-algebras, `testStringComparison` is the explicit comparison through
strings of the cohomology of its site with the derived limit of the complexes `C_{H_A,V}(R)`, and
`testStringInverse` maps the derived limit to the site by its inverse. Both commute with every functor
of tests. In particular they are natural for composition of the smooth tests of `Y` with an arbitrary
map `g : Y ⟶ X` of smooth `A₀`-schemes, and on the affine étale charts of `X` they give
`EtaleNorm.levelsComparison`.

The map `stringsToSite` goes from the smooth tests of `X` to `C_A^fac(X)`. Followed by the explicit
map `viaLevels` from `C_A^fac(X)` to `C_A^et(X)` it is the map `testsToEtale`
(`stringsToSite_viaLevels`). The comparison chosen in `comparison_natural` cancels from this
statement.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements StringCobar PrimewiseComparisonUncompleted
open CompletedEtaleComparison
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

section Paste

variable {T : Type*} [Category* T]

-- Invert the two comparisons in a commutative square.
private theorem invert_square {S S' P P' K K' : T} (e : S ≅ P) (e' : S' ≅ P') {ρ : S ⟶ S'}
    {l : P ⟶ K} {m : K ⟶ P'} {a : K' ⟶ P} {c : K' ⟶ P'}
    (h : e.hom ≫ l ≫ m = ρ ≫ e'.hom) (h₁ : a ≫ l ≫ m = c) :
    (a ≫ e.inv) ≫ ρ = c ≫ e'.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc, h₁]

-- Replace one comparison by another one in a composite which cancels both.
private theorem swap_comparison {S P L K E R : T} (c e : S ≅ P) {l : L ⟶ K} {r : K ⟶ P} {a : P ⟶ R}
    {b : R ⟶ E} {φ : S ⟶ E} {t : L ⟶ E} (h : (c.hom ≫ a) ≫ b = φ) (h₁ : (l ≫ r ≫ c.inv) ≫ φ = t) :
    (l ≫ r ≫ e.inv) ≫ e.hom ≫ a ≫ b = t := by
  rw [← h₁, ← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Paste

section Tests

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  (F : C ⥤ Presentation (A ⧸ G.I)) (v : C' ⥤ C)

/-- The complexes `C_{H_A,V}(R)` of the tests are the Čech–Alexander complexes of their diagram of
rings, in the derived limit. -/
@[expose] def testComplexIso : testComplex N k F ≅
    (derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram (testLevels F N k))) :=
  haveI := testCech_isIso N k F
  (derivedLimit A C).mapIso (Q.mapIso (asIso (testCech N k F)))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The comparison through strings of the cohomology of the
site of a diagram of tests with the derived limit of the complexes `C_{H_A,V}(R)` of the tests. -/
@[expose] def testStringComparison : testSite F N k ≅ testComplex N k F :=
  diagramComparison (testLevels F N k) (testLevels_surjective F N k) ≪≫ (testComplexIso N k F).symm

/-- Characterizing lemma for `testStringComparison`: on cochains on strings of tests it is the map
`testSiteStrings`. -/
theorem testStringComparison_strings :
    (raisePlus A).map ((testStringComparison N k F).hom ≫ (testComplexIso N k F).hom) ≫
      cechStrings (testLevels F N k) = testSiteStrings F N k := by
  have h : (testStringComparison N k F).hom ≫ (testComplexIso N k F).hom =
      (diagramComparison (testLevels F N k) (testLevels_surjective F N k)).hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  rw [h]
  exact diagramComparison_strings (testLevels F N k) (testLevels_surjective F N k)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map from the derived limit of the complexes of
the tests to the cohomology of the site of the diagram of tests, by the inverse of the comparison
through strings. -/
@[expose] def testStringInverse : testComplex N k F ⟶ testSite F N k :=
  (derivedLimit A C).map (Q.map (testCech N k F)) ≫
    (diagramComparison (testLevels F N k) (testLevels_surjective F N k)).inv

/-- The map `testStringInverse` is the inverse of `testStringComparison`. -/
theorem testStringInverse_eq : testStringInverse N k F = (testStringComparison N k F).inv := rfl

/-- The map `testStringInverse` is an isomorphism. -/
theorem testStringInverse_isIso : IsIso (testStringInverse N k F) :=
  (testStringComparison N k F).isIso_inv

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For an arbitrary functor `v` of tests and an
identification `D' ≅ D ∘ v`, the map `testStringInverse` followed by restriction to the site of `D'`
is computed on the complexes of `D'`. -/
theorem testStringInverse_restrict {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (α : testIndex v ⋙ testLevels F N k ≅ D') (hD' : ChartSite.SurjectivePrecision D')
    (s : (reindex A (v ⋙ F)).mapCochainComplexPlus.obj (beforeCompletion N k) ⟶
      ChartSite.cechDiagram D')
    (hs : (reindex A v).mapCochainComplexPlus.map (testCech N k F) ≫ cechPull v α = s) :
    haveI := essentiallySmall_degrees C
    haveI := essentiallySmall_degrees C'
    testStringInverse N k F ≫ derivedRestriction (reindexCharts (testIndex v) α)
        (ChartSite.EtaleChart.topology (testLevels F N k)) (ChartSite.EtaleChart.topology D')
        (Q.map (complexReindex (testIndex v) α)) =
      testComplexRestriction N k F v ≫ (derivedLimit A C').map (Q.map s) ≫
        (diagramComparison D' hD').inv := by
  have h := diagramComparison_reindex v α (testLevels_surjective F N k) hD'
  have h₁ := (limitPullback A v).naturality (testCech N k F)
  have h₂ : (derivedLimit A C).map (Q.map (testCech N k F)) ≫
      (limitPullback A v).app (ChartSite.cechDiagram (testLevels F N k)) ≫
        (derivedLimit A C').map (Q.map (cechPull v α)) =
      testComplexRestriction N k F v ≫ (derivedLimit A C').map (Q.map s) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact ((Q ⋙ derivedLimit A C').map_comp _ _).symm.trans
      (congrArg (Q ⋙ derivedLimit A C').map hs)
  have h₃ := invert_square (diagramComparison (testLevels F N k) (testLevels_surjective F N k))
    (diagramComparison D' hD') h h₂
  exact h₃.trans (Category.assoc _ _ _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The maps `testStringInverse` are natural for every
functor of tests. -/
theorem testStringInverse_reindex :
    testStringInverse N k F ≫ testSiteRestriction F v N k =
      testComplexRestriction N k F v ≫ testStringInverse N k (v ⋙ F) :=
  testStringInverse_restrict N k F v (testLevelsReindex F v N k) (testLevels_surjective (v ⋙ F) N k)
    (testCech N k (v ⋙ F)) (testCech_reindex N k F v)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparisons `testStringComparison` are natural for
every functor of tests. -/
theorem testStringComparison_reindex :
    (testStringComparison N k F).hom ≫ testComplexRestriction N k F v =
      testSiteRestriction F v N k ≫ (testStringComparison N k (v ⋙ F)).hom := by
  have h := testStringInverse_reindex N k F v
  rw [testStringInverse_eq, testStringInverse_eq] at h
  exact (Iso.inv_comp_eq _).mp ((Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq _).mp h.symm).symm) |>.symm

end Tests

/-! ### Smooth tests and affine étale charts of a scheme -/

section Charts

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

attribute [local instance] SmoothOver.smooth

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The explicit map from
`C_A^fac(X)` to `C_A^et(X)`: the comparison through strings with the complexes `C_{H_A,V}(R)`, the maps
`C_{H_A,V}(R) → C_{H_A}(R)`, and the sections of the étale hypersheaf. -/
@[expose] def viaLevels : siteCohomology X.structureMap N k ⟶ etaleCohomology X.structureMap N k :=
  (EtaleNorm.levelsComparison X.structureMap N k).hom ≫
    EtaleNorm.levelsToAffine X.structureMap N k ≫ EtaleNorm.affineToEtale X.structureMap N k

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map from the smooth tests of `X` to `C_A^fac(X)`:
restrict to the affine étale charts, and apply the inverse of the comparison through strings. -/
@[expose] def stringsToSite : (testLimit X).obj (beforeCompletion N k) ⟶
    siteCohomology X.structureMap N k :=
  testComplexRestriction N k (SmoothChart.toPresentation X.structureMap)
      (SmoothChart.ofEtale X.structureMap) ≫
    (derivedLimit A (Chart X.structureMap)).map
        (Q.map (chartDiagramIso X.structureMap N k).hom) ≫
      (EtaleNorm.levelsComparison X.structureMap N k).inv

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `stringsToSite` is the comparison through
strings on the site of all smooth tests, followed by restriction to the uncompleted site of `X`. -/
theorem testStringInverse_charts :
    testStringInverse N k (SmoothChart.toPresentation X.structureMap) ≫
      smoothToSite X.structureMap N k = stringsToSite N k X := by
  have h := testStringInverse_restrict N k (SmoothChart.toPresentation X.structureMap)
    (SmoothChart.ofEtale X.structureMap) (smoothChartsIso X.structureMap N k)
    (levelFunctor_surjectivePrecision X.structureMap N k) _ (testCech_charts N k X)
  have e := congrArg Iso.inv (diagramComparison_levels X.structureMap N k
    (levelFunctor_surjectivePrecision X.structureMap N k))
  exact h.trans (congrArg (fun t => testComplexRestriction N k
    (SmoothChart.toPresentation X.structureMap) (SmoothChart.ofEtale X.structureMap) ≫
      (derivedLimit A (Chart X.structureMap)).map
        (Q.map (chartDiagramIso X.structureMap N k).hom) ≫ t) e)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For an arbitrary map `g : Y ⟶ X` of smooth
`A₀`-schemes, composition of smooth tests with `g` commutes with `testStringInverse`. -/
theorem testStringInverse_natural {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))} (g : Y ⟶ X) :
    (testRestriction g).app (beforeCompletion N k) ≫
        testStringInverse N k (SmoothChart.toPresentation Y.structureMap) =
      testStringInverse N k (SmoothChart.toPresentation X.structureMap) ≫
        smoothRestriction N k (SmoothOver.map g) (SmoothOver.map_structureMap g) :=
  (testStringInverse_reindex N k (SmoothChart.toPresentation X.structureMap)
    (SmoothChart.postcompose (SmoothOver.map g) (SmoothOver.map_structureMap g))).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For an arbitrary map `g : Y ⟶ X` of smooth
`A₀`-schemes, composition of smooth tests with `g` commutes with `testStringComparison`. -/
theorem testStringComparison_natural {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}
    (g : Y ⟶ X) :
    (testStringComparison N k (SmoothChart.toPresentation X.structureMap)).hom ≫
        (testRestriction g).app (beforeCompletion N k) =
      smoothRestriction N k (SmoothOver.map g) (SmoothOver.map_structureMap g) ≫
        (testStringComparison N k (SmoothChart.toPresentation Y.structureMap)).hom :=
  testStringComparison_reindex N k (SmoothChart.toPresentation X.structureMap)
    (SmoothChart.postcompose (SmoothOver.map g) (SmoothOver.map_structureMap g))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the smooth tests the explicit map `viaLevels` from
`C_A^fac(X)` to `C_A^et(X)` is the map `testsToEtale`, before completion. -/
theorem stringsToSite_viaLevels :
    stringsToSite N k X ≫ viaLevels N k X = testsToEtale N k X :=
  swap_comparison ((comparison_natural N k).choose X.structureMap)
    (EtaleNorm.levelsComparison X.structureMap N k)
    (EtaleNorm.facToEt_affine X.structureMap N k) (testsToSite_facToEt N k X)

end Charts

end Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality
