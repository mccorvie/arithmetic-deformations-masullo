module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Rings
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_EtaleZariski
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Zariski
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Stratification
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_CompletedCohomology
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Restriction

/-!
# The two descriptions of the envelope give the same site, crystals and comparison maps

Complete, Part II, Corollary II.1.4.1.3, p. 147. Let `D = ⨂_{P,p} F_p` and let `μ : D → F` be the
multiplication. The corollary identifies `D / D[S-tors]` with `F`, and `D` itself with `F` when the
prism is separated; the filtration `G_r` of `F` corresponds to `b_r M_r`. It ends: "In either case
the identifications are compatible with substitutions and give the same site, crystals and
comparison maps", and the proof adds "by taking these quotients on all the successive diagonals".

`EnvelopeForm G` has one term for each of the two cases, and `levels f N φ` is the resulting diagram
of rings: its value at a presentation, a diagonal and a level `r` is the quotient by `b_r M_r`, and
its maps are the substitutions. The isomorphism `levelsIso f N φ` with the diagram
`levelFunctor f N .primePower` of Chapter 2 is the one given by `μ`. This file applies the
constructions of the modules `ChangeOfEnvelopeSite_*` to this isomorphism. Each statement below
relates an object built from `levels f N φ` to the object of the same kind already defined in
Chapters 2 and 3, and covers both cases of the corollary.

The comparison of `C_A^fac(X)` with the derived limit of the Čech complexes is fixed in Chapter 2 by
a choice. For `levels f N φ` we use the conjugate of that choice (`cechComparison`);
`cechComparison_unit` shows that it satisfies the same description on ordinary global sections. The
comparison with the derived limit over all the rings (`precisionComparison`) involves no choice.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter3.EtaleRestriction DegreeZeroSystem
open Masullo.ADIV.PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The two cases of the corollary: the quotient
`D / D[S-tors]` for every prism, and `D` itself for a separated prism. -/
inductive EnvelopeForm (G : ADIV.AllOrders.Prism A) : Type
  /-- The quotient of the tensor product by its torsion. -/
  | reduced : EnvelopeForm G
  /-- The tensor product itself, for a separated prism. -/
  | tensor (hs : G.Separated) : EnvelopeForm G

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : ADIV.AllOrders.Normalized G) (φ : EnvelopeForm G)

/-! ### The diagrams of rings -/

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The diagram of the rings `M / b_r M_r` over all
presentations, all diagonals and all levels `r`, for `M = D / D[S-tors]` or `M = D`. -/
@[expose] def levels : Index f ⥤ CommAlgCat.{u} A :=
  match φ with
  | .reduced => reducedLevels f N
  | .tensor _ => tensorLevels f N

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The isomorphism with the diagram of Chapter 2,
given by the multiplication `μ`. It is natural for all substitutions. -/
@[expose] def levelsIso : levels f N φ ≅ levelFunctor f N .primePower :=
  match φ with
  | .reduced => reducedLevelsIso f N
  | .tensor hs => tensorLevelsIso f N hs

/-- On the quotient `D / D[S-tors]` the isomorphism of diagrams is `reducedLevelsIso`. -/
theorem levelsIso_reduced : levelsIso f N .reduced = reducedLevelsIso f N := by rfl

/-- For a separated prism the isomorphism of diagrams on `D` is `tensorLevelsIso`. -/
theorem levelsIso_tensor (hs : G.Separated) :
    levelsIso f N (.tensor hs) = tensorLevelsIso f N hs := by rfl

/-! ### The site and the structure sheaves -/

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same site". The equivalence of the sites of
étale charts. -/
@[expose] def siteEquivalence :
    EtaleChart f N .primePower ≌ ChartSite.EtaleChart (levels f N φ) :=
  chartsEquivalence (levelsIso f N φ)

/-- The covering sieves of the two sites correspond to each other. -/
theorem mem_topology_siteEquivalence (Y : EtaleChart f N .primePower)
    (S : Sieve ((siteEquivalence f N φ).functor.obj Y)) :
    S ∈ ChartSite.EtaleChart.topology (levels f N φ) ((siteEquivalence f N φ).functor.obj Y) ↔
      S.functorPullback (siteEquivalence f N φ).functor ∈ EtaleChart.topology f N .primePower Y :=
  mem_topology_chartsMap (levelsIso f N φ) Y S

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same site". The equivalence of the categories
of sheaves with values in any category. -/
@[expose] def sheavesEquivalence (E : Type*) [Category* E] :
    Sheaf (ChartSite.EtaleChart.topology (levels f N φ)) E ≌
      Sheaf (EtaleChart.topology f N .primePower) E :=
  sheafEquivalence (levelsIso f N φ) E

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The structure sheaves correspond to each other. -/
@[expose] def structureSheafEquiv :
    (sheavesEquivalence f N φ (ModuleCat.{u} A)).functor.obj
      (ChartSite.EtaleChart.structureSheaf (levels f N φ)) ≅
        EtaleChart.structureSheaf f N .primePower :=
  structureSheafIso (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The structure sheaves correspond to each other as
functors with values in commutative rings. -/
@[expose] def sectionsEquiv :
    (siteEquivalence f N φ).functor.op ⋙ ChartSite.EtaleChart.sections (levels f N φ) ≅
      ChartSite.EtaleChart.sections (levelFunctor f N .primePower) :=
  sectionsIso (levelsIso f N φ)

/-! ### The cohomology and its comparisons with derived limits -/

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with (II.2.1.1.1), p. 158. The cohomology of the
structure sheaf built from `levels f N φ` is `C_A^fac(X)`. -/
@[expose] def siteCohomologyEquiv :
    ChartSite.siteCohomology (levels f N φ) ≅ siteCohomology f N .primePower :=
  cohomologyIso (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The unit: on ordinary global sections the
isomorphism of cohomologies is restriction along the equivalence of sites followed by the
isomorphism of structure sheaves. -/
theorem siteCohomologyEquiv_unit :
    (ChartSite.globalSections A
        (ChartSite.EtaleChart.topology (levels f N φ))).rightDerivedFunctorPlusUnit.app
          (ChartSite.structureComplex (levels f N φ)) ≫ (siteCohomologyEquiv f N φ).hom =
      Q.map ((sectionsRestriction A (chartsMap (levelsIso f N φ))
          (ChartSite.EtaleChart.topology (levels f N φ))
          (ChartSite.EtaleChart.topology (levelFunctor f N .primePower))).mapCochainComplexPlus.app
            (ChartSite.structureComplex (levels f N φ)) ≫
        (globalSections A (EtaleChart.topology f N .primePower)).mapCochainComplexPlus.map
          (structureComplexMap (levelsIso f N φ))) ≫
        (globalSections A (EtaleChart.topology f N .primePower)).rightDerivedFunctorPlusUnit.app
          (structureComplex f N .primePower) :=
  unit_cohomologyIso (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.2.1.2.1, p. 159. The canonical
comparison with the derived limit over all the rings of the diagram is the same. -/
theorem precisionComparison_equiv :
    (precisionComparison (levels f N φ)).hom ≫ (ChartSite.derivedLimit A (Index f)).map
        (Q.map (zeroMap (𝟭 _) (levelModulesIso (levelsIso f N φ)).hom)) =
      (siteCohomologyEquiv f N φ).hom ≫
        (precisionComparison (levelFunctor f N .primePower)).hom :=
  precisionComparison_change (levelsIso f N φ)

/-- The Čech complexes `C_{H_A,V}(R)` over all presentations correspond to each other. -/
@[expose] def cechDiagramEquiv :
    ChartSite.cechDiagram (levels f N φ) ≅ cechDiagram f N .primePower :=
  cechIso (levelsIso f N φ)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159, for `levels f N φ`. The comparison of the cohomology
with the derived limit of the Čech complexes, conjugate to the one fixed in Chapter 2. -/
@[expose] def cechComparison : ChartSite.siteCohomology (levels f N φ) ≅
    (derivedLimit A (Chart f)).obj (Q.obj (ChartSite.cechDiagram (levels f N φ))) :=
  comparisonAlongIso (levelsIso f N φ) ((comparison_natural N .primePower).choose f)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.2.1.2.1, p. 159. The comparison with
the derived limit of the Čech complexes is the one of Chapter 2. -/
theorem cechComparison_equiv :
    (cechComparison f N φ).hom ≫
        (derivedLimit A (Chart f)).map (Q.map (cechDiagramEquiv f N φ).hom) =
      (siteCohomologyEquiv f N φ).hom ≫ ((comparison_natural N .primePower).choose f).hom :=
  comparisonAlongIso_square _ _

/-- Paper: Complete Lemma II.2.1.2.1, p. 159, for `levels f N φ`. The comparison `cechComparison`
sends an ordinary global section to its values in the rings of the diagram `levels f N φ`. -/
theorem cechComparison_unit :
    ∃ ν : (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology (levels f N φ))).mapCochainComplexPlus.obj
            (ChartSite.structureComplex (levels f N φ)) ⟶
          (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj
            (ChartSite.cechDiagram (levels f N φ)),
      (∀ (C : Chart f) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt (levels f N φ) C r =
        ChartSite.sectionAt (levels f N φ) ((C, .mk 0), OrderDual.toDual r)) ∧
      (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology (levels f N φ))).rightDerivedFunctorPlusUnit.app _ ≫
            (cechComparison f N φ).hom =
        Q.map ν ≫ (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ :=
  comparisonAlongIso_unit _ _ ((comparison_natural N .primePower).choose_spec.1 f)

/-! ### Restriction along étale maps -/

section Restriction

variable {Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. For an étale map `π : Y → X` the diagram of rings
of `Y` is the restriction of that of `X`, by the identity of the variables. -/
@[expose] def levelsRestrict : restrictIndex π f ⋙ levels f N φ ≅ levels (π ≫ f) N φ :=
  match φ with
  | .reduced => reducedRestrict π f N
  | .tensor _ => tensorRestrict π f N

/-- The identifications of the diagrams of `X` and of `Y` commute with `levelsIso`. -/
theorem levelsRestrict_levelsIso (i : Index (π ≫ f)) :
    (levelsRestrict f N φ π).hom.app i ≫ (levelsIso (π ≫ f) N φ).hom.app i =
      (levelsIso f N φ).hom.app ((restrictIndex π f).obj i) ≫
        (levelFunctorIso N .primePower π f).hom.app i :=
  match φ with
  | .reduced => reducedRestrict_levelsIso π f N i
  | .tensor hs => tensorRestrict_levelsIso π f N hs i

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Theorem II.3.7.1.4, p. 205. The restriction
`C_A^fac(X) → C_A^fac(Y)` along an étale map is the map `siteRestriction` of Chapter 3. -/
theorem siteRestriction_equiv :
    reindexRestriction (restrictIndex π f) (levelsRestrict f N φ π) ≫
        (siteCohomologyEquiv (π ≫ f) N φ).hom =
      (siteCohomologyEquiv f N φ).hom ≫ siteRestriction π f N .primePower :=
  reindexRestriction_change (restrictIndex π f) (levelsRestrict f N φ π)
    (levelFunctorIso N .primePower π f) (levelsIso f N φ) (levelsIso (π ≫ f) N φ)
    (levelsRestrict_levelsIso f N φ π)

end Restriction

/-! ### The étale and the Zariski cohomology of the scheme -/

/-- The completed cosimplicial rings over all presentations correspond to each other. -/
@[expose] def completedLevelsEquiv :
    ChartSite.completedLevels (levels f N φ) ≅ completedLevels f N .primePower :=
  completedLevelsIso (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with §II.2.3.1, p. 164. The cohomology
`C_A^et(X)` built from `levels f N φ` is the one of Chapter 2. -/
@[expose] def etaleCohomologyEquiv :
    etaleCohomologyOf f (ChartSite.completedLevels (levels f N φ)) ≅
      etaleCohomology f N .primePower :=
  etaleCohomologyIso f (completedLevelsEquiv f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with §II.2.3.1, p. 164. The cohomology
`C_A^Zar(X)` built from `levels f N φ` is the one of Chapter 2. -/
@[expose] def zariskiCohomologyEquiv :
    zariskiCohomologyOf f (ChartSite.completedLevels (levels f N φ)) ≅
      zariskiCohomology f N .primePower :=
  zariskiCohomologyIso f (completedLevelsEquiv f N φ)

/-- Paper: Complete §II.2.3.1, p. 164, for `levels f N φ`. The map `C_A^fac(X) → C_A^et(X)`. -/
@[expose] def siteToEtale : ChartSite.siteCohomology (levels f N φ) ⟶
    etaleCohomologyOf f (ChartSite.completedLevels (levels f N φ)) :=
  (cechComparison f N φ).hom ≫ limitToEt f (ChartSite.completedLevels (levels f N φ))
    (presentationRestriction_isIso f (completedLevelsEquiv f N φ)
      (etaleToPresentations_isIso f N .primePower))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with §II.2.3.1, p. 164. The map
`C_A^fac(X) → C_A^et(X)` is the map `facToEt` of Chapter 2. -/
theorem siteToEtale_equiv : siteToEtale f N φ ≫ (etaleCohomologyEquiv f N φ).hom =
    (siteCohomologyEquiv f N φ).hom ≫ facToEt f N .primePower := by
  have h₁ := limitToEt_change f (completedLevelsEquiv f N φ)
    (presentationRestriction_isIso f (completedLevelsEquiv f N φ)
      (etaleToPresentations_isIso f N .primePower)) (etaleToPresentations_isIso f N .primePower)
  rw [facToEt_eq]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cechComparison_equiv f N φ)).trans
    (Category.assoc _ _ _))

/-- Paper: Complete Equation (II.2.3.1.2), p. 164, for `levels f N φ`. The map
`C_A^Zar(X) → C_A^et(X)`. -/
@[expose] def zariskiToEtaleCohomology :
    zariskiCohomologyOf f (ChartSite.completedLevels (levels f N φ)) ⟶
      etaleCohomologyOf f (ChartSite.completedLevels (levels f N φ)) :=
  zarToEtOf f (ChartSite.completedLevels (levels f N φ))
    (openRestriction_isIso f (completedLevelsEquiv f N φ) (etaleToOpens_isIso f N .primePower))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Equation (II.2.3.1.2), p. 164. The map
`C_A^Zar(X) → C_A^et(X)` is the map `zarToEt` of Chapter 2. -/
theorem zariskiToEtaleCohomology_equiv :
    zariskiToEtaleCohomology f N φ ≫ (etaleCohomologyEquiv f N φ).hom =
      (zariskiCohomologyEquiv f N φ).hom ≫ zarToEt f N .primePower := by
  rw [zarToEt_eq]
  exact zarToEtOf_change f (completedLevelsEquiv f N φ) _ _

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Proposition II.2.1.2.2, p. 159. The
comparison of ordinary global sections over the étale and the Zariski version of the site is the one
of Chapter 2. -/
theorem restrictSections_equiv
    (F : Sheaf (ChartSite.EtaleChart.topology (levels f N φ)) (ModuleCat.{u} A)) :
    ChartSite.restrictSections F ≫ (sectionsRestriction A (zariskiChartsMap (levelsIso f N φ))
        (ChartSite.ZariskiChart.topology (levels f N φ))
        (ChartSite.ZariskiChart.topology (levelFunctor f N .primePower))).app
          ((ChartSite.toZariski (levels f N φ)).obj F) =
      (sectionsRestriction A (chartsMap (levelsIso f N φ))
          (ChartSite.EtaleChart.topology (levels f N φ))
          (ChartSite.EtaleChart.topology (levelFunctor f N .primePower))).app F ≫
        restrictSections ((sheavesEquivalence f N φ (ModuleCat.{u} A)).functor.obj F) :=
  restrictSections_change (levelsIso f N φ) F

/-! ### Crystals -/

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same ... crystals". The equivalence of the
categories of crystals of finite locally free modules. -/
@[expose] def crystalsEquiv :
    (IsCrystal (levels f N φ)).FullSubcategory ≌ (IsFacCrystal f N .primePower).FullSubcategory :=
  crystalsEquivalence (levelsIso f N φ)

/-- The equivalence of the categories of crystals is compatible with tensor products. -/
instance instMonoidalCrystalsEquiv : (crystalsEquiv f N φ).functor.Monoidal :=
  instMonoidalCrystalsMap (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Theorem II.2.2.2.2, p. 162. The
stratification of a crystal is the one of Chapter 2, with the rings of its system changed along
`levelsIso f N φ`. -/
@[expose] def stratificationEquiv : stratificationOf (levels f N φ) ≅
    (crystalsEquiv f N φ).functor ⋙ facStratification f N .primePower ⋙
      stratifiedChange (levelRingsIso (levelsIso f N φ)) :=
  stratificationIso (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The stratification `ε` of a crystal commutes with
the restriction maps to the values of the corresponding crystal of Chapter 2. -/
theorem stratification_equiv (M : (IsCrystal (levels f N φ)).FullSubcategory)
    (c : Chart f × ℕ+ᵒᵈ)
    (x : Pull
      (posMap (levelRingsOf (levels f N φ)) c 1 1)
      (((stratificationOf (levels f N φ)).obj M).obj.system.value c)) :
    wholePull (levelsIso f N φ) M c 0
        (((stratificationOf (levels f N φ)).obj M).obj.map c x) =
      ((facStratification f N .primePower).obj ((crystalsEquiv f N φ).functor.obj M)).obj.map c
        (wholePull (levelsIso f N φ) M c 1 x) :=
  wholePull_stratification (levelsIso f N φ) M c x

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The connection `∇` of a crystal commutes with the
restriction maps to the values of the corresponding crystal of Chapter 2. -/
theorem connection_equiv (M : (IsCrystal (levels f N φ)).FullSubcategory) (c : Chart f × ℕ+ᵒᵈ)
    (v : ((connectionOf (levels f N φ)).obj M).obj.system.value c) :
    wholePull (levelsIso f N φ) M c 0
        (idealIncl (posMap (levelRingsOf (levels f N φ)) c 1 0) _ _
          (((connectionOf (levels f N φ)).obj M).obj.nabla c v)) =
      idealIncl (posMap (levelRings f N .primePower) c 1 0) _ _
        (((facConnection f N .primePower).obj ((crystalsEquiv f N φ).functor.obj M)).obj.nabla c
          (wholeValue (levelsIso f N φ) M c v)) :=
  wholePull_connection (levelsIso f N φ) M c v

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Theorem II.2.2.2.2, p. 162. Crystals over
`levels f N φ` are equivalent to stratified systems and to systems with a connection. -/
theorem crystals_systems_equivalence :
    (stratificationOf (levels f N φ)).IsEquivalence ∧
      (connectionOf (levels f N φ)).IsEquivalence :=
  ⟨stratificationOf_equivalence N .primePower (levelsIso f N φ),
    connectionOf_equivalence N .primePower (levelsIso f N φ)⟩

/-! ### Completed coefficients -/

/-- The chosen generator of the ideal of the prism, in the completion of `A`. -/
@[expose] def completedGenerator : AdicCompletion G.I A :=
  algebraMap A (AdicCompletion G.I A) (ADIV.UncompletedSiteCompletion.generator N)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.3.3.3.1, p. 179. The completed
structure sheaf built from `levels f N φ` is the sheaf `Ô` of Chapter 3. -/
@[expose] def completedSheafEquiv :
    (scalarRestriction (AdicCompletion G.I A) (levelsIso f N φ)).obj
      (completedSheafOf (levels f N φ) (AdicCompletion G.I A) (completedGenerator N)) ≅
        ADIV.UncompletedSiteCompletion.completedSheaf f N .primePower :=
  completedSheafIso (AdicCompletion G.I A) (completedGenerator N) (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.3.3.3.1, p. 179. The map `O → Ô` is
the map `completionSheafMap` of Chapter 3. -/
theorem completionSheafMap_equiv :
    (sheafRestriction A (chartsMap (levelsIso f N φ))
        (ChartSite.EtaleChart.topology (levels f N φ))
        (ChartSite.EtaleChart.topology (levelFunctor f N .primePower))).map
          (completionSheafMapOf (levels f N φ) (AdicCompletion G.I A) (completedGenerator N)) ≫
        (ADIV.UncompletedSiteCompletion.restrictSheaf f N .primePower).map
          (completedSheafEquiv f N φ).hom =
      (structureSheafEquiv f N φ).hom ≫
        ADIV.UncompletedSiteCompletion.completionSheafMap f N .primePower :=
  completionSheafMapOf_iso (AdicCompletion G.I A) (completedGenerator N) (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.3.3.3.1, p. 179. The completed
cohomology `C_A(X)` built from `levels f N φ` is the one of Chapter 3. -/
@[expose] def completedCohomologyEquiv :
    completedCohomologyOf (levels f N φ) (AdicCompletion G.I A) (completedGenerator N) ≅
      ADIV.UncompletedSiteCompletion.completedSiteCohomology f N .primePower :=
  completedCohomologyIso (AdicCompletion G.I A) (completedGenerator N) (levelsIso f N φ)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.3.3.3.1, p. 179. The map
`RΓ(O) → RΓ(Ô)` is the map `completionTheta` of Chapter 3. -/
theorem completionTheta_equiv :
    thetaOf (levels f N φ) (AdicCompletion G.I A) (completedGenerator N) (flat_completion N) ≫
        (ModuleCat.restrictScalars.{u}
          (algebraMap A (AdicCompletion G.I A))).mapDerivedCategoryPlus.map
            (completedCohomologyEquiv f N φ).hom =
      (siteCohomologyEquiv f N φ).hom ≫
        ADIV.UncompletedSiteCompletion.completionTheta f N .primePower :=
  (thetaOf_change (AdicCompletion G.I A) (completedGenerator N) (flat_completion N)
    (levelsIso f N φ)).trans (congrArg (_ ≫ ·) (thetaOf_levelFunctor f N .primePower))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.3.3.3.1, p. 179. The comparison
`C_A^fac(X) ⊗^L_A Â → C_A(X)` is the map `completionMap` of Chapter 3. -/
theorem completionMap_equiv :
    completionMapOf (levels f N φ) (AdicCompletion G.I A) (completedGenerator N)
        (flat_completion N) ≫
          DerivedCategory.Plus.ι.map (completedCohomologyEquiv f N φ).hom =
      (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (DerivedCategory.Plus.ι.map (siteCohomologyEquiv f N φ).hom) ≫
        ADIV.UncompletedSiteCompletion.completionMap f N .primePower :=
  (completionMapOf_change (AdicCompletion G.I A) (completedGenerator N) (flat_completion N)
    (levelsIso f N φ)).trans (congrArg (_ ≫ ·) (completionMapOf_levelFunctor f N .primePower))

end Masullo.PartII.Chapter2.ChangeOfEnvelope
