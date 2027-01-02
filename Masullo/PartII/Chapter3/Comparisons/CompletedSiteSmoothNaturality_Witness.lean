module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Direct

/-!
# The two chosen comparisons of the site with the chart complexes

Paper: Complete Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.4, pp. 205–206. The map `facToEt` and
the map `testsToSite` use a comparison chosen for the diagrams of the smooth `A₀`-schemes. The map
`chartDirect` uses the one chosen for all diagrams of rings. Both satisfy the same conditions
(`SiteComparisonSpec`): the unit square on ordinary global sections, and naturality for changes of
presentation diagrams.

These conditions determine a comparison exactly up to an automorphism of `C_A^fac`, natural for the
same changes of diagrams, which fixes the ordinary global sections (`siteComparisonSpec_iff`). The
difference of the two choices is such an automorphism, `witnessDefect`. We neither prove that it is the
identity nor exhibit an automorphism of this kind which is not. We compute `testsToSite` and `directToSite` in terms of each other and state
exactly which equality is needed.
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

universe u

/-! ### Uniqueness of the map on ordinary sections -/

section Sections

variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

-- A map from a complex in degree zero is determined in degree zero.
private theorem zero_hom_ext {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (V : B ⥤ E) [V.Additive] (M : B) {K : CochainComplex.Plus E}
    {s t : V.mapCochainComplexPlus.obj (ChartSite.inDegreeZero M) ⟶ K}
    (h : s.hom.f 0 = t.hom.f 0) : s = t := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i => ?_)
  by_cases hi : i = 0
  · subst hi
    exact h
  · exact (V.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi)).eq_of_src _ _

/-- A degree-zero cochain in the limit of the complexes `cechDiagram D` is determined by its values
in the rings `D(c, [0], r)`. -/
theorem cochainAt_hom_ext {M : ModuleCat.{u} A}
    {s t : M ⟶ ((lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj
      (ChartSite.cechDiagram D)).obj.X 0}
    (h : ∀ (c : C) (r : ℕ+), s ≫ ChartSite.cochainAt D c r = t ≫ ChartSite.cochainAt D c r) :
    s = t := by
  let N := ChartSite.normalizedCochains (ChartSite.completedLevels D)
  let e := (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapIso
    (N.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl)
  refine (cancel_mono e.hom).mp (limit.hom_ext fun c => ModuleCat.hom_ext
    (LinearMap.ext fun x => Subtype.ext ?_))
  refine Concrete.limit_ext
    ((Functor.curry.obj (ChartSite.levelModules D)).obj (c, .mk 0)) _ _ fun r => ?_
  exact ConcreteCategory.congr_hom (h c (OrderDual.ofDual r)) x

end Sections

section Spec

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- The conditions of `comparison_natural` on a family of comparisons between `C_A^fac(X)` and the
derived limit of the chart complexes, for all smooth `A₀`-schemes: the unit square on ordinary
global sections, and naturality for the changes of presentation diagrams. -/
@[expose] def SiteComparisonSpec
    (e : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      siteCohomology f N k ≅
        (derivedLimit A (Chart f)).obj (Q.obj (cechDiagram f N k))) : Prop :=
  (∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
    ∃ ν : (globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
        (structureComplex f N k) ⟶
      (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram f N k),
      (∀ (C : Chart f) (r : ℕ+), ν.hom.f 0 ≫ cochainAt N k C r =
        sectionAt N k ((C, .mk 0), OrderDual.toDual r)) ∧
      (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app _ ≫
        (e f).hom = Q.map ν ≫
        (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _) ∧
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] [Smooth g]
    (t : PresentationRestriction f g N k),
    (e f).hom ≫ t.cech.pull = t.site.pull ≫ (e g).hom

/-- The conditions on a family of automorphisms of `C_A^fac(X)`, for all smooth `A₀`-schemes, which
fixes the ordinary global sections and is natural for the changes of presentation diagrams. -/
@[expose] def SiteAutomorphismSpec
    (d : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      siteCohomology f N k ≅ siteCohomology f N k) : Prop :=
  (∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
    (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app
        (structureComplex f N k) ≫ (d f).hom =
      (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app
        (structureComplex f N k)) ∧
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] [Smooth g]
    (t : PresentationRestriction f g N k),
    (d f).hom ≫ t.site.pull = t.site.pull ≫ (d g).hom

/-- The comparison chosen for `facToEt` and `testsToSite`. -/
@[expose] def siteWitness {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    siteCohomology f N k ≅ (derivedLimit A (Chart f)).obj (Q.obj (cechDiagram f N k)) :=
  (comparison_natural N k).choose f

/-- The comparison chosen for all diagrams of rings, at the diagram `levelFunctor` of `X`. -/
@[expose] def universalWitness {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] :
    siteCohomology f N k ≅ (derivedLimit A (Chart f)).obj (Q.obj (cechDiagram f N k)) :=
  universalComparison (C := Chart f) (levelFunctor f N k) (levelFunctor_surjectivePrecision f N k)

/-- The comparison chosen for `facToEt` satisfies the conditions. -/
theorem siteWitness_spec : SiteComparisonSpec N k (fun f _ => siteWitness N k f) :=
  (comparison_natural N k).choose_spec

/-- The comparison chosen for all diagrams satisfies the same conditions. -/
theorem universalWitness_spec : SiteComparisonSpec N k (fun f _ => universalWitness N k f) :=
  ⟨fun f _ => universalComparison_unit (levelFunctor_surjectivePrecision f N k),
    fun f g _ _ t => (ChartSite.comparison_natural.{u, u + 1} A).choose_spec.2
      (levelFunctor f N k) (levelFunctor g N k) (levelFunctor_surjectivePrecision f N k)
      (levelFunctor_surjectivePrecision g N k) t⟩

private theorem cancel_square {T : Type*} [Category* T] {S S' P P' : T} (e : S ≅ P) (e' : S' ≅ P')
    (d : S ≅ S) (d' : S' ≅ S') {s : S ⟶ S'} {c : P ⟶ P'} (h : e.hom ≫ c = s ≫ e'.hom) :
    (d.hom ≫ e.hom) ≫ c = s ≫ d'.hom ≫ e'.hom ↔ d.hom ≫ s = s ≫ d'.hom := by
  rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, cancel_mono]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The conditions of the lemma determine the comparison
exactly up to a natural automorphism of `C_A^fac` which fixes the ordinary global sections: given one
comparison `e` with these conditions, `d ≫ e` satisfies them if and only if `d` is such an
automorphism. -/
theorem siteComparisonSpec_iff
    (e : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      siteCohomology f N k ≅ (derivedLimit A (Chart f)).obj (Q.obj (cechDiagram f N k)))
    (he : SiteComparisonSpec N k e)
    (d : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      siteCohomology f N k ≅ siteCohomology f N k) :
    SiteComparisonSpec N k (fun f _ => d f ≪≫ e f) ↔ SiteAutomorphismSpec N k d := by
  refine and_congr ⟨fun h X f _ => ?_, fun h X f _ => ?_⟩
    ⟨fun h X Y f g _ _ t => (cancel_square (e f) (e g) (d f) (d g) (he.2 f g t)).mp (h f g t),
      fun h X Y f g _ _ t => (cancel_square (e f) (e g) (d f) (d g) (he.2 f g t)).mpr (h f g t)⟩
  · obtain ⟨ν, hν, h₁⟩ := h f
    obtain ⟨μ, hμ, h₂⟩ := he.1 f
    have hh : ν = μ := zero_hom_ext _ _ (cochainAt_hom_ext (D := levelFunctor f N k)
      fun c r => (hν c r).trans (hμ c r).symm)
    subst hh
    refine (cancel_mono (e f).hom).mp ?_
    exact (Category.assoc _ _ _).trans (h₁.trans h₂.symm)
  · obtain ⟨μ, hμ, h₂⟩ := he.1 f
    exact ⟨μ, hμ, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h f)).trans h₂)⟩

/-- The difference of the two chosen comparisons, as an automorphism of `C_A^fac(X)`. -/
@[expose] def witnessDefect {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] : siteCohomology f N k ≅ siteCohomology f N k :=
  siteWitness N k f ≪≫ (universalWitness N k f).symm

/-- The difference fixes the ordinary global sections and commutes with every change of presentation
diagrams. -/
theorem witnessDefect_spec : SiteAutomorphismSpec N k (fun f _ => witnessDefect N k f) := by
  refine (siteComparisonSpec_iff N k (fun f _ => universalWitness N k f)
    (universalWitness_spec N k) (fun f _ => witnessDefect N k f)).mp ?_
  have h : (fun {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] =>
      witnessDefect N k f ≪≫ universalWitness N k f) =
        fun {X : Scheme.{u}} f [Smooth f] => siteWitness N k f := by
    funext X f _
    refine Iso.ext ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (universalWitness N k f).inv_hom_id).trans (Category.comp_id _))
  exact h ▸ siteWitness_spec N k

/-- The two comparisons agree at `X` exactly if their difference is the identity. -/
theorem witnessDefect_eq_refl_iff {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] : witnessDefect N k f = Iso.refl _ ↔ siteWitness N k f = universalWitness N k f := by
  refine ⟨fun h => Iso.ext ?_, fun h => ?_⟩
  · have h₁ : (siteWitness N k f).hom ≫ (universalWitness N k f).inv = 𝟙 _ :=
      congrArg Iso.hom h
    exact ((Iso.comp_inv_eq _).mp h₁).trans (Category.id_comp _)
  · exact (congrArg (· ≪≫ (universalWitness N k f).symm) h).trans (Iso.self_symm_id _)

end Spec

section Tests

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

attribute [local instance] SmoothOver.smooth

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Composition of `testsToSite` with the comparison used
in its definition cancels the choice. What remains is restriction of smooth tests to the chart
complexes of `X`. -/
theorem testsToSite_cancel :
    testsToSite N k X ≫ (siteWitness N k X.structureMap).hom =
      testComplexRestriction N k (SmoothChart.toPresentation X.structureMap)
          (SmoothChart.ofEtale X.structureMap) ≫
        (derivedLimit A (Chart X.structureMap)).map
          (Q.map (chartDiagramIso X.structureMap N k).hom) := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (siteWitness N k X.structureMap).inv_hom_id).trans (Category.comp_id _))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map used for the second equivalence and the map
which is natural for all diagrams differ by `witnessDefect`. -/
theorem testsToSite_witnessDefect :
    testsToSite N k X ≫ (witnessDefect N k X.structureMap).hom = directToSite N k X := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (testsToSite_cancel N k X)).trans ?_)
  exact Category.assoc _ _ _

/-- The two maps from smooth tests agree exactly if the image of the smooth tests in `C_A^fac(X)` is
fixed by `witnessDefect`. -/
theorem testsToSite_eq_iff :
    testsToSite N k X = directToSite N k X ↔
      testsToSite N k X ≫ (witnessDefect N k X.structureMap).hom = testsToSite N k X := by
  rw [testsToSite_witnessDefect]
  exact eq_comm

/-- If the two chosen comparisons agree at `X`, then so do the two maps from smooth tests. -/
theorem testsToSite_eq_of_witness
    (h : siteWitness N k X.structureMap = universalWitness N k X.structureMap) :
    testsToSite N k X = directToSite N k X := by
  refine (testsToSite_eq_iff N k X).mpr ?_
  rw [(witnessDefect_eq_refl_iff N k X.structureMap).mpr h]
  exact Category.comp_id _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Cochains on strings of charts of `X` on the smooth
tests. For the natural map they are the restriction of cochains on strings of all smooth tests. -/
theorem directToSite_strings :
    (raisePlus A).map (directToSite N k X) ≫ siteStringsArrow X.structureMap N k =
      (raisePlus A).map (testDirect N k (SmoothChart.toPresentation X.structureMap)) ≫
        smoothStrings X.structureMap N k ≫
          Q.map (stringPullPlus ((SmoothChart.ofEtale X.structureMap).prod (𝟭 SimplexCategory))
            (smoothLimitsRestriction X.structureMap N k)) := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (smoothStrings_charts X.structureMap N k)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ siteStringsArrow X.structureMap N k) ?_
  exact (congrArg (raisePlus A).map (testDirect_charts N k X).symm).trans
    ((raisePlus A).map_comp _ _)

end Tests

end Masullo.ADIV.CompletedEtaleComparison
