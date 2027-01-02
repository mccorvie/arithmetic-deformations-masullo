module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Cech
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Resolutions

/-!
# One comparison of sites and Čech–Alexander complexes for all diagrams of tests

Paper: Complete Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.4, pp. 205–206. The equivalence
between the cohomology of the site of a diagram of rings and the derived limit of its
Čech–Alexander complexes can be chosen for all diagrams at once, naturally for every change of
diagrams (`Foundations.ChartSite.comparison_natural`). We fix this choice as `universalComparison`
and make its naturality explicit for a functor `v : C' ⥤ C` of tests with `D ∘ v ≅ D'`. No
étaleness is needed for `v`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

universe u

-- Adapted from the private lifts of `CompletedSiteNaturality_Etale`.
section Lift

variable {A : Type u} [CommRing A] {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (v : T ⥤ S) (J : GrothendieckTopology S) (K : GrothendieckTopology T)
  [v.IsContinuous K J] [v.IsCocontinuous K J]

private theorem sheafRestriction_exact : (sheafRestriction A v J K).PreservesHomology := by
  have (w : Sᵒᵖ) : HasLimitsOfShape (StructuredArrow w v.op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : (sheafRestriction A v J K).IsLeftAdjoint :=
    (v.sheafAdjunctionCocontinuous (ModuleCat.{u} A) K J).isLeftAdjoint
  have : PreservesFiniteLimits (sheafRestriction A v J K) := by
    have : PreservesFiniteLimits (sheafRestriction A v J K ⋙ sheafToPresheaf K _) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A) ⋙
        (Functor.whiskeringLeft _ _ _).obj v.op))
    exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf K _)
  infer_instance

private theorem siteRestrictionLift
    {F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))}
    {F' : CochainComplex.Plus (Sheaf K (ModuleCat.{u} A))}
    (a : (sheafRestriction A v J K).mapCochainComplexPlus.obj F ⟶ F') [IsIso a] :
    ∃ t : ChartSite.RestrictionLift (sheafToPresheaf J (ModuleCat.{u} A))
        (sheafToPresheaf K (ModuleCat.{u} A)) v.op F F',
      t.pull = derivedRestriction v J K (DerivedCategory.Plus.Q.map a) ∧
        ∀ n, t.base n = (a.hom.f n).hom := by
  have := sheafRestriction_exact (A := A) v J K
  have := sheafRestriction_inverts v J K F
  obtain ⟨t, ht, h⟩ := Resolutions.restrictionLift (sheafToPresheaf J (ModuleCat.{u} A))
    (sheafToPresheaf K (ModuleCat.{u} A)) v.op
    (sheafRestriction A v J K) (𝟙 _) (sectionsRestriction A v J K)
    (fun X t => (sectionsRestriction_π v J K X t).trans (Category.comp_id _).symm)
    a (derivedRestriction v J K (DerivedCategory.Plus.Q.map a)) rfl
  exact ⟨t, ht, fun n => (h n).trans (Category.id_comp _)⟩

private theorem zero_square {P Q : S ⥤ ModuleCat.{u} A} (a : P ⟶ Q) {i j : S} (w : i ⟶ j)
    {Y Y' Z Z' : ModuleCat.{u} A} (b : P.obj j ⟶ Y) (c : Y ⟶ Y')
    (d : Q.obj j ⟶ Y') (p : Q.obj i ⟶ Z) (q : Z ⟶ Z') (r : Y' ⟶ Z')
    (hb : b ≫ c = a.app j ≫ d) (hr : Q.map w ≫ d ≫ r = p ≫ q) :
    (a.app i ≫ p) ≫ q = P.map w ≫ b ≫ c ≫ r := by
  rw [Category.assoc, ← hr, ← a.naturality_assoc, ← Category.assoc (a.app j), ← hb,
    Category.assoc]

end Lift

section Structure

private theorem plus_isIso {B : Type*} [Category* B] [Abelian B]
    {K L : CochainComplex.Plus B} (g : K ⟶ L) (h : IsIso g.hom) : IsIso g := by
  have : IsIso ((CochainComplex.Plus.ι B).map g) := h
  exact isIso_of_reflects_iso g (CochainComplex.Plus.ι B)

private theorem zeroMap_isIso {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] {X : B} {Y : E} (e : F.obj X ⟶ Y) (he : IsIso e) :
    IsIso (zeroMap F e) :=
  plus_isIso _ (IsIso.comp_isIso' (Iso.isIso_hom
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)) (Functor.map_isIso _ e))

variable {A : Type u} [CommRing A] {I I' : Type (u + 1)} [Category.{u} I] [Category.{u} I']
  [EssentiallySmall.{u} I] [EssentiallySmall.{u} I']
  {D : I ⥤ CommAlgCat.{u} A} {D' : I' ⥤ CommAlgCat.{u} A} (U : I' ⥤ I) (α : U ⋙ D ≅ D')

/-- The structure sheaves in degree zero correspond under `reindexCharts`. -/
theorem complexReindex_isIso : IsIso (complexReindex U α) := by
  have h₀ : IsIso ((sheafToPresheaf (ChartSite.EtaleChart.topology D') (ModuleCat.{u} A)).map
      (sheafReindex U α)) := structureSheafPullback_isIso U α
  have h₁ : IsIso (sheafReindex U α) := isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  exact zeroMap_isIso _ (sheafReindex U α) h₁

private theorem complexReindex_zero (i : I') :
    ChartSite.zeroAt D (U.obj i) ≫ (levelsReindex U α).app i =
      ((ChartSite.structureComplex D).obj.X 0).obj.map (wholeReindex U α i).op ≫
      ((complexReindex U α).hom.f 0).hom.app (op (ChartSite.EtaleChart.whole D' i)) ≫
        ChartSite.zeroAt D' i := by
  let W := op (ChartSite.EtaleChart.whole D' i)
  have hb := congrArg (fun z => z.hom.app W) (zeroMap_zero (sheafRestriction A (reindexCharts U α)
    (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D')) (sheafReindex U α))
  have hr : (ChartSite.EtaleChart.structureSheaf D).obj.map (wholeReindex U α i).op ≫
      (sheafReindex U α).hom.app W ≫ ChartSite.EtaleChart.sectionsWhole D' i =
        ChartSite.EtaleChart.sectionsWhole D (U.obj i) ≫ (levelsReindex U α).app i :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  exact zero_square (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (ChartSite.EtaleChart.structureSheaf D)).hom.hom (wholeReindex U α i).op _ _ _ _ _ _ hb hr

end Structure

section Comparison

variable {A : Type u} [CommRing A]
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']
  {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. A functor `v` of tests and an identification
`D ∘ v ≅ D'` give a change of diagrams in the sense of `comparison_natural`. Its maps on derived
sections and on derived limits are `derivedRestriction` and `limitPullback`. -/
theorem exists_presentationRestriction (v : C' ⥤ C) (α : testIndex v ⋙ D ≅ D') :
    ∃ r : ChartSite.PresentationRestriction D D',
      r.site.pull = derivedRestriction (reindexCharts (testIndex v) α)
        (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D')
        (DerivedCategory.Plus.Q.map (complexReindex (testIndex v) α)) ∧
      r.U = v ∧ r.cech.pull = (limitPullback A v).app (ChartSite.cechDiagram D) ≫
        (derivedLimit A C').map (DerivedCategory.Plus.Q.map (cechPull v α)) := by
  have := complexReindex_isIso (testIndex v) α
  have := cechPull_isIso v α
  obtain ⟨s, hs, hs'⟩ := siteRestrictionLift _ _ _ (complexReindex (testIndex v) α)
  obtain ⟨t, ht, ht'⟩ := Resolutions.chartRestrictionLift v (cechPull v α)
  exact ⟨{
    U := v
    V := reindexCharts (testIndex v) α
    site := s
    cech := t
    w := wholeReindex (testIndex v) α
    coherent := fun {i j} b => ChartSite.EtaleChart.Hom.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (congrArg (fun z => CommRingCat.ofHom (CommAlgCat.Hom.hom z).toRingHom)
        (α.hom.naturality b).symm)
    levels := fun i => (levelsReindex (testIndex v) α).app i
    agrees := fun i => by
      erw [hs']
      exact complexReindex_zero (testIndex v) α i
    allDegrees := fun c a r => by rw [ht']; exact cechPull_projectDegree v α c a r },
    hs, rfl, ht⟩

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The equivalence between the cohomology of the site and
the derived limit of the Čech–Alexander complexes, from one choice for all diagrams of rings with
surjective transition maps in the precision. -/
@[expose] def universalComparison (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : ChartSite.SurjectivePrecision D) :
    ChartSite.siteCohomology D ≅
      (ChartSite.derivedLimit A C).obj (DerivedCategory.Plus.Q.obj (ChartSite.cechDiagram D)) :=
  (ChartSite.comparison_natural.{u, u + 1} A).choose D hD

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. On ordinary global sections the comparison is given by
the values of a section in the rings `D(c, [0], r)`. -/
theorem universalComparison_unit (hD : ChartSite.SurjectivePrecision D) :
    ∃ ν : (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj
          (ChartSite.structureComplex D) ⟶
        (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (ChartSite.cechDiagram D),
      (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt D c r =
        ChartSite.sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
      (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫
          (universalComparison D hD).hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ :=
  (ChartSite.comparison_natural.{u, u + 1} A).choose_spec.1 D hD

/-- Paper: Complete Lemma II.2.1.2.1, p. 159, with the restriction maps of Theorem II.3.7.1.4,
p. 205. The comparison commutes with restriction along every functor `v` of index categories and
every identification `D ∘ v ≅ D'` of the diagrams of rings. -/
theorem universalComparison_reindex (v : C' ⥤ C) (α : testIndex v ⋙ D ≅ D')
    (hD : ChartSite.SurjectivePrecision D) (hD' : ChartSite.SurjectivePrecision D') :
    (universalComparison D hD).hom ≫ (limitPullback A v).app (ChartSite.cechDiagram D) ≫
        (derivedLimit A C').map (DerivedCategory.Plus.Q.map (cechPull v α)) =
      derivedRestriction (reindexCharts (testIndex v) α) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D')
        (DerivedCategory.Plus.Q.map (complexReindex (testIndex v) α)) ≫
          (universalComparison D' hD').hom := by
  obtain ⟨r, hs, -, ht⟩ := exists_presentationRestriction v α
  have h := (ChartSite.comparison_natural.{u, u + 1} A).choose_spec.2 D D' hD hD' r
  have h' : (universalComparison D hD).hom ≫ r.cech.pull =
      r.site.pull ≫ (universalComparison D' hD').hom := h
  rw [ht, hs] at h'
  exact h'

end Comparison

end Masullo.ADIV.CompletedEtaleComparison
