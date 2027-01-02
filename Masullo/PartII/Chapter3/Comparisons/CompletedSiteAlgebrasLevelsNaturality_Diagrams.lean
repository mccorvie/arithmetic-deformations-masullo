module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Restriction
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Cech
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# The comparison through strings for all diagrams of rings

Paper: Complete Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.4, pp. 205–206 (setup). Let
`D(c, [a], r)` be a diagram of rings with surjective transition maps in the precision `r`. The
cohomology of its site and the derived limit of its Čech–Alexander complexes both map isomorphically
to cochains on strings in `C × Δ`. The resulting isomorphism `diagramComparison` is explicit: it does
not use the choice made in `comparison_natural`. It commutes with restriction along every functor
`v : C' ⥤ C` and every identification `D ∘ v ≅ D'` (`diagramComparison_reindex`). For the diagram of
a scheme it is `EtaleNorm.levelsComparison` (`diagramComparison_levels`).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements StringCobar PrimewiseComparisonUncompleted
open CompletedEtaleComparison EtaleNorm
open DerivedCategory.Plus (Q)
open Masullo.ADIV.SmallModel (raiseFullyFaithful)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

section Raise
variable {A : Type u} [CommRing A]

private theorem raisePlus_injective {K L : DerivedCategory.Plus (ModuleCat.{u} A)} {s t : K ⟶ L}
    (h : (raisePlus A).map s = (raisePlus A).map t) : s = t :=
  DerivedCategory.Plus.ι.map_injective ((raiseFullyFaithful A).map_injective
    (congrArg DerivedCategory.Plus.ι.map h))

private theorem raisePlus_exists {K L : DerivedCategory.Plus (ModuleCat.{u} A)}
    (e : (raisePlus A).obj K ≅ (raisePlus A).obj L) :
    ∃ t : K ≅ L, (raisePlus A).map t.hom = e.hom := by
  let h := Functor.FullyFaithful.ofFullyFaithful
    (DerivedCategory.Plus.ι (C := ModuleCat.{u} A))
  refine ⟨h.preimageIso ((raiseFullyFaithful A).preimageIso
    (DerivedCategory.Plus.ι.mapIso e)), DerivedCategory.Plus.ι.map_injective ?_⟩
  exact (congrArg (raise A).map (h.map_preimage _)).trans ((raiseFullyFaithful A).map_preimage _)

end Raise

section Strings
variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C]
  {D D' : C × SimplexCategory ⥤ ModuleCat.{u + 1} A}

private theorem stringComplexMap_isIso (t : D ⟶ D') (h : IsIso t) :
    IsIso (Q.map (natPlus.map (stringComplexMap t))) := by
  have h' : IsIso (stringComplexMap t) := by
    refine ⟨stringComplexMap (inv t), ?_, ?_⟩
    · refine ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans (Eq.trans
        (congrArg (fun t => (alternatingCofaceMapComplex _).map (stringMap t))
          (IsIso.hom_inv_id t)) ?_)
      exact (alternatingCofaceMapComplex _).map_id _
    · refine ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans (Eq.trans
        (congrArg (fun t => (alternatingCofaceMapComplex _).map (stringMap t))
          (IsIso.inv_hom_id t)) ?_)
      exact (alternatingCofaceMapComplex _).map_id _
  exact Functor.map_isIso Q (natPlus.map (stringComplexMap t))

end Strings

section Diagrams

variable {A : Type u} [CommRing A] {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']

/-- The limits of a diagram of rings over the precision, as a diagram on `C × Δ`. Every component is
an identity. -/
@[expose] def diagramFlat (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) :
    flatten (ChartSite.completedLevels D) ⟶
      (precisionLimit A (C × SimplexCategory)).obj (ChartSite.levelModules D) where
  app i := 𝟙 (((precisionLimit A (C × SimplexCategory)).obj (ChartSite.levelModules D)).obj i)
  naturality i j g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let E := Functor.curry.obj (ChartSite.levelModules D) ⋙ lim
    have h : E.map (show i ⟶ (j.1, i.2) from (g.1, 𝟙 _)) ≫
        E.map (show (j.1, i.2) ⟶ j from (𝟙 _, g.2)) = E.map g :=
      (E.map_comp _ _).symm.trans (congrArg E.map
        (Prod.ext (Category.comp_id _) (Category.id_comp _)))
    exact congrArg (projectionLift A).map h

variable [EssentiallySmall.{u} C] [EssentiallySmall.{u} C']

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived limit of the Čech–Alexander complexes of a
diagram of rings, mapped to cochains on strings with values in the limits over the precision. -/
@[expose] def cechStrings (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) :
    (raisePlus A).obj ((ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D))) ⟶
      Q.obj (stringPlus ((precisionLimit A (C × SimplexCategory)).obj (ChartSite.levelModules D))) :=
  stringComparison (ChartSite.completedLevels D) ≫
    Q.map (natPlus.map (stringComplexMap (diagramFlat D)))

/-- The map `cechStrings` is an isomorphism. -/
theorem cechStrings_isIso (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) :
    IsIso (cechStrings D) := by
  have h₀ (i : C × SimplexCategory) : IsIso ((diagramFlat D).app i) :=
    inferInstanceAs (IsIso (𝟙 (((precisionLimit A (C × SimplexCategory)).obj
      (ChartSite.levelModules D)).obj i)))
  have h₁ : IsIso (diagramFlat D) := NatIso.isIso_of_isIso_app _
  exact IsIso.comp_isIso' (stringComparison_isIso (ChartSite.completedLevels D))
    (stringComplexMap_isIso (diagramFlat D) h₁)

omit [EssentiallySmall.{u} C] in
/-- Surjectivity of the transition maps, for the underlying modules. -/
theorem surjective_modules {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (hD : ChartSite.SurjectivePrecision D) :
    StringCobar.SurjectivePrecision (ChartSite.levelModules D) :=
  fun c r => hD c.1 c.2 r

/-- The cohomology of the site of a diagram of rings, mapped to cochains on strings by the explicit
precision comparison. -/
@[expose] def siteDiagramStrings (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : ChartSite.SurjectivePrecision D) :
    (raisePlus A).obj (ChartSite.siteCohomology D) ⟶
      Q.obj (stringPlus ((precisionLimit A (C × SimplexCategory)).obj (ChartSite.levelModules D))) :=
  haveI := essentiallySmall_degrees C
  diagramStrings D (surjective_modules hD)

private theorem exists_comparison (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : ChartSite.SurjectivePrecision D) :
    ∃ t : ChartSite.siteCohomology D ≅
        (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D)),
      (raisePlus A).map t.hom ≫ cechStrings D = siteDiagramStrings D hD := by
  have := essentiallySmall_degrees C
  have h₁ : IsIso (siteDiagramStrings D hD) := diagramStrings_isIso D (surjective_modules hD)
  have h₂ := cechStrings_isIso D
  obtain ⟨t, ht⟩ := raisePlus_exists (asIso (siteDiagramStrings D hD) ≪≫ (asIso (cechStrings D)).symm)
  refine ⟨t, (congrArg (· ≫ _) ht).trans ((Category.assoc _ _ _).trans ?_)⟩
  exact (congrArg (_ ≫ ·) (IsIso.inv_hom_id (cechStrings D))).trans (Category.comp_id _)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The comparison of the cohomology of the site of a
diagram of rings with the derived limit of its Čech–Alexander complexes, through cochains on
strings. -/
def diagramComparison (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : ChartSite.SurjectivePrecision D) :
    ChartSite.siteCohomology D ≅
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D)) :=
  (exists_comparison D hD).choose

/-- Characterizing lemma for `diagramComparison`. -/
theorem diagramComparison_strings (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : ChartSite.SurjectivePrecision D) :
    (raisePlus A).map (diagramComparison D hD).hom ≫ cechStrings D = siteDiagramStrings D hD :=
  (exists_comparison D hD).choose_spec

/-- The comparison is determined by its compatibility with cochains on strings. -/
theorem diagramComparison_unique (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
    (hD : ChartSite.SurjectivePrecision D)
    (t : ChartSite.siteCohomology D ⟶
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D)))
    (ht : (raisePlus A).map t ≫ cechStrings D = siteDiagramStrings D hD) :
    t = (diagramComparison D hD).hom := by
  have h := cechStrings_isIso D
  exact raisePlus_injective ((cancel_mono (cechStrings D)).mp
    (ht.trans (diagramComparison_strings D hD).symm))

variable {D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A} (v : C' ⥤ C) (α : testIndex v ⋙ D ≅ D')

omit [EssentiallySmall.{u} C] [EssentiallySmall.{u} C'] in
private theorem cechPull_normalized :
    normalizedPullPlus v (completedPull v α) = cechPull v α := by
  refine congrArg (fun t => (natPlusIso (reindex A v)
    (normalizedCochains (ChartSite.completedLevels D))).hom ≫ natPlus.map t) ?_
  exact HomologicalComplex.hom_ext _ _ fun n => rfl

omit [EssentiallySmall.{u} C] [EssentiallySmall.{u} C'] in
private theorem flat_square :
    flattenPull v (completedPull v α) ≫ diagramFlat D' =
      Functor.whiskerLeft (v.prod (𝟭 SimplexCategory)) (diagramFlat D) ≫
        limitsReindex (v.prod (𝟭 SimplexCategory)) α := by
  refine NatTrans.ext (funext fun i => ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact congrArg (projectionLift A).map (Category.id_comp _)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The maps from the derived limits of the
Čech–Alexander complexes to cochains on strings commute with restriction along `v`. -/
theorem cechStrings_reindex :
    (raisePlus A).map ((limitPullback A v).app (ChartSite.cechDiagram D) ≫
        (ChartSite.derivedLimit A C').map (Q.map (cechPull v α))) ≫ cechStrings D' =
      cechStrings D ≫ Q.map (stringPullPlus (v.prod (𝟭 SimplexCategory))
        (limitsReindex (v.prod (𝟭 SimplexCategory)) α)) := by
  have h := stringComparison_reindex v (completedPull v α)
  rw [cechPull_normalized] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((Q.map_comp _ _).symm.trans (Eq.trans ?_ (Q.map_comp _ _)))
  refine congrArg Q.map ((stringPullPlus_map _ _ _).trans (Eq.trans ?_
    (stringPullPlus_whisker _ _ _).symm))
  exact congrArg (stringPullPlus (v.prod (𝟭 SimplexCategory))) (flat_square v α)

private theorem paste_reindex {T : Type*} [Category* T] {S S' L L' P P' : T} {c : S ⟶ L}
    {r : L ⟶ L'} {l' : L' ⟶ P'} {l : L ⟶ P} {q : P ⟶ P'} {e : S ⟶ P} {s : S ⟶ S'} {e' : S' ⟶ P'}
    {c' : S' ⟶ L'} (h₁ : r ≫ l' = l ≫ q) (h₂ : c ≫ l = e) (h₃ : e ≫ q = s ≫ e')
    (h₄ : c' ≫ l' = e') : (c ≫ r) ≫ l' = (s ≫ c') ≫ l' := by
  rw [Category.assoc, h₁, reassoc_of% h₂, h₃, Category.assoc, h₄]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159, with the restriction maps of Theorem II.3.7.1.4,
p. 205. The comparison through strings commutes with restriction along every functor `v` of index
categories and every identification `D ∘ v ≅ D'` of the diagrams of rings. -/
theorem diagramComparison_reindex (hD : ChartSite.SurjectivePrecision D)
    (hD' : ChartSite.SurjectivePrecision D') :
    haveI := essentiallySmall_degrees C
    haveI := essentiallySmall_degrees C'
    (diagramComparison D hD).hom ≫ (limitPullback A v).app (ChartSite.cechDiagram D) ≫
        (ChartSite.derivedLimit A C').map (Q.map (cechPull v α)) =
      derivedRestriction (reindexCharts (testIndex v) α) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D') (Q.map (complexReindex (testIndex v) α)) ≫
          (diagramComparison D' hD').hom := by
  have := essentiallySmall_degrees C
  have := essentiallySmall_degrees C'
  have hi := cechStrings_isIso D'
  have h := paste_reindex (cechStrings_reindex v α) (diagramComparison_strings D hD)
    (diagramStrings_reindex (v.prod (𝟭 SimplexCategory)) α (surjective_modules hD)
      (surjective_modules hD')) (diagramComparison_strings D' hD')
  refine raisePlus_injective ((cancel_mono (cechStrings D')).mp ?_)
  refine (congrArg (· ≫ _) ((raisePlus A).map_comp _ _)).trans (h.trans ?_)
  exact congrArg (· ≫ _) ((raisePlus A).map_comp _ _).symm

end Diagrams

section Scheme

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. For the diagram of rings of `X` the comparison is
`levelsComparison`. -/
theorem diagramComparison_levels [Smooth f]
    (hD : ChartSite.SurjectivePrecision (C := Chart f) (levelFunctor f N k)) :
    diagramComparison (C := Chart f) (levelFunctor f N k) hD =
      EtaleNorm.levelsComparison f N k := by
  refine Iso.ext (EtaleNorm.levelsComparison_unique f N k _ ?_)
  let ι := DerivedCategory.Plus.ι (C := ModuleCat.{u + 1} A)
  exact (ι.map_comp _ _).symm.trans (congrArg ι.map
    (diagramComparison_strings (C := Chart f) (levelFunctor f N k) hD))

end Scheme

end Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality
