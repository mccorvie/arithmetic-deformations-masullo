module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Units

/-!
# Completed sections, étale hypercohomology and the power tower

Paper: Complete I.3.2.1.4, p. 85. The two displayed arrows come
from actual maps of cosimplicial algebras, including the inverse
to interchange of limits in the direction printed in the book.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.Complete.UncompletedCrystalline
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open Masullo.ADIV.PrimeComparison
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "U" => universal
local notation "forgetA" => algebraToDerived HH
local notation "valA" X:max => HomotopyCategory.mk (algebraOf U X)
local notation "res" f:max => homMk (algebraMapOf U f)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q)


open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "DH" => TotalLoc.derivedAlgebras HH
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))

local notation "Taylor" => taylorCompletionFunctor
local notation "ιD" => DerivedCategory.Plus.ι
open TaylorGlobal
local notation "cmp" => SiteMultiplication.charts

local notation "baseSite" X:max => completed (CrystallineSite.diagram X)
local notation "baseCharts" X:max =>
  (projection (etaleRings X) ⋙ etaleRings X ⋙ commonFamily)
local notation "Ω" X:max => bar ((baseCharts X) ⋙ Completed.complete)
local notation "Σq" X:max => bar ((baseSite X) ⋙ Completed.complete)


theorem algebraArrow_id (V : Nerve) : res (𝟙 V) = 𝟙 (valA V) := by
  have : IsIso (res (𝟙 V)) := algebraArrow_isIso (Iso.refl V)
  apply (cancel_epi (res (𝟙 V))).mp
  rw [algebraArrow_comp, Category.id_comp, Category.comp_id]

theorem algebraArrowIso_inv {V W : Nerve} (i : V ≅ W) :
    (algebraArrowIso i).inv = res i.inv := by
  apply (cancel_epi (algebraArrowIso i).hom).mp
  rw [Iso.hom_inv_id, algebraArrowIso_hom, algebraArrow_comp, Iso.hom_inv_id, algebraArrow_id]

variable (X : SmSch) (M : HabiroModel)

theorem omegaToTower_equivalence :
    (algebraMapOf U (omegaFromTower X).inv).IsEquivalence := by
  have := (DH).property
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← algebraArrowIso_inv]
  infer_instance

section

variable (B : HyperModel ⊥ (chartRule X)) (d : B.val ⟶ (M.model X).val)

theorem omegaToTower_completed (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).map (res (omegaFromTower X).inv) ≫
      (completedChartIdentification M X B d hd).hom ≫ etaleCompletion M X =
      (omegaUnderlying X M B d hd).hom := by
  rw [← omegaFromTower_completed, ← Category.assoc, ← Functor.map_comp,
    algebraArrow_comp, Iso.inv_hom_id, algebraArrow_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem completedResidue_tower (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).map (res (completedResidue X) ≫ res (omegaFromTower X).inv) ≫
      (completedChartIdentification M X B d hd).hom =
      (siteUnderlying X).hom ≫ (PairedSite.completedComparison cmp M X).hom := by
  have hv : res (completedResidue X) ≫ res (omegaFromTower X).inv =
      (algebraArrowIso (siteFromTower X)).inv ≫ homMk (taylorResidue X) := by
    apply (cancel_epi (algebraArrowIso (siteFromTower X)).hom).mp
    rw [← Category.assoc, ← completedResidue_algebra_square, Category.assoc,
      ← algebraArrowIso_inv, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [hv, Functor.map_comp, Category.assoc, taylorResidue_completed, ← Category.assoc]
  rw [← siteUnderlying_hom, ← Category.assoc, ← Functor.map_comp,
    ← algebraArrowIso_hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end

/-- Paper: Complete I.3.2.1.4, p. 85, c5. Both displayed arrows are
equivalences in the quasicategory of commutative algebras over ℋ.
The first is the site comparison. The second is inverse to the canonical
completion comparison. The comparison with the prescribed tower is over
all its levels, with the algebra limit computed by its projections. -/
theorem completed_algebra_comparisons :
    (algebraMapOf U (completedResidue X)).IsEquivalence ∧
    (algebraMapOf U (omegaFromTower X).inv).IsEquivalence ∧
    IsLimitCone (taylorAlgebraCone (chartNerve X)) ∧
    ∃ (B : HyperModel ⊥ (chartRule X)) (d : B.val ⟶ (M.model X).val)
      (hd : B.unit ≫ d = (M.model X).unit),
      (forgetA).map (res (completedResidue X)) ≫ (omegaUnderlying X M B d hd).hom =
        (siteUnderlying X).hom ≫ siteToOmega cmp M X ∧
      (forgetA).map (res (omegaFromTower X).inv) ≫
        (completedChartIdentification M X B d hd).hom ≫ etaleCompletion M X =
          (omegaUnderlying X M B d hd).hom ∧
      (forgetA).map (res (completedResidue X) ≫ res (omegaFromTower X).inv) ≫
        (completedChartIdentification M X B d hd).hom =
          (siteUnderlying X).hom ≫ (PairedSite.completedComparison cmp M X).hom ∧
      taylorTower.map (chartToEtale M X B d) ≫ (etalePowers M X B d hd).hom =
        (powerDiagramIso (chartNerve_regular X)).hom := by
  obtain ⟨B, d, hd⟩ := QOmegaAlgebra.Paired.resolve_to_etale M X
  exact ⟨completedResidue_equivalence X, omegaToTower_equivalence X,
    taylorAlgebraCone_limit (chartNerve X), B, d, hd, completedResidue_omega X M B d hd,
    omegaToTower_completed X M B d hd, completedResidue_tower X M B d hd,
    etalePowers_map M X B d hd⟩

end Masullo.Complete.EInfinity.HabiroFamily
