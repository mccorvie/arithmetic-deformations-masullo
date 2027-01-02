module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Algebras

/-!
# Multiplicative comparisons for the two completed diagrams

Paper: Complete I.3.2.1.4, p. 85. Both equivalences are induced by
arrows of cosimplicial algebras. Forgetting the algebra structures
gives the named comparisons in the derived category.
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


theorem algebraArrow_comp {V W Z : Nerve} (f : V ⟶ W) (g : W ⟶ Z) :
    res f ≫ res g = res (f ≫ g) :=
  homMk_comp_homMk (((nerve.nonempty_compStruct_iff f g _).2 rfl).some.map (U).functor)

theorem algebraArrow_isIso {V W : Nerve} (i : V ≅ W) :
    IsIso (res i.hom) := by
  have := (DH).property
  rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  apply edge_of_iso
  change IsIso ((AC ⋙ Q).map i.hom)
  infer_instance

/-- The algebra isomorphism obtained by interchanging the two limits. -/
def algebraArrowIso {V W : Nerve} (i : V ≅ W) : valA V ≅ valA W :=
  @asIso _ _ _ _ _ (algebraArrow_isIso i)

theorem algebraArrowIso_hom {V W : Nerve} (i : V ≅ W) :
    (algebraArrowIso i).hom = res i.hom := (rfl)

variable (X : SmSch)

theorem completedResidue_algebra_square :
    homMk (taylorResidue X) ≫ (algebraArrowIso (omegaFromTower X)).hom =
      (algebraArrowIso (siteFromTower X)).hom ≫ res (completedResidue X) := by
  rw [algebraArrowIso_hom, algebraArrowIso_hom, taylorResidue, algebraArrow_comp,
    algebraArrow_comp, completedResidue_square]

theorem completedResidue_equivalence :
    (algebraMapOf U (completedResidue X)).IsEquivalence := by
  have := (DH).property
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have h := taylorResidue_equivalence X
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at h
  apply (isIso_comp_left_iff (algebraArrowIso (siteFromTower X)).hom _).mp
  rw [← completedResidue_algebra_square]
  infer_instance

theorem omegaFromTower_equivalence :
    (algebraMapOf U (omegaFromTower X).hom).IsEquivalence := by
  have := (DH).property
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact algebraArrow_isIso _

/-- The underlying realization of the first, independently completed, diagram. -/
def siteUnderlying :
    (forgetA).obj (valA (Σq X)) ≅ (ιD).obj (completedSiteCohomology X) :=
  ((forgetA).mapIso (algebraArrowIso (siteFromTower X))).symm ≪≫ completedSiteIdentification X

variable (M : HabiroModel) (B : HyperModel ⊥ (chartRule X)) (d : B.val ⟶ (M.model X).val)

/-- The underlying realization of the second, independently completed, diagram. -/
def omegaUnderlying (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).obj (valA (Ω X)) ≅ (etaleOmega M X).sections :=
  ((forgetA).mapIso (algebraArrowIso (omegaFromTower X))).symm ≪≫ omegaIdentification M X B d hd

theorem siteUnderlying_hom :
    (forgetA).map (res (siteFromTower X).hom) ≫ (siteUnderlying X).hom =
      (completedSiteIdentification X).hom := by
  rw [← algebraArrowIso_hom]
  exact Iso.hom_inv_id_assoc ((forgetA).mapIso (algebraArrowIso (siteFromTower X))) _

theorem omegaUnderlying_hom (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).map (res (omegaFromTower X).hom) ≫ (omegaUnderlying X M B d hd).hom =
      (omegaIdentification M X B d hd).hom := by
  rw [← algebraArrowIso_hom]
  exact Iso.hom_inv_id_assoc ((forgetA).mapIso (algebraArrowIso (omegaFromTower X))) _

theorem completedResidue_omega (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).map (res (completedResidue X)) ≫ (omegaUnderlying X M B d hd).hom =
      (siteUnderlying X).hom ≫ siteToOmega cmp M X := by
  apply (cancel_epi ((forgetA).map (algebraArrowIso (siteFromTower X)).hom)).mp
  rw [← Category.assoc, ← Functor.map_comp, ← completedResidue_algebra_square,
    Functor.map_comp, Category.assoc, algebraArrowIso_hom, omegaUnderlying_hom,
    ← Category.assoc _ (siteUnderlying X).hom, algebraArrowIso_hom,
    siteUnderlying_hom, taylorResidue_omega]

end Masullo.Complete.EInfinity.HabiroFamily
