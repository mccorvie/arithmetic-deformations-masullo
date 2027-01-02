module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Alternating

/-!
# The geometric comparison in commutative algebras

Paper: Complete I.2.1.2.1, pp. 55–56. Residue and substitution yield a map of the
actual cosimplicial algebras. Its coherent limit gives the named comparison
with the total site, for every chart hypermodel.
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


variable (Y : SmSch)

local notation "ιD" => DerivedCategory.Plus.ι

/-- The coherent algebra obtained from the site bar construction. -/
@[expose] def siteValue : (TotalLoc.derivedAlgebras HH).obj _⦋0⦌ :=
  algebraOf U (siteNerve Y)

/-- The coherent algebra obtained from the bar on all affine charts. -/
@[expose] def chartValue : (TotalLoc.derivedAlgebras HH).obj _⦋0⦌ :=
  algebraOf U (chartNerve Y)

/-- The actual residue and substitution morphism in commutative algebras. -/
@[expose] def residue : Edge (siteValue Y) (chartValue Y) :=
  algebraMapOf U (geometricBar Y)

theorem residue_equivalence : (residue Y).IsEquivalence :=
  ((U).equivalence_iff HabiroFamily.normalization (geometricBar Y)).mpr (geometricBar_quasiIso Y)

/-- Underlying identification with derived sections of the site. -/
def siteIdentification :
    (forgetA).obj (.mk (siteValue Y)) ≅ (ιD).obj (cohomology Y) :=
  (barIso (siteNerve Y)).symm ≪≫ siteCochains Y

variable (M : HyperModel ⊥ (chartRule Y))

/-- Underlying identification with the given derived limit of affine values. -/
def chartIdentification :
    (forgetA).obj (.mk (chartValue Y)) ≅ M.sections :=
  (barIso (chartNerve Y)).symm ≪≫ chartRealize Y M

theorem chartIdentification_hom :
    (chartIdentification Y M).hom =
      (barIso (chartNerve Y)).inv ≫ (chartRealize Y M).hom := (rfl)

theorem residue_sections :
    (forgetA).map (homMk (residue Y)) ≫ (chartIdentification Y M).hom =
      (siteIdentification Y).hom ≫ (SiteMultiplication.e Y M).hom := by
  apply (cancel_epi (barIso (siteNerve Y)).hom).mp
  dsimp only [residue, chartIdentification, siteIdentification, Iso.trans_hom, Iso.symm_hom]
  erw [← Category.assoc, barIso_natural, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc (barIso (siteNerve Y)).inv, Iso.hom_inv_id_assoc]
  exact (comparison_bar Y M).symm

/-- Paper: Complete I.2.1.2.1, pp. 55–56, first line. The equivalence in the quasicategory
of commutative algebras realizes the specified geometric comparison, with the independent
products and units on its source and target. -/
theorem geometric_comparison :
    (residue Y).IsEquivalence ∧
      (siteIdentification Y).inv ≫ (forgetA).map (homMk (residue Y)) ≫
        (chartIdentification Y M).hom =
        (rawIso Y).hom ≫ rawBarChange.hom.app (op Y) ≫ (allAffineSectionsIso Y M).hom ∧
      Respects ((siteIdentification Y).inv ≫ (forgetA).map (homMk (residue Y)) ≫
        (chartIdentification Y M).hom) (μsite Y) (ηsite Y) (μcharts Y M) (ηcharts Y M) := by
  refine ⟨residue_equivalence Y, ?_, ?_⟩
  · rw [residue_sections, Iso.inv_hom_id_assoc, rawIso_sections]
  · rw [residue_sections, Iso.inv_hom_id_assoc]
    exact ⟨comparison_cup Y M, comparison_unit Y M⟩

end Masullo.Complete.EInfinity.HabiroFamily
