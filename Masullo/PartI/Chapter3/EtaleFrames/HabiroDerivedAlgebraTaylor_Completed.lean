module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Labels
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonGlobal

/-!
# The algebra comparison and the prescribed maps of completed sections

Paper: Complete I.3.2.1.4, p. 85. Match the map of coherent algebras to
completed site sections, the Taylor tower for étale sections, and the
étale hypercohomology of the completed rule.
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

variable (M : HabiroModel) (X : SmSch) (B : HyperModel ⊥ (chartRule X))

/-- The comparison for the canonical completion of the site sheaf.
This depends only on the completion map and its reduction test. -/
def completedSiteUnitIso :
    (ιD).obj (completedSiteCohomology X) ≅ (Taylor).obj ((ιD).obj (cohomology X)) :=
  @asIso _ _ _ _ _ (isIso_taylorCompletionUnit_app (completedSiteCohomology_isCompletion X).1) ≪≫
    (@asIso _ _ _ _ _
      (isIso_taylorCompletionFunctor_map (completedSiteCohomology_isCompletion X).2)).symm

theorem completedSiteUnitIso_unit :
    (ιD).map (completionMap X) ≫ (completedSiteUnitIso X).hom =
      taylorCompletionUnit.app ((ιD).obj (cohomology X)) := by
  let c := (ιD).map (completionMap X)
  have := isIso_taylorCompletionFunctor_map (completedSiteCohomology_isCompletion X).2
  have hc : c ≫ taylorCompletionUnit.app _ =
      taylorCompletionUnit.app _ ≫ (Taylor).map c := taylorCompletionUnit.naturality c
  change c ≫ taylorCompletionUnit.app _ ≫ inv ((Taylor).map c) = _
  rw [← Category.assoc, hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem completedSiteUnitIso_to_etale :
    (completedSiteUnitIso X).hom ≫ (Taylor).map (siteToEtale cmp M X) =
      (PairedSite.completedComparison cmp M X).hom := by
  exact (Category.assoc _ _ _)

/-- The site algebra computes sections of the completed structure sheaf. -/
def completedSiteIdentification :
    (forgetA).obj (valA (taylorNerveLimit (siteNerve X))) ≅
      (ιD).obj (completedSiteCohomology X) :=
  taylorSite X ≪≫ (completedSiteUnitIso X).symm

theorem completedSiteIdentification_hom :
    (completedSiteIdentification X).hom =
      (taylorSite X).hom ≫ (completedSiteUnitIso X).inv := (rfl)

variable (d : B.val ⟶ (M.model X).val)

theorem to_etale_after_completion (hd : B.unit ≫ d = (M.model X).unit) : IsIso ((Taylor).map (Q.map (limMap d))) := by
  apply (isIso_comp_left_iff ((Taylor).map (SiteMultiplication.e X B).hom) _).mp
  erw [← Functor.map_comp, residue_to_etale M X B d hd]
  exact isIso_taylorCompletionFunctor_map (siteToEtale_reduction cmp M X)

/-- The chart algebra computes completion of the given étale value by
the specific image of the map between the two resolutions. -/
def completedChartIdentification (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).obj (valA (taylorNerveLimit (chartNerve X))) ≅ (Taylor).obj (M.sections X) :=
  taylorChart X B ≪≫ @asIso _ _ _ _ _ (to_etale_after_completion M X B d hd)

theorem completedChartIdentification_hom (hd : B.unit ≫ d = (M.model X).unit) :
    (completedChartIdentification M X B d hd).hom =
      (taylorChart X B).hom ≫ (Taylor).map (Q.map (limMap d)) := (rfl)

/-- The same algebra computes sections of the completed rule, via the literal
comparison from the Milnor complex to the limit of the chart complexes. -/
def omegaIdentification (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).obj (valA (taylorNerveLimit (chartNerve X))) ≅ (etaleOmega M X).sections :=
  completedChartIdentification M X B d hd ≪≫ @asIso _ _ _ _ _ (etaleCompletion_isIso M X)

theorem omegaIdentification_hom (hd : B.unit ≫ d = (M.model X).unit) :
    (omegaIdentification M X B d hd).hom =
      (completedChartIdentification M X B d hd).hom ≫ etaleCompletion M X := (rfl)

theorem taylorResidue_completed (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).map (homMk (taylorResidue X)) ≫ (completedChartIdentification M X B d hd).hom =
      (completedSiteIdentification X).hom ≫ (PairedSite.completedComparison cmp M X).hom := by
  dsimp only [completedChartIdentification, completedSiteIdentification, Iso.trans_hom,
    Iso.symm_hom, asIso_hom]
  erw [← Category.assoc, taylorResidue_sections X B, Category.assoc, ← Functor.map_comp,
    residue_to_etale M X B d hd, ← completedSiteUnitIso_to_etale, Category.assoc,
    Iso.inv_hom_id_assoc]
  rfl

theorem taylorResidue_omega (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).map (homMk (taylorResidue X)) ≫ (omegaIdentification M X B d hd).hom =
      (completedSiteIdentification X).hom ≫ siteToOmega cmp M X := by
  change _ ≫ (completedChartIdentification M X B d hd).hom ≫ etaleCompletion M X = _
  rw [← Category.assoc, taylorResidue_completed, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.HabiroFamily
