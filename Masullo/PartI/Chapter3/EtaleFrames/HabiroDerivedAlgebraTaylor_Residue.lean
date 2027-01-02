module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Limit
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Geometric

/-!
# Residue and substitution after Taylor completion

Paper: Complete I.3.2.1.4, p. 85. The coherent limit of the power
quotients realizes the derived Taylor functor on the site and chart
complexes. This computation also specifies its action on the site map.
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

section
variable {X Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro}

/-- The underlying complex of the algebra limit of the power quotients. -/
def taylorIdentification (hX : ∀ a, IsSMulRegular (X.obj a) H) :
    (forgetA).obj (valA (taylorNerveLimit X)) ≅ (Taylor).obj (Q.obj (A X)) :=
  (barIso (taylorNerveLimit X)).symm ≪≫ (taylorNerveIso hX).symm

theorem taylorIdentification_hom (hX : ∀ a, IsSMulRegular (X.obj a) H) :
    (taylorIdentification hX).hom =
      (barIso (taylorNerveLimit X)).inv ≫ (taylorNerveIso hX).inv := (rfl)

theorem taylorIdentification_natural (hX : ∀ a, IsSMulRegular (X.obj a) H)
    (hY : ∀ a, IsSMulRegular (Y.obj a) H) (f : X ⟶ Y) :
    (forgetA).map (res (taylorMap f)) ≫ (taylorIdentification hY).hom =
      (taylorIdentification hX).hom ≫ (Taylor).map (Q.map (Amap f)) := by
  apply (cancel_epi (barIso (taylorNerveLimit X)).hom).mp
  apply (cancel_mono (taylorNerveIso hY).hom).mp
  dsimp only [taylorIdentification, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, barIso_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, ← taylorNerveIso_natural hX hY, Iso.inv_hom_id_assoc]

end

variable (Y : SmSch)

/-- The site-to-chart edge on the full towers of cosimplicial algebras. -/
@[expose] def taylorResidue :
    Edge (algebraOf U (taylorNerveLimit (siteNerve Y)))
      (algebraOf U (taylorNerveLimit (chartNerve Y))) :=
  algebraMapOf U (taylorMap (geometricBar Y))

theorem taylorResidue_equivalence : (taylorResidue Y).IsEquivalence := by
  apply edge_of_iso
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  apply taylorMap_quasiIso (siteNerve_regular Y) (chartNerve_regular Y)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  have := (DH).property
  have hr : IsIso (res (geometricBar Y)) := by
    have h := residue_equivalence Y
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at h
    exact h
  apply (isIso_comp_right_iff _ (barIso (chartNerve Y)).hom).mp
  rw [← barIso_natural]
  infer_instance

/-- Identification with derived completion of the crystalline site complex. -/
def taylorSite :
    (forgetA).obj (valA (taylorNerveLimit (siteNerve Y))) ≅
      (Taylor).obj ((ιD).obj (cohomology Y)) :=
  taylorIdentification (siteNerve_regular Y) ≪≫ (Taylor).mapIso (siteCochains Y)

theorem taylorSite_hom :
    (taylorSite Y).hom =
      (taylorIdentification (siteNerve_regular Y)).hom ≫ (Taylor).map (siteCochains Y).hom :=
  (rfl)

variable (B : HyperModel ⊥ (chartRule Y))

/-- Identification with derived completion of sections of the affine rule. -/
def taylorChart :
    (forgetA).obj (valA (taylorNerveLimit (chartNerve Y))) ≅ (Taylor).obj B.sections :=
  taylorIdentification (chartNerve_regular Y) ≪≫ (Taylor).mapIso (chartRealize Y B)

theorem taylorChart_hom :
    (taylorChart Y B).hom =
      (taylorIdentification (chartNerve_regular Y)).hom ≫ (Taylor).map (chartRealize Y B).hom :=
  (rfl)

theorem taylorResidue_sections :
    (forgetA).map (homMk (taylorResidue Y)) ≫ (taylorChart Y B).hom =
      (taylorSite Y).hom ≫ (Taylor).map (SiteMultiplication.e Y B).hom := by
  dsimp only [taylorResidue, taylorChart, taylorSite, Iso.trans_hom, Functor.mapIso_hom]
  erw [← Category.assoc, taylorIdentification_natural (siteNerve_regular Y)
    (chartNerve_regular Y), Category.assoc, ← Functor.map_comp, Category.assoc _ ((Taylor).map (siteCochains Y).hom),
    ← Functor.map_comp, comparison_bar]
  rfl

end Masullo.Complete.EInfinity.HabiroFamily
