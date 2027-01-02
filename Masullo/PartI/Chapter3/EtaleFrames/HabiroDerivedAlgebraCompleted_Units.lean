module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Equivalences

/-!
# The completion morphisms in the two algebra realizations

Paper: Complete I.3.2.1.4, p. 85. The maps of cochains induced by
completion in every entry agree with the specified completion maps
on the site and on the étale side.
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


theorem taylorIdentification_unit {V : Nerve} (hV : ∀ a, IsSMulRegular (V.obj a) H) :
    (barIso V).hom ≫ (forgetA).map (res (taylorNerveUnit V)) ≫
      (taylorIdentification hV).hom = taylorCompletionUnit.app (Q.obj (A V)) := by
  rw [← Category.assoc, barIso_natural, Category.assoc, taylorIdentification_hom,
    Iso.hom_inv_id_assoc, ← taylorNerveIso_unit hV, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem algebra_unit {V W : Nerve} (hV : ∀ a, IsSMulRegular (V.obj a) H)
    (e : taylorNerveLimit V ≅ W) (u : V ⟶ W) (he : taylorNerveUnit V ≫ e.hom = u)
    {K L : DerivedCategory (ModuleCat.{0} Habiro)}
    (a : (forgetA).obj (valA W) ⟶ K) (v : Q.obj (A V) ⟶ L) (b : (Taylor).obj L ⟶ K)
    (ha : (forgetA).map (res e.hom) ≫ a = (taylorIdentification hV).hom ≫ (Taylor).map v ≫ b) :
    (barIso V).hom ≫ (forgetA).map (res u) ≫ a =
      v ≫ taylorCompletionUnit.app L ≫ b := by
  have ht : v ≫ taylorCompletionUnit.app L = taylorCompletionUnit.app _ ≫ (Taylor).map v :=
    taylorCompletionUnit.naturality v
  rw [← he, ← algebraArrow_comp, Functor.map_comp, Category.assoc, ha,
    ← Category.assoc v, ht, ← taylorIdentification_unit hV]
  simp only [Category.assoc]

variable (X : SmSch)

theorem siteUnderlying_unit :
    (barIso (siteNerve X)).hom ≫
      (forgetA).map (res (SiteMultiplication.barMap (Completed.unit (baseSite X)))) ≫
        (siteUnderlying X).hom =
      (siteCochains X).hom ≫ (ιD).map (completionMap X) := by
  have h : taylorCompletionUnit.app ((ιD).obj (cohomology X)) ≫ (completedSiteUnitIso X).inv =
      (ιD).map (completionMap X) := by
    rw [← completedSiteUnitIso_unit, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← h]
  apply algebra_unit (siteNerve_regular X) (siteFromTower X) _ (siteFromTower_unit X)
  rw [siteUnderlying_hom, completedSiteIdentification_hom, taylorSite_hom, Category.assoc]

variable (M : HabiroModel) (B : HyperModel ⊥ (chartRule X)) (d : B.val ⟶ (M.model X).val)

theorem omegaUnderlying_unit (hd : B.unit ≫ d = (M.model X).unit) :
    (barIso (chartNerve X)).hom ≫
      (forgetA).map (res (SiteMultiplication.barMap (Completed.unit (baseCharts X)))) ≫
        (omegaUnderlying X M B d hd).hom =
      chartToEtale M X B d ≫ taylorCompletionUnit.app (M.sections X) ≫ etaleCompletion M X := by
  apply algebra_unit (chartNerve_regular X) (omegaFromTower X) _ (omegaFromTower_unit X)
  rw [omegaUnderlying_hom, omegaIdentification_hom, completedChartIdentification_map,
    Category.assoc]

theorem omegaFromTower_completed (hd : B.unit ≫ d = (M.model X).unit) :
    (forgetA).map (res (omegaFromTower X).hom) ≫ (omegaUnderlying X M B d hd).hom =
      (completedChartIdentification M X B d hd).hom ≫ etaleCompletion M X := by
  rw [omegaUnderlying_hom, omegaIdentification_hom]

end Masullo.Complete.EInfinity.HabiroFamily
