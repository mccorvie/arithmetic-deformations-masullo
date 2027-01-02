module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Geometric

/-!
# Maps of algebras to the individual charts

Paper: Complete I.2.1.2.1, pp. 55–56. The resolution of an affine projection is a
cospan in actual cosimplicial algebras. Its right arrow becomes invertible in
the quasicategory of commutative algebras.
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


/-- A cospan with one inverted arrow gives a morphism with the prescribed underlying map. -/
theorem realize_span {X Y T : Nerve} (u : X ⟶ T) (v : Y ⟶ T)
    (hv : IsIso (Q.map (Amap v))) (d : Q.obj (CosimplicialCup.A X) ⟶ Q.obj (CosimplicialCup.A Y))
    (hd : Q.map (Amap u) = d ≫ Q.map (Amap v)) :
    ∃ f : Edge (algebraOf U X) (algebraOf U Y),
      (barIso X).hom ≫ (forgetA).map (homMk f) = d ≫ (barIso Y).hom := by
  have := (TotalLoc.derivedAlgebras HH).property
  have hi : IsIso (res v) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mp (edge_of_iso v hv)
  obtain ⟨f, hf⟩ := SSet.HomotopyCategory.homMk_surjective ((res u) ≫ inv (res v))
  refine ⟨f, ?_⟩
  apply (cancel_mono ((forgetA).map (res v))).mp
  erw [hf, Category.assoc, ← Functor.map_comp, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, barIso_natural, hd, Category.assoc, Category.assoc d, barIso_natural]

variable (Y : SmSch) (M : HyperModel ⊥ (chartRule Y)) (W : Y.obj.AffineEtaleᵒᵖ)
local notation "B" => Functor.obj (Descent.chartRings Y) W

/-- The projection to any affine étale chart is a map of coherent algebras,
with the required underlying evaluation. -/
theorem chart_projection :
    ∃ f : Edge (chartValue Y) (algebraOf U (commonFamily.obj B)),
      (forgetA).map (homMk f) ≫ (barIso (commonFamily.obj B)).inv =
        (chartIdentification Y M).hom ≫ evaluate Y M W := by
  obtain ⟨T, u, v, hv, he⟩ := chartNerve_projection Y M W
  obtain ⟨f, hf⟩ := realize_span u v hv ((chartRealize Y M).hom ≫ evaluate Y M W)
    (he.trans (Category.assoc _ _ _).symm)
  refine ⟨f, ?_⟩
  apply (cancel_epi (barIso (chartNerve Y)).hom).mp
  rw [chartIdentification_hom]
  erw [← Category.assoc, hf, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc (barIso (chartNerve Y)).inv, Iso.hom_inv_id_assoc]

end Masullo.Complete.EInfinity.HabiroFamily
