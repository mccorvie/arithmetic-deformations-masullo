module

public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Projection

/-!
# A strict map on the site nerve of a smooth affine

Paper: Complete I.3.5.1.1, p. 98. The site residue and the projection
onto the whole affine form a map of cosimplicial commutative algebras
whose underlying derived map is the fixed affine comparison.
-/


public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.Complete.UncompletedCrystalline

open DerivedCategory (Q)
open Masullo.ADIV.PrimeComparison

open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q)


local notation "X(" R ")" => smoothSpec.obj (op R)
variable (R : SmoothZ)


local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))
local notation "B" => Hab.common habiroData R

private theorem chartSplits (Y : SmSch) :
    ChartResolutionWith Y (SiteProduct.model Y) True := by
  obtain ⟨F,a,i,h,b,d,t,ha,hs,ht,he⟩ := chartRealize_resolution_split Y (SiteProduct.model Y)
  exact ⟨F,a,i,h,b,d,t,ha,fun k _ => hs k,ht,he⟩

/-- A strict projection that realizes the specified affine comparison. -/
theorem strictSite :
    ∃ f : siteNerve X(R) ⟶ B, IsIso (Q.map (Amap f)) ∧
      Q.map (Amap f) = (siteCochains X(R)).hom ≫ (affineIso R).hom := by
  obtain ⟨u, hu⟩ := strict_chart_projection X(R) (SiteProduct.model X(R))
    (chartSplits X(R)) (op (ChartSite.AffineEtale.whole R.obj))
  let f : siteNerve X(R) ⟶ B := geometricBar X(R) ≫ u
  have hf : Q.map (Amap f) = (siteCochains X(R)).hom ≫ (affineIso R).hom := by
    refine ((AC ⋙ Q).map_comp (geometricBar X(R)) u).trans ?_
    erw [hu, affineIso_hom, ← Category.assoc (siteCochains X(R)).hom, comparison_bar,
      Category.assoc]
    rfl
  refine ⟨f, ?_, hf⟩
  rw [hf]
  exact IsIso.comp_isIso' (siteCochains X(R)).isIso_hom (affineIso R).isIso_hom

end Masullo.Complete.EInfinity.AbsoluteTaylor
