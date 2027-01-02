module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_EvaluatedCone
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexPrescribed
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Affine

/-!
# The named geometric comparison as a limit of commutative algebras

Paper: Complete I.2.1.2.1, pp. 55–56. Every projection of a single cone with
the indicated vertex realizes the specified evaluation. The functor on the base is
the Habiro family on all affine étale charts, with no chosen generators.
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


open SectionLimit.Reindex
local notation "DH" => TotalLoc.derivedAlgebras HH
variable (Y : SmSch) (M : HyperModel ⊥ (chartRule Y))
local notation "I" => Y.obj.AffineEtaleᵒᵖ
local notation "AF" => (Descent.chartRings Y ⋙ commonFamily)

/-- The very edge of the cone over a chart, with endpoints identified. -/
@[expose] def chartEdge (c : join Δ[0] (nerve I) ⟶ (DH).obj)
    (h : join.inr _ _ ≫ c = allChartDiagram Y) (hx : tip c = chartValue Y) (W : I) :
    Edge (chartValue Y) (algebraOf U ((AF).obj W)) :=
  (proj c h (nerveEquiv.symm W)).ofEq hx
    (congrArg ((U).functor.app (op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm AF W))

theorem chartEdge_hom (c : join Δ[0] (nerve I) ⟶ (DH).obj)
    (h : join.inr _ _ ≫ c = allChartDiagram Y) (hx : tip c = chartValue Y) (W : I) :
    homMk (chartEdge Y c h hx W) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ chartLeg Y c h W := by
  refine (homMk_cast hx
    (congrArg ((U).functor.app (op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm AF W))
    (proj c h (nerveEquiv.symm W)) (chartEdge Y c h hx W) ?_).symm
  exact (Edge.ofEq_edge (proj c h (nerveEquiv.symm W)) hx
    (congrArg ((U).functor.app (op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm AF W))).symm

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The actual limit of the diagram of affine
algebras, with the specified vertex and simultaneously prescribed evaluations. -/
theorem specified_chart_limit :
    ∃ (d : join Δ[0] (nerve I) ⟶ (DH).obj) (h : join.inr _ _ ≫ d = allChartDiagram Y)
      (hx : tip d = chartValue Y),
      IsLimitCone d ∧ ∀ W : I,
        (forgetA).map (homMk (chartEdge Y d h hx W)) ≫ (barIso ((AF).obj W)).inv =
          (chartIdentification Y M).hom ≫ evaluate Y M W := by
  have := (DH).property
  obtain ⟨c, hc, φ, hl, hi, he⟩ := evaluated_chart_cone Y M
  obtain ⟨d, hd, hx, hlim, hleg⟩ := prescribed hl hc (chartValue Y) φ hi
  refine ⟨d, hd, hx, hlim, fun W => ?_⟩
  have h : homMk (chartEdge Y d hd hx W) = φ ≫ chartLeg Y c hc W := by
    rw [chartEdge_hom]
    unfold chartLeg Reindex.leg
    erw [← Category.assoc, hleg, Category.assoc]
    rfl
  rw [h, he]

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The source algebra is computed
independently by the completed systems of rings of the q-crystalline site. -/
theorem completed_site_limit :
    ∃ d : join Δ[0] (nerve (ULift.{1} (Label (etaleRings Y)))) ⟶ (DH).obj,
      join.inr _ _ ≫ d = totalDiagram (completed (CrystallineSite.diagram Y)) ∧
        apex d = siteValue Y ∧ IsLimitCone d := by
  obtain ⟨c, hv, hc, h⟩ := algebraCone_exists (completed (CrystallineSite.diagram Y))
  have := (DH).property
  apply limit_with_base hc h
  rw [hv]
  exact ⟨Iso.refl _⟩

/-- The comparison in commutative algebras is the geometric map, simultaneously
on the limit and at each affine étale chart. -/
theorem geometric_limit_comparison :
    ∃ (d : join Δ[0] (nerve I) ⟶ (DH).obj) (h : join.inr _ _ ≫ d = allChartDiagram Y)
      (hx : tip d = chartValue Y),
      IsLimitCone d ∧ (residue Y).IsEquivalence ∧
      (siteIdentification Y).inv ≫ (forgetA).map (homMk (residue Y)) ≫
        (chartIdentification Y M).hom =
        (rawIso Y).hom ≫ rawBarChange.hom.app (op Y) ≫ (allAffineSectionsIso Y M).hom ∧
      ∀ W : I, (forgetA).map (homMk (residue Y) ≫ homMk (chartEdge Y d h hx W)) ≫
        (barIso ((AF).obj W)).inv =
          (siteIdentification Y).hom ≫ (SiteMultiplication.e Y M).hom ≫ evaluate Y M W := by
  obtain ⟨d, h, hx, hl, he⟩ := specified_chart_limit Y M
  obtain ⟨hi, hr, -⟩ := geometric_comparison Y M
  refine ⟨d, h, hx, hl, hi, hr, fun W => ?_⟩
  rw [Functor.map_comp, Category.assoc, he]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ evaluate Y M W) (residue_sections Y M)).trans (Category.assoc _ _ _))

end Masullo.Complete.EInfinity.HabiroFamily
