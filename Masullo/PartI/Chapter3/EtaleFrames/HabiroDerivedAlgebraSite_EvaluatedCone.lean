module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Identify

/-!
# A single limiting cone realizing every affine evaluation

Paper: Complete I.2.1.2.1, pp. 55–56. The resolution comparison on labelled
charts determines all legs on the original category of affine étale charts.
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
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))
variable (Y : SmSch) (M : HyperModel ⊥ (chartRule Y))
local notation "I" => Y.obj.AffineEtaleᵒᵖ
local notation "AF" => (Descent.chartRings Y ⋙ commonFamily)
local notation "T" => (etaleRings Y ⋙ commonFamily)
local notation "L" => (projection (etaleRings Y))
local notation "r" => (restrictBar L T)

/-- Projection of a cone to the algebra of an affine chart. -/
@[expose] def chartLeg (c : join Δ[0] (nerve I) ⟶ (DH).obj)
    (h : join.inr _ _ ≫ c = allChartDiagram Y) (W : I) :
    HomotopyCategory.mk (tip c) ⟶ valA ((AF).obj W) :=
  leg (U).functor (F := AF) c h W

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The chart comparison has a single
cone of commutative algebras inducing all the named projections. -/
theorem evaluated_chart_cone :
    ∃ (c : join Δ[0] (nerve I) ⟶ (DH).obj) (h : join.inr _ _ ≫ c = allChartDiagram Y)
      (φ : HomotopyCategory.mk (chartValue Y) ⟶ HomotopyCategory.mk (tip c)),
      IsLimitCone c ∧ IsIso φ ∧ ∀ W : I,
        (forgetA).map (φ ≫ chartLeg Y c h W) ≫ (barIso ((AF).obj W)).inv =
          (chartIdentification Y M).hom ≫ evaluate Y M W := by
  obtain ⟨G, u, π, hu, ⟨hL⟩, hr, hb, hv⟩ := chartRealize_projections Y M
  let z := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  let e := z.trans (ULift.equivalence : _ ≌ ULift.{1} (SmallModel.{0} I))
  let a : AF ⟶ e.functor ⋙ ULift.downFunctor ⋙ G :=
    (Functor.isoWhiskerRight z.unitIso AF).hom ≫ Functor.whiskerLeft z.functor u
  have ha : ∀ i, IsIso (Q.map (Amap (a.app i))) := by
    intro i
    have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hu (z.functor.obj i))
    have hj : IsIso (Q.map (Amap ((AF).map (z.unitIso.hom.app i)))) :=
      (AC ⋙ Q).map_isIso _
    have he : Q.map (Amap (a.app i)) = Q.map (Amap ((AF).map (z.unitIso.hom.app i))) ≫
        Q.map (Amap (u.app (z.functor.obj i))) := (AC ⋙ Q).map_comp _ _
    rw [he]
    exact IsIso.comp_isIso' hj hi
  obtain ⟨c, h, ψ, hc, hψ, hleg⟩ :=
    cone_from_resolution G ⟨bar T, π⟩ hL hr hb e AF a ha
  have := (DH).property
  have hi : IsIso (res r) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mp (labels_equivalence Y)
  have hi' : IsIso (Q.map (Amap r)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (restrictBar_quasiIso _ _ (Masullo.ADII.Site.ChartLabels.filtered (etaleRings Y)))
  let iR := @asIso _ _ _ _ _ hi
  refine ⟨c, h, iR.inv ≫ ψ, hc, IsIso.comp_isIso' iR.isIso_inv hψ, ?_⟩
  intro W
  let j := z.functor.obj W
  let b : Label (etaleRings Y) :=
    ⟨j, (generatingSets_filtered ((etaleRings Y).obj j)).nonempty.some⟩
  obtain ⟨K, v, hv₁, hv₂⟩ := hv b
  let V := (forgetGenerators Y).obj b
  let g := (AF).map (z.unitIso.hom.app W)
  have hg : IsIso g := (AF).map_isIso _
  rw [chartIdentification_hom]
  refine identify_projection r (π.app j) g (u.app j) v
    ((iR.inv ≫ ψ) ≫ chartLeg Y c h W) (chartRealize Y M).hom
    (evaluate Y M W) (evaluate Y M V) hi' hg hv₁ ?_ hv₂
    (evaluation_natural Y M (z.unitIso.hom.app W))
  erw [Category.assoc iR.inv, Category.assoc iR.inv,
    Iso.hom_inv_id_assoc iR]
  rw [Category.assoc]
  exact hleg W

end Masullo.Complete.EInfinity.HabiroFamily
