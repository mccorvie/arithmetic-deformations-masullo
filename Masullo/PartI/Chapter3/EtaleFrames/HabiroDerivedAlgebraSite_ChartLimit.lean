module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Resolution
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Geometric
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexVertex

/-!
# Limit over all affine étale charts

Paper: Complete I.2.1.2.1, pp. 55–56. Changing from the small model and forgetting
generator labels each preserves the specified coherent algebra.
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


open SectionLimit
local notation "DH" => TotalLoc.derivedAlgebras HH

section Small
variable {J : Type} [SmallCategory J] {A : Type 1} [Category.{0} A]

theorem limit_from_small (F : J ⥤ Nerve) (S : A ⥤ Nerve)
    (e : A ≌ ULift.{1} J) (h : e.functor ⋙ ULift.downFunctor ⋙ F ≅ S)
    (x : (DH).obj _⦋0⦌) (hx : Nonempty (HomotopyCategory.mk x ≅ valA (bar F))) :
    ∃ d : join Δ[0] (nerve A) ⟶ (DH).obj, join.inr _ _ ≫ d = nerveMap S ≫ (U).functor ∧
      apex d = x ∧ IsLimitCone d := by
  have := (DH).property
  obtain ⟨c, hc, hl, hb⟩ := algebraCone_exists F
  have hd := Reindex.nerve_limit e c hl
  refine Reindex.limit_with_base hd ?_ x ?_
  · rw [join.inr_map_assoc]
    exact (hb.pre (nerveMap e.functor)).trans ((Reindex.alike_nerve _ _ h).post (U).functor)
  · have he : apex (join.map (𝟙 Δ[0]) (nerveMap e.functor) ≫ c) = apex c := by
      rw [apex, join.inl_map_assoc, Category.id_comp]
      rfl
    rw [he, hc]
    exact hx

end Small

variable (Y : SmSch)

/-- The algebra-valued diagram on all affine étale schemes over the given base. -/
@[expose] def allChartDiagram :
    nerve (Y.obj.AffineEtaleᵒᵖ) ⟶ (DH).obj :=
  nerveMap (Descent.chartRings Y ⋙ commonFamily) ≫ (U).functor

/-- Forgetting the finite generating sets preserves the bar algebra. -/
theorem labels_equivalence :
    (algebraMapOf U (restrictBar (projection (etaleRings Y))
      (etaleRings Y ⋙ commonFamily))).IsEquivalence :=
  edge_of_iso _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (restrictBar_quasiIso _ _ (Masullo.ADII.Site.ChartLabels.filtered (etaleRings Y))))

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The actual limit in the quasicategory
of commutative algebras over the entire affine étale category, with the vertex
on the right of the geometric comparison. -/
theorem chart_limit :
    ∃ d : join Δ[0] (nerve (Y.obj.AffineEtaleᵒᵖ)) ⟶ (DH).obj,
      join.inr _ _ ≫ d = allChartDiagram Y ∧ apex d = chartValue Y ∧ IsLimitCone d := by
  let e := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  refine limit_from_small (etaleRings Y ⋙ commonFamily) (Descent.chartRings Y ⋙ commonFamily)
    (e.trans ULift.equivalence) ?_ _ ?_
  · exact Functor.isoWhiskerRight e.unitIso.symm (Descent.chartRings Y ⋙ commonFamily)
  · have := (DH).property
    exact ⟨(nonempty_iso_mk_iff.mpr ⟨_, labels_equivalence Y⟩).some.symm⟩

end Masullo.Complete.EInfinity.HabiroFamily
