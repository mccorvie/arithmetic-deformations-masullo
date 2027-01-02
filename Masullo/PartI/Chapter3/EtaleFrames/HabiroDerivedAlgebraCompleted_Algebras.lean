module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Naturality
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraPowers_Etale
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Specified

/-!
# The two completed diagrams and their algebra comparison

Paper: Complete I.3.2.1.4, p. 85. Compute the two algebra structures
by separate diagrams of completed cosimplicial algebras. The site diagram
uses the structure sheaf on the presentations. The étale diagram uses
the completed common algebras on all affine charts.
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

variable (X : SmSch)

/-- Diagram of locally completed algebras on the small étale site. -/
@[expose] def omegaDiagram : nerve X.obj.AffineEtaleᵒᵖ ⟶ (DH).obj :=
  nerveMap (Descent.chartRings X ⋙ commonFamily ⋙ Completed.complete) ≫ (U).functor

/-- The first arrow is residue and substitution after completing each
entry of the diagram. -/
@[expose] def completedResidue : Σq X ⟶ Ω X :=
  SiteMultiplication.barMap
    (Functor.whiskerRight (substitutionMap (etaleRings X)) Completed.complete)

/-- The second arrow commutes completion with the full diagram. -/
def omegaFromTower : taylorNerveLimit (chartNerve X) ≅ Ω X :=
  Completed.completedIso (baseCharts X)

/-- Moving completion through the site diagram. -/
def siteFromTower : taylorNerveLimit (siteNerve X) ≅ Σq X :=
  Completed.completedIso (baseSite X)

theorem siteFromTower_unit : taylorNerveUnit (siteNerve X) ≫ (siteFromTower X).hom =
    SiteMultiplication.barMap (Completed.unit (baseSite X)) :=
  Completed.completedIso_unit (baseSite X)

theorem omegaFromTower_unit : taylorNerveUnit (chartNerve X) ≫ (omegaFromTower X).hom =
    SiteMultiplication.barMap (Completed.unit (baseCharts X)) :=
  Completed.completedIso_unit (baseCharts X)

theorem completedResidue_square :
    taylorMap (geometricBar X) ≫ (omegaFromTower X).hom =
      (siteFromTower X).hom ≫ completedResidue X :=
  Completed.completedIso_natural (substitutionMap (etaleRings X))

theorem completed_site_algebra :
    ∃ d : join Δ[0] (nerve (ULift.{1} (Label (etaleRings X)))) ⟶ (DH).obj,
      join.inr _ _ ≫ d = totalDiagram ((baseSite X) ⋙ Completed.complete) ∧
        apex d = algebraOf U (Σq X) ∧ IsLimitCone d := by
  obtain ⟨c, hv, hc, h⟩ := algebraCone_exists ((baseSite X) ⋙ Completed.complete)
  have := (DH).property
  apply limit_with_base hc h
  rw [hv]
  exact ⟨Iso.refl _⟩

theorem omega_algebra :
    ∃ d : join Δ[0] (nerve X.obj.AffineEtaleᵒᵖ) ⟶ (DH).obj,
      join.inr _ _ ≫ d = omegaDiagram X ∧ apex d = algebraOf U (Ω X) ∧ IsLimitCone d := by
  let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  let V := etaleRings X ⋙ commonFamily ⋙ Completed.complete
  let W := Descent.chartRings X ⋙ commonFamily ⋙ Completed.complete
  refine limit_from_small V W (e.trans ULift.equivalence) ?_ _ ?_
  · exact Functor.isoWhiskerRight e.unitIso.symm W
  · have := (DH).property
    have h := edge_of_iso _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (restrictBar_quasiIso (projection (etaleRings X)) V
        (Masullo.ADII.Site.ChartLabels.filtered (etaleRings X))))
    exact ⟨(nonempty_iso_mk_iff.mpr ⟨_, h⟩).some.symm⟩

end Masullo.Complete.EInfinity.HabiroFamily
