module

public import Masullo.PartI.Chapter2.Crystals.SiteMultiplication
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.TaylorNatural

/-!
# Regularity of the two bar diagrams before Taylor completion

Paper: Complete I.3.2.1.4, pp. 84–85. Ordinary quotients by powers of
h may be used for the reductions of these two cosimplicial algebras.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open PrimePower PrimePower.CosimplicialCup TaylorNatural
open scoped Simplicial

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

variable (Y : SmSch)

/-- The site bar uses completed finite presentations before it is reduced. -/
theorem siteNerve_regular (a : SimplexCategory) :
    IsSMulRegular ((siteNerve Y).obj a) H := by
  apply bar_regular (completed (diagram Y))
  intro ℓ b
  apply completed_regular (etaleRings Y)
  exact (Taylor.reduction ((stage ((etaleRings Y).obj ℓ.chart) ℓ.generators).blocks b.len)).left

/-- The affine bar uses the common colimit before it is reduced. -/
theorem chartNerve_regular (a : SimplexCategory) :
    IsSMulRegular ((chartNerve Y).obj a) H := by
  apply bar_regular (projection (etaleRings Y) ⋙ etaleRings Y ⋙ Hab.commonFunctor habiroData)
  intro ℓ b
  exact (taylorNerve_reduction ((etaleRings Y).obj ℓ.chart) b).left

end Masullo.Complete.EInfinity.HabiroFamily
