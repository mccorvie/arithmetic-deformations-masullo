module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDifferential_Structure
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Uncompleted

/-!
# The differential equation over the uncompleted normalized prism

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17369–17384). The joint completion is the one of the
completion bridge, as in `HodgeTateChart.globalHodgeTate`. The equation is stated for the unique
isomorphisms which that theorem characterizes by their values on the induced charts.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Prismatic
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.HodgeTateChart
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (p : Nat.Primes) [Fact p.val.Prime] (N : AllOrders.Normalized G)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (j : ℕ)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Over the base of the printed theorem the
comparisons of degrees `j` and `j + 1` carry the differential of twisted continuous forms to the
Bockstein of the conormal triangle. By `globalHodgeTate` each comparison exists and is determined by
its equation on induced charts. -/
theorem globalHodgeTate_bockstein :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∀ (z : twistedOmega (adamsOver p N' f') j 0 ≅ adamsCohomologySheaf p N' f' j)
      (z' : twistedOmega (adamsOver p N' f') (j + 1) 0 ≅ adamsCohomologySheaf p N' f' (j + 1)),
      Functor.whiskerLeft (adamsCharts p N' f').op z.hom.hom = formsToCohomologySheaf p N' f' j →
      Functor.whiskerLeft (adamsCharts p N' f').op z'.hom.hom =
        formsToCohomologySheaf p N' f' (j + 1) →
      z.hom ≫ adamsSheafBockstein p N' f' j = twistedDifferential p N' f' j ≫
        (sheafCompose (JEt (adamsOver p N' f')) (tensorFunctor (adamsConormal p N').L)).map z'.hom := by
  intro L N' f'
  have := structureMap_smooth f N L
  intro z z' hz hz'
  rw [(adamsHodgeTateIso_unique p N' f' j).unique hz (adamsHodgeTateIso_restrict p N' f' j),
    (adamsHodgeTateIso_unique p N' f' (j + 1)).unique hz'
      (adamsHodgeTateIso_restrict p N' f' (j + 1))]
  exact adamsHodgeTateIso_bockstein p N' f' j

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
