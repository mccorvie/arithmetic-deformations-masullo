module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Comparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCupUncompleted

/-!
# Comparison over the uncompleted normalized prism

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Use the joint completion produced by the completion bridge. No choice of joint completion or covering family occurs as a hypothesis.
-/

public section
noncomputable section


namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Prismatic
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (p : Nat.Primes) [Fact p.val.Prime] (N : AllOrders.Normalized G)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (j : ℕ)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. Comparison in every
nonnegative degree on the full formal étale site over the Adams pullback
of a smooth scheme. -/
def globalHodgeTateIso :
    let L := jointOfBridge N
    let Y := adamsOver p L.normalization (L.structureMap f)
    twistedOmega Y j 0 ≅ adamsCohomologySheaf p L.normalization (L.structureMap f) j :=
  have := structureMap_smooth f N (jointOfBridge N)
  adamsHodgeTateIso p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f) j

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. Existence and uniqueness
with the prescribed affine comparison on all induced charts. -/
theorem globalHodgeTate :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∃! z : twistedOmega (adamsOver p N' f') j 0 ≅ adamsCohomologySheaf p N' f' j,
      Functor.whiskerLeft (adamsCharts p N' f').op z.hom.hom =
        formsToCohomologySheaf p N' f' j :=
  have := structureMap_smooth f N (jointOfBridge N)
  adamsHodgeTateIso_unique p (jointOfBridge N).normalization
    ((jointOfBridge N).structureMap f) j

end Masullo.ADIV.PrimeComparison.HodgeTateChart
