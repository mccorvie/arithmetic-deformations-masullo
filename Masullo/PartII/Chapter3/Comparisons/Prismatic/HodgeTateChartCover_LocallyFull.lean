module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Point
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Arrow

/-!
# Local fullness of induced Adams charts

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The image sieve covers, since each point admits a graph refinement.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti Masullo.Foundations.PrismaticSite Prismatic

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  [Fact p.val.Prime] (N : Normalization G)

open Masullo.Foundations.PrismaticSite.ContinuousForms
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "Y" => adamsOver p N f
local notation "Z" => adamsCharts p N f
local notation "π" => adamsProjection p N f

theorem adamsCharts_locallyFull : Functor.IsLocallyFull (Z) (JEt (Y)) := by
  constructor
  intro U V h
  apply (mem_JEt_iff _ _ _).mpr
  intro x
  obtain ⟨W,i,j,hj,y,hy⟩ := graph_at p N f h x
  have hi : (Z).imageSieve h i := ⟨j,hj⟩
  exact ⟨_,(Z).map i,Sieve.image_mem_functorPushforward (Z) _ hi,y,hy⟩
end Masullo.ADIV.PrimeComparison.HodgeTateChart
