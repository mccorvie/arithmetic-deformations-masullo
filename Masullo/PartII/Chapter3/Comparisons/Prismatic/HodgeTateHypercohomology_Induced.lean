module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Uncompleted

/-!
# Connectivity on induced charts

Paper: Complete Proposition II.3.8.3.2, p. 210. Derived sections of the reduced complex on each induced chart are represented by the quotient cochains in nonnegative degrees.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "Y" => adamsOver p N f
local notation "Z" => adamsCharts p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)


open SiteSquare CechCochains Masullo.Foundations.PrismaticSite.SectionModels

theorem induced_connective (U : X.AffineEtale) :
    ((chartSections (Y) C ((Z).obj U)).obj (adamsHodgeTateSheaf p N f)).IsGE 0 := by
  let M := chartPresentation p N f (op U)
  let e := chartComplex p N f (U := U) M
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm 0

end Masullo.ADIV.PrimeComparison.HodgeTateChart
