module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Induced
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Connectivity

/-!
# The Hodge–Tate sequence on the Adams pullback

Paper: Complete Proposition II.3.8.3.2, p. 210. Nonnegativity follows on the inducing charts. The comparison identifies the entire second page of the truncation sequence.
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


attribute [local instance] adamsCharts_coverDense adamsCharts_locallyFull

theorem adams_connective : (adamsHodgeTateSheaf p N f).IsGE 0 :=
  connective_on_dense (Y) C (Z) _ (induced_connective p N f)

/-- Use any specified identification with the full interval of the
truncation filtration. -/
theorem adams_sequence (T : DerivedCategory (ModuleCat.{u+1} C))
    (e : T ≅ (chartSections (Y) C (FormalEt.whole (Y))).obj (adamsHodgeTateSheaf p N f)) :
    HasHodgeTateSequence (R := C) (A := Sheaf (JEt (Y)) (ModuleCat.{u+1} C))
      (chartSections (Y) C (FormalEt.whole (Y)))
      (fun j => twistedOmega (Y) j 0) T :=
  have := adams_connective p N f
  chartSequence (Y) C (FormalEt.whole (Y)) (adamsHodgeTateSheaf p N f)
    _ T (adamsHodgeTateIso p N f) e

end Masullo.ADIV.PrimeComparison.HodgeTateChart
