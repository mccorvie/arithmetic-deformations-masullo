module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSingleAugmentation

/-!
# Normalization on a single sheaf

Complete II.3.8.1.2, p. 207. The defining equation of the TauCeti comparison
identifies the two resolution isomorphisms on every single sheaf.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

section
open CategoryTheory Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open HodgeTateChart HodgeTate
attribute [local instance] HasDerivedCategory.standard
universe u
variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P} {S : Type u}
  [CommRing S] (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (V : FormalEt Y)

/-- The comparison used by the two-chart resolution is exactly the
comparison defined using the localization unit. -/
theorem unitResolution_eq : unitResolution F = resolutionIso F := by
  dsimp only [resolutionIso]
  rw [Functor.rightDerivedFunctorObjIso_def]
  rfl

/-- The actual overlap section represents the degree-one class. -/
theorem overlapSection_augmentation
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj
      ((chartSections Y S V).obj ((singleFunctor _ 1).obj F))) :
    AugmentationClass F V z (overlapSection F V z) :=
  augmentation_of_unitResolution F V (unitResolution_eq F) z

end
end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
