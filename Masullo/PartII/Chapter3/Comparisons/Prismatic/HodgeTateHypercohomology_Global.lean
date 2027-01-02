module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Adams

/-!
# Hodge–Tate spectral sequence for the reduced primewise complex

Paper: Complete Proposition II.3.8.3.2, p. 210. The abutment is formed by derived extension of scalars along the Cartier quotient on the actual B-linear complex.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite.HodgeTate
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.Foundations.PrismaticSite Prismatic
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (p : Nat.Primes) [Fact p.val.Prime] (N : AllOrders.Normalized G)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The first assertion
for any choice of construction of the primewise complex and any joint completion.
The filtration is on the cohomology of the indicated derived tensor product. -/
theorem primewise_sequence (k : AllOrders.Choice) (J : JointCompletion N) :
    let P := completedBP p J.normalization
    let C := P.obj.carrier ⧸ P.obj.prism.ideal
    let Y := adamsOver p J.normalization (J.structureMap f)
    let π := Ideal.Quotient.mk P.obj.prism.ideal
    HasHodgeTateSequence (R := C) (A := Sheaf (JEt Y) (ModuleCat.{u+1} C))
      (chartSections Y C (FormalEt.whole Y))
      (fun j => twistedOmega Y j 0)
      ((totalDerivedExtensionScalars.{u,u,u+1} π).functor.obj (KpB f N k p J)) :=
  have := structureMap_smooth f N J
  adams_sequence p J.normalization (J.structureMap f) _ (primewiseHodgeTate f N k p J)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The untwisted sequence
for any smooth scheme over the reduced base of a normalized global prism. -/
theorem global_sequence :
    let J := jointOfBridge N
    let P := completedBP p J.normalization
    let C := P.obj.carrier ⧸ P.obj.prism.ideal
    let Y := adamsOver p J.normalization (J.structureMap f)
    let π := Ideal.Quotient.mk P.obj.prism.ideal
    HasHodgeTateSequence (R := C) (A := Sheaf (JEt Y) (ModuleCat.{u+1} C))
      (chartSections Y C (FormalEt.whole Y))
      (fun j => twistedOmega Y j 0)
      ((totalDerivedExtensionScalars.{u,u,u+1} π).functor.obj (KpB f N .primePower p J)) :=
  primewise_sequence p N f .primePower (jointOfBridge N)

end Masullo.ADIV.PrimeComparison.HodgeTateChart
