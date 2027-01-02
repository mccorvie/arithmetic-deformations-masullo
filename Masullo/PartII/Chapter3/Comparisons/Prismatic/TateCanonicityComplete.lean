module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCanonicity
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateResolutionComplete

/-!
# Normalization of the signed Tate comparisons

Complete II.3.8.1.2, p. 207. The intrinsic augmentation identifies the
received comparison with the signed projective class.
-/

public section
noncomputable section
namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.StringCobar Masullo.Foundations.PrismaticSite.HodgeTate
open SectionModels HodgeTateChart HodgeTateCup LineCohomology LineCohomology.TwoCharts
open TateAdamsLog TateDiagonalUnits TateBoundedLine
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard projectiveLine_smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

open TauCeti TateUniversalLog Masullo.ADIV.TateTransversalLift
open scoped PowerSeries
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "L₀" => ModuleCat.of B (CompletedLine J p)
local notation "β" => completedFibre N p J
local notation "k₀" => Â ⧸ GlobalPrism.I (JointCompletion.prism J)
local notation "f" => projectiveLineMap k₀
local notation "Y" => adamsOver p (JointCompletion.normalization J) f

attribute [local instance] instBoundaryLine instClassDelta instClassNoeth instLogLine

local notation "D₀" => completedCover J p

variable {S : Type u} [CommRing S] [DeltaRing p.val S] [IsNoetherianRing S]
  {Q : Prism p.val S} (g : Q.Hom (completedBP p J.normalization).obj.prism)

local notation "Ω" => twistedOmega Y 1 0

/-- Paper: Complete II.3.8.1.2, p. 207. The Chern map reduces to the positive logarithm with inverse conormal coefficient. -/
theorem adamsChern_normalized (hc : G.IsICrystalline) :
    ClassNormalization N k p J hc (adamsChern N p J) :=
  adamsChern_normalization N k p J hc (unitResolution_eq Ω)

/-- Paper: Complete II.3.8.1.2, p. 207. The inverse to the integral projective class has the specified specialization. -/
theorem distinguishedAdams_isAdamsLift (hc : G.IsICrystalline) :
    IsAdamsLift N k p J β hc (distinguishedAdams N p J hc) :=
  distinguishedAdams_lift N k p J hc (unitResolution_eq Ω)

/-- Paper: Complete II.3.8.1.2, p. 207. The signed comparisons and their quotient are compatible with the unit, products and duality. -/
theorem distinguishedTate_completedCompatibility (hc : G.IsICrystalline) :
    CompletedCompatibility N k p J hc (distinguishedAdams N p J hc)
      (distinguishedTate N k p J hc) (canonicalSpecialization k p J hc) :=
  distinguishedTate_compatibility N k p J hc (unitResolution_eq Ω)

/-- Paper: Complete II.3.8.1.2, p. 207. The inverse computed in a receiving presentation has the specified specialization. -/
theorem receivedAdams_isAdamsLift (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) (t : Q.Orientation) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    IsAdamsLift N k p J (receivedFibre N p J g hQ t) hc (receivedAdams N p J g hQ hc a w) :=
  receivedAdams_lift N k p J g hQ hc a w t (unitResolution_eq Ω)

/-- Paper: Complete II.3.8.1.2, p. 207. Every receiving orientation gives the canonical family on the quotient. -/
theorem receivedTate_canonical (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) (t : Q.Orientation) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    tateFibreReduction N k p J (receivedFibre N p J g hQ t) (receivedAdams N p J g hQ hc a w) hc =
      canonicalSpecialization k p J hc :=
  receivedTate_reduction N k p J g hQ hc a w t (unitResolution_eq Ω)

end Masullo.ADIV.TateTwist
