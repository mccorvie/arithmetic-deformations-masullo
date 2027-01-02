module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsTransport

/-!
# Evaluation after changing the transversal presentation

Complete II.3.8.1.2, p. 207. The orientation is transported from the
cover along the given prism map. Compare with evaluation in every frame,
on every marked chart, to remove the auxiliary choices.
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
local notation "π" => baseQuotient N p J
local notation "Pₚ" => completedBP p (JointCompletion.normalization J)
local notation "Qₚ" => ObjectProperty.FullSubcategory.obj (completedBP p (JointCompletion.normalization J))
local notation "C₀" => TauCeti.PrismCat.carrier Qₚ ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Qₚ)
local notation "Λ₀" => conormal (completedBP p (JointCompletion.normalization J))
local notation "L₀" => ModuleCat.of B (CompletedLine J p)
local notation "β" => completedFibre N p J
local notation "H" => adamsSecond N p J
local notation "ℙ" => projectiveLineMap (A ⧸ AllOrders.Prism.I G)
local notation "k₀" => Â ⧸ GlobalPrism.I (JointCompletion.prism J)
local notation "f" => projectiveLineMap k₀
local notation "Y" => adamsOver p (JointCompletion.normalization J) f
local notation "W" => FormalEt.whole Y
local notation "Z" => Functor.obj (adamsCharts p (JointCompletion.normalization J) f) (laurentChart k₀)
local notation "δ" => reductionToSheaf Y π
local notation "Γ" => chartSections Y C₀ W
local notation "K" => adamsHodgeTateSheaf p (JointCompletion.normalization J) f
local notation "α" => adamsAlphaB ℙ N k p J


attribute [local instance] instBoundaryLine instClassDelta instClassNoeth instLogLine

local notation "D₀" => completedCover J p
local notation "V" => laurentChart k₀

variable {S : Type u} [CommRing S] [DeltaRing p.val S] [IsNoetherianRing S]
  {Q : Prism p.val S} (g : Q.Hom (completedBP p J.normalization).obj.prism)

/-- The integral map on the receiving presentation, obtained by
evaluating the rank-one logarithm there and taking the boundary. -/
@[expose] def receivedChern (hQ : Q.IsTransversal) (a : (D₀).source.Hom Q) [Module.Invertible B (ModuleCat.of B (Line g hQ))] :
    linePower (ModuleCat.of B (Line g hQ)) (-1) →ₗ[B] H :=
  let R := marked_unit J p f V (transition k₀)
  let E := frame hQ (TateTransversalComplete.transportOrientation a (D₀).orientation)
  presentedChern N p J g hQ E R.choose ⟨(transition k₀).val, R.choose_spec⟩ (transition k₀).isUnit

/-- Integral transport of the logarithmic boundary through the named
change of transversal presentation. -/
theorem receivedChern_change (hQ : Q.IsTransversal) (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom)
    (x : linePower L₀ (-1)) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    receivedChern N p J g hQ a (lineMap d (-1) x) = adamsChern N p J x := by
  let R := marked_unit J p f V (transition k₀)
  let E := frame hQ (TateTransversalComplete.transportOrientation a (D₀).orientation)
  exact presentedChern_change N p J g hQ a w E R.choose
    ⟨(transition k₀).val, R.choose_spec⟩ (transition k₀).isUnit rfl x

/-- Any receiving frame and any marking of the same Laurent coordinate
give the same map on the entire inverse line. -/
theorem receivedChern_eq (hQ : Q.IsTransversal) (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom)
    (E : Frame hQ) (M : Presentation J.normalization p (chartRing f V))
    (t : M.V.generators) (ht : IsUnit t.val) (h : (transition k₀).val = t.val) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    receivedChern N p J g hQ a = presentedChern N p J g hQ E M t ht := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (lineMap d (-1)).surjective y
  exact (receivedChern_change N p J g hQ a w x).trans
    (presentedChern_change N p J g hQ a w E M t ht h x).symm

/-- The map on the receiving line is independent of the map used
to transport the generator of the cover. -/
theorem receivedChern_independent (hQ : Q.IsTransversal) (a b : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    receivedChern N p J g hQ a = receivedChern N p J g hQ b := by
  let R := marked_unit J p f V (transition k₀)
  let E := frame hQ (TateTransversalComplete.transportOrientation b (D₀).orientation)
  exact receivedChern_eq N p J g hQ a w E R.choose
    ⟨(transition k₀).val, R.choose_spec⟩ (transition k₀).isUnit rfl

end Masullo.ADIV.TateTwist
