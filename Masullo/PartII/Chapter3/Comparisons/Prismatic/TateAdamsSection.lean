module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsWhole

/-!
# The actual section on the overlap of the projective line

Complete II.3.8.1.2, p. 207. The coefficient of the positive logarithmic
differential is the prescribed inverse conormal fibre map.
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

local notation "V" => laurentChart k₀
local notation "ν" => conormalFibrePower N p J β (-1)
local notation "Ip" => Ideal.span {(p.val : C₀)}

attribute [local instance] instBoundaryLine

/-- The section used in the definition of the untwisted two-chart class. -/
@[expose] def dlogSection : (omegaHat Y 1).obj.obj (op Z) :=
  letI := adamsAlgebra p J.normalization
  overlapForms Pₚ k₀ 1 (AdicCompletion.of Ip _ ((1 : C₀) ⊗ₜ[k₀] LineCohomology.logForm k₀))

theorem dlogSection_class :
    letI := adamsAlgebra p J.normalization
    twoChartClass (omegaHat Y 1) (lineCharts Pₚ k₀) (dlogSection N p J) =
      lineClass Pₚ k₀ :=
  letI := adamsAlgebra p J.normalization
  (lineClass_eq Pₚ k₀).symm

private theorem laurent_form (x : linePower Λ₀ (-1)) :
    adamsTwistedSections p J.normalization f 1 V
      (chartLogForm p J.normalization f V (transition k₀) x) =
        dlogSection N p J ⊗ₜ[C₀] x := by
  refine (adamsTwistedSections_tmul p J.normalization f 1 V
    (TateDiagonalUnits.logForm p (chartRing f V) (transition k₀)) x).trans ?_
  exact congrArg₂ (fun z l => z ⊗ₜ[C₀] l) (laurent_section p J.normalization)
    (linePowerCast_self (L := Λ₀) (n := -1) rfl x)

/-- Paper: Complete II.3.8.1.2, p. 207. The reduction and sheafification
of the actual integral overlap logarithm. -/
theorem laurentLog_section (x : linePower L₀ (-1)) :
    letI := (π).toAlgebra
    (toCohomologySheaf Y C₀ K 1).app (op Z) (reduceAt π δ Z 1 (laurentLog N p J x)) =
      (adamsHodgeTateIso p J.normalization f 1).hom.hom.app (op Z)
        (dlogSection N p J ⊗ₜ[C₀] ν ((1 : C₀) ⊗ₜ[B] x)) := by
  let _ := (π).toAlgebra
  exact (overlapLog_section J p f V (transition k₀) x).trans
    (congrArg ((adamsHodgeTateIso p J.normalization f 1).hom.hom.app (op Z))
      (laurent_form N p J _))

end Masullo.ADIV.TateTwist
