module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsSection
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateFormsTensor

/-!
# Hodge–Tate edge of the integral projective class

Complete II.3.8.1.2, p. 207. Pass from the positive Laurent logarithm
through the signed boundary, identify the forms edge by the two-chart
calculation, and use the specified basis of the inverse conormal line.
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
local notation "k₀" => Â ⧸ GlobalPrism.I (JointCompletion.prism J)
local notation "f" => projectiveLineMap k₀
local notation "Y" => adamsOver p (JointCompletion.normalization J) f
local notation "W" => FormalEt.whole Y
local notation "Z" => Functor.obj (adamsCharts p (JointCompletion.normalization J) f) (laurentChart k₀)
local notation "δ" => reductionToSheaf Y π
local notation "K" => adamsHodgeTateSheaf p (JointCompletion.normalization J) f

local notation "ν" => conormalFibrePower N p J β (-1)
local notation "Ω" => twistedOmega Y 1 0

attribute [local instance] instBoundaryLine

private theorem boundary_reduction (x : linePower L₀ (-1)) :
    letI := adamsAlgebra p J.normalization
    reduceAt π δ W 2 (adamsBoundary N p J (laurentLog N p J x)) =
      ((lineCharts Pₚ k₀).chartBoundary K) (reduceAt π δ Z 1 (laurentLog N p J x)) := by
  let _ := adamsAlgebra p J.normalization
  let h := lineCharts Pₚ k₀
  have hy := h.resolved_local (chartDiagram_local Y (adamsOver_smooth p J.normalization f))
  exact ConcreteCategory.congr_hom (h.boundaryOne_reducedSheaf Y π hy)
    (laurentLog N p J x)

/-- The positive logarithm gives the specified twisted class on the whole space
when the derived comparison is evaluated via the localization unit. -/
theorem adams_boundary_edge
    (x : linePower L₀ (-1)) :
    letI := (π).toAlgebra
    (modelChange Ω).hom ((formsEdge Y K (adams_connective p J.normalization f)
      (adamsHodgeTateIso p J.normalization f) (lineForms_zero N p J)).hom
      (reduceAt π δ W 2 (adamsBoundary N p J (laurentLog N p J x)))) =
    lineFormsClass N p J (ν ((1 : C₀) ⊗ₜ[B] x)) := by
  let _ := (π).toAlgebra
  let _ := adamsAlgebra p J.normalization
  let h := lineCharts Pₚ k₀
  let l : linePower Λ₀ (0 - (1 : ℕ)) := ν ((1 : C₀) ⊗ₜ[B] x)
  erw [boundary_reduction]
  refine h.formsEdge_tensor K (adams_connective p J.normalization f)
    (adamsHodgeTateIso p J.normalization f) (lineForms_zero N p J)
    (reduceAt π δ Z 1 (laurentLog N p J x)) (dlogSection N p J) l
    (laurentLog_section N p J x) (lineFormsClass N p J l) (logClass Pₚ k₀) ?_
    ((logClass_eq Pₚ k₀).trans (dlogSection_class N p J).symm)
  rw [lineFormsClass_def]
  exact adamsLineTwistedDifferentials_apply p J.normalization 0 l

end Masullo.ADIV.TateTwist
