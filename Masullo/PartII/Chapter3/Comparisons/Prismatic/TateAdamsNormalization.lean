module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsEdge

/-!
# Normalization of the integral projective class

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
local notation "Qₚ" => ObjectProperty.FullSubcategory.obj (completedBP p (JointCompletion.normalization J))
local notation "C₀" => TauCeti.PrismCat.carrier Qₚ ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Qₚ)
local notation "Λ₀" => conormal (completedBP p (JointCompletion.normalization J))
local notation "L₀" => ModuleCat.of B (CompletedLine J p)
local notation "β" => completedFibre N p J
local notation "k₀" => Â ⧸ GlobalPrism.I (JointCompletion.prism J)
local notation "f" => projectiveLineMap k₀
local notation "Y" => adamsOver p (JointCompletion.normalization J) f
local notation "K" => adamsHodgeTateSheaf p (JointCompletion.normalization J) f

local notation "ν" => conormalFibrePower N p J β (-1)
local notation "Ω" => twistedOmega Y 1 0

attribute [local instance] instBoundaryLine

/-- The edge formula for the actual integral class, with the identification
of the two models left explicit. -/
theorem adamsChern_edge (hc : G.IsICrystalline) (x : linePower L₀ (-1)) :
    letI := (π).toAlgebra
    (modelChange Ω).hom ((lineEdge N k p J (lineForms_zero N p J)).hom
      (adamsDerivedReduction N k p J hc ((1 : C₀) ⊗ₜ[B] adamsChern N p J x))) =
    lineFormsClass N p J (ν ((1 : C₀) ⊗ₜ[B] x)) := by
  let _ := (π).toAlgebra
  rw [lineEdge_def]
  let t := formsEdge Y K (adams_connective p J.normalization f)
    (adamsHodgeTateIso p J.normalization f) (lineForms_zero N p J)
  exact (congrArg (fun y => (modelChange Ω).hom (t.hom y))
    (adamsChern_reduction N k p J hc x)).trans (adams_boundary_edge N p J x)

/-- Paper: Complete II.3.8.1.2, p. 207. The specified integral class
generates the second Adams module. The change of model on the fibre
is itself invertible, so it does not affect generation. -/
theorem adamsChern_bijective (hc : G.IsICrystalline) :
    Function.Bijective (adamsChern N p J) := by
  let _ := (π).toAlgebra
  let σ := (lineEdge N .primePower p J (lineForms_zero N p J)).toLinearEquiv.trans
    ((modelChange Ω).toLinearEquiv.trans (lineFormsClass N p J).symm)
  refine adams_bijective_of_fibre (k := .primePower) hc (adamsChern N p J) σ fun x => ?_
  exact (congrArg (lineFormsClass N p J).symm (adamsChern_edge N .primePower p J hc x)).trans
    ((lineFormsClass N p J).symm_apply_apply _)

/-- Normalization under the identification of the K-injective comparison
with its expression by the localization unit on the single sheaf of forms. -/
theorem adamsChern_normalization (hc : G.IsICrystalline)
    (hu : unitResolution Ω = resolutionIso Ω) :
    ClassNormalization N k p J hc (adamsChern N p J) := by
  let _ := (π).toAlgebra
  intro x
  have he := adamsChern_edge N k p J hc x
  have hv := (modelChange_apply Ω hu _).symm.trans he
  refine (fibreLog_apply N k p J _).trans ?_
  have hl := (congrArg (lineFormsClass N p J).symm hv).trans
    ((lineFormsClass N p J).symm_apply_apply _)
  exact (congrArg (linePowerCast Λ₀ (zero_sub (1 : ℤ))) hl).trans
    (linePowerCast_self (L := Λ₀) (n := -1) rfl _)

end Masullo.ADIV.TateTwist
