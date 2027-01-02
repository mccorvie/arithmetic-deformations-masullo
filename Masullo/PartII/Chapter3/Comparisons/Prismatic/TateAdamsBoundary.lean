module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsRefinement
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsLaurent

/-!
# The integral projective-line boundary

Complete II.3.8.1.2, p. 207 and BL §7.5. Apply the signed boundary
on the actual formal cover. The identification of the target with the
small Adams module uses no choice of fraction convention.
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

local instance instBoundaryLine : Module.Invertible B L₀ := completed_invertible J p

/-- Transport along the residue isomorphism, before extending scalars. -/
@[expose] def adamsLineChange :
    RGammaDelta Pₚ (adamsOver p J.normalization (J.structureMap ℙ)) ≅ RGammaDelta Pₚ Y :=
  adamsDeltaIso p J.normalization (lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm)
    (lineIso_structure (RingEquiv.ofBijective _ J.residueMap_bijective).symm)

/-- Integral degree-two classes on the whole chart. -/
@[expose] def adamsOnWhole :
    H ≃ₗ[B] (homologyFunctor (ModuleCat.{u + 1} B) 2).obj
      ((evalDerived (op W)).obj (chartDiagram Y)) :=
  (adamsSecondSite N p J).trans
    ((homologyFunctor (ModuleCat.{u + 1} B) 2).mapIso
      (adamsLineChange N p J ≪≫ (sectionDiagramAt Pₚ (forgetEt Y).op (op W)).symm)).toLinearEquiv

/-- The signed Mayer–Vietoris homomorphism on integral cohomology. -/
@[expose] def adamsBoundary :
    (homologyFunctor (ModuleCat.{u + 1} B) 1).obj ((evalDerived (op Z)).obj (chartDiagram Y)) ⟶
    (homologyFunctor (ModuleCat.{u + 1} B) 2).obj ((evalDerived (op W)).obj (chartDiagram Y)) :=
  letI := adamsAlgebra p J.normalization
  let h := lineCharts Pₚ k₀
  h.boundaryOne (h.resolved_local
    (chartDiagram_local Y (adamsOver_smooth p J.normalization f)))

/-- The positive integral logarithm of the Laurent coordinate. -/
@[expose] def laurentLog :
    linePower L₀ (-1) →ₗ[B]
      (homologyFunctor (ModuleCat.{u + 1} B) 1).obj ((evalDerived (op Z)).obj (chartDiagram Y)) :=
  overlapLog J p f (laurentChart k₀) (transition k₀)

/-- Paper: Complete II.3.8.1.2, p. 207. The distinguished integral map
from the inverse Breuil–Kisin line to second prismatic cohomology. -/
@[expose] def adamsChern : linePower L₀ (-1) →ₗ[B] H :=
  (adamsOnWhole N p J).symm.toLinearMap.comp
    ((adamsBoundary N p J).hom.comp (laurentLog N p J))

theorem adamsChern_boundary (x : linePower L₀ (-1)) :
    adamsOnWhole N p J (adamsChern N p J x) = adamsBoundary N p J (laurentLog N p J x) :=
  (adamsOnWhole N p J).apply_symm_apply _

end Masullo.ADIV.TateTwist
