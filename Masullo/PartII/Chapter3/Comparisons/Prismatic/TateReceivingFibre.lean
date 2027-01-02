module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsInversion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateReceiving

/-!
# Specialization on a receiving transversal presentation

Complete II.3.8.1.2, p. 207. Quotient the actual receiving positive line.
The comparison with the original quotient follows from the formula on
generators in weight one and multiplicativity in all other weights.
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

local notation "I₀" => Ideal.map (toCompletedBase (JointCompletion.prism J) p) (GlobalPrism.J (JointCompletion.prism J) p)

/-- The quotient of the receiving line in the chosen orientation. -/
@[expose] def receivedFibre (hQ : Q.IsTransversal) (t : Q.Orientation) : extendAlong π (ModuleCat.of B (Line g hQ)) ≃ₗ[C₀] Λ₀ :=
  let q : (B ⧸ I₀) ⊗[B] (ModuleCat.of B (Line g hQ)) ≃ₗ[B ⧸ I₀]
      ((ModuleCat.of B (Line g hQ)) ⧸ (I₀ • (⊤ : Submodule B (ModuleCat.of B (Line g hQ))))) :=
    (TensorProduct.quotTensorEquivQuotSMul (ModuleCat.of B (Line g hQ)) I₀).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  let r : ((ModuleCat.of B (Line g hQ)) ⧸ (I₀ • (⊤ : Submodule B (ModuleCat.of B (Line g hQ))))) ≃ₗ[B ⧸ I₀] (I₀).Cotangent :=
    reduction g hQ t
  let e := q.trans r
  e

theorem receivedFibre_one_tmul (hQ : Q.IsTransversal) (t : Q.Orientation) (x : (ModuleCat.of B (Line g hQ))) :
    letI := (π).toAlgebra
    receivedFibre N p J g hQ t ((1 : C₀) ⊗ₜ[B] x) =
      reduction g hQ t (Submodule.Quotient.mk x) :=
  congrArg (reduction g hQ t) (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I₀ x)

theorem receivedFibre_change (hQ : Q.IsTransversal) (t : Q.Orientation) (a : (D₀).source.Hom Q)
    (w : g.comp a = (D₀).hom) (x : L₀) :
    letI := (π).toAlgebra
    receivedFibre N p J g hQ t ((1 : C₀) ⊗ₜ[B] completedChange J p a hQ w x) =
      β ((1 : C₀) ⊗ₜ[B] x) :=
  (receivedFibre_one_tmul N p J g hQ t _).trans
    ((completedReduction_change J p a hQ w t x).trans (completedFibre_one_tmul N p J x).symm)

section Transport

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  {U U₁ : ModuleCat.{u} R} [Module.Invertible R U] [Module.Invertible R U₁]
  {L : ModuleCat.{u} T} [Module.Invertible T L]

private theorem family_transport (d : U ≃ₗ[R] U₁)
    {Φ : PowerFamily T U L} {Ψ : PowerFamily T U₁ L}
    (hΦ : RespectsProducts Φ) (hΨ : RespectsProducts Ψ)
    (h : ∀ x, Ψ 1 (1 ⊗ₜ lineMap d 1 x) = Φ 1 (1 ⊗ₜ x)) (n : ℤ) (x : linePower U n) :
    Ψ n (1 ⊗ₜ lineMap d n x) = Φ n (1 ⊗ₜ x) := by
  let Θ : PowerFamily T U L := fun m => ((lineMap d m).baseChange R T _ _).trans (Ψ m)
  have he : RespectsProducts Θ := by
    intro m i y z
    change Ψ (m + i) (1 ⊗ₜ lineMap d _ (lineMul U m i (y ⊗ₜ z))) = _
    rw [lineMap_mul]
    exact hΨ m i _ _
  exact DFunLike.congr_fun (congrFun (hΦ.ext_one he h) n) (1 ⊗ₜ x)

end Transport

/-- Paper: Complete II.3.8.1.2, p. 207. Signed conormal transport for
every orientation of the receiving prism. -/
theorem receivedFibrePower_change (hQ : Q.IsTransversal) (t : Q.Orientation) (a : (D₀).source.Hom Q)
    (w : g.comp a = (D₀).hom) (n : ℤ) (x : linePower L₀ n) :
    letI := (π).toAlgebra
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    conormalFibrePower N p J (receivedFibre N p J g hQ t) n ((1 : C₀) ⊗ₜ[B] lineMap d n x) =
      conormalFibrePower N p J β n ((1 : C₀) ⊗ₜ[B] x) := by
  let _ := (π).toAlgebra
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  let b := receivedFibre N p J g hQ t
  refine family_transport (T := C₀) (L := Λ₀) d (Φ := conormalFibrePower N p J β)
    (Ψ := conormalFibrePower N p J b)
    (fun i j y z => conormalFibrePower_mul N p J β i j 1 y z)
    (fun i j y z => conormalFibrePower_mul N p J b i j 1 y z) ?_ n x
  intro y
  apply (linePowerOne Λ₀).injective
  erw [conormalFibrePower_one N p J b, conormalFibrePower_one N p J β, lineMap_one]
  exact receivedFibre_change N p J g hQ t a w _

end Masullo.ADIV.TateTwist
