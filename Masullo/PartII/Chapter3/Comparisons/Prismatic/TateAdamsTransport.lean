module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsBoundary
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSignedNaturality

/-!
# The integral projective class on other transversal presentations

Complete II.3.8.1.2, p. 207. Construct the map independently on the
receiving presentation and compare it with the completed class before
any reduction. The frame includes both a generator and its lift.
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

section Transport

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

variable {U V : ModuleCat.{u} (CompletedBase J.prism p)} [Module.Invertible (CompletedBase J.prism p) U]
  [Module.Invertible (CompletedBase J.prism p) V] (d : U ≃ₗ[CompletedBase J.prism p] V)
  (γ : linePower U (-1) →ₗ[CompletedBase J.prism p] adamsSecond N p J)
  (γ₁ : linePower V (-1) →ₗ[CompletedBase J.prism p] adamsSecond N p J)

/-- A change of presentation on the integral maps transfers bijectivity. -/
theorem transportedChern_bijective (hγ : Function.Bijective γ)
    (h : ∀ x, γ₁ (lineMap d (-1) x) = γ x) : Function.Bijective γ₁ := by
  have e : γ₁ = γ.comp (lineMap d (-1)).symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (lineMap d (-1)).surjective x
    exact (h z).trans (congrArg γ ((lineMap d (-1)).symm_apply_apply z).symm)
  rw [e]
  exact hγ.comp (lineMap d (-1)).symm.bijective

/-- Inverting an integral transport identity gives the transport condition
of the signed comparisons, with the actual map of inverse lines. -/
theorem transportsChern_inverse (hγ : Function.Bijective γ) (hγ₁ : Function.Bijective γ₁)
    (h : ∀ x, γ₁ (lineMap d (-1) x) = γ x) :
    TransportsAdamsClass N p J d (LinearEquiv.ofBijective γ hγ).symm
      (LinearEquiv.ofBijective γ₁ hγ₁).symm := by
  intro y
  apply (LinearEquiv.ofBijective γ₁ hγ₁).eq_symm_apply.mpr
  exact (h _).trans ((LinearEquiv.ofBijective γ hγ).apply_symm_apply y)

end Transport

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

/-- The projective-line map obtained by evaluating the logarithm
on the receiving presentation, in any frame and any marked chart. -/
@[expose] def presentedChern (hQ : Q.IsTransversal) (E : Frame hQ)
    (M : Presentation J.normalization p (chartRing f V))
    (t : M.V.generators) (ht : IsUnit t.val) [Module.Invertible B (ModuleCat.of B (Line g hQ))] :
    linePower (ModuleCat.of B (Line g hQ)) (-1) →ₗ[B] H :=
  (adamsOnWhole N p J).symm.toLinearMap.comp ((adamsBoundary N p J).hom.comp
    ((realizeChart J p f V M).toLinearMap.comp
      (integralClass M.D t (ModuleCat.of B (Line g hQ)) (operation M.D g E M.hD) (natural M.D g E M.hD) M.hD ht)))

/-- Paper: Complete II.3.8.1.2, p. 207. The quotient of the two marked
coordinates gives the same integral boundary after a change of frame
and transversal presentation. -/
theorem presentedChern_change (hQ : Q.IsTransversal) (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom)
    (E : Frame hQ) (M : Presentation J.normalization p (chartRing f V))
    (t : M.V.generators) (ht : IsUnit t.val) (h : (transition k₀).val = t.val)
    (x : linePower L₀ (-1)) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    presentedChern N p J g hQ E M t ht (lineMap d (-1) x) =
      adamsChern N p J x := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  have h₁ := completedClass_change J p M t a hQ w E ht x
  have h₂ : laurentLog N p J x = realizeChart J p f V M (completedClass J p M t ht x) :=
    DFunLike.congr_fun (overlapLog_eq J p f V M t (transition k₀) ht h) x
  exact congrArg (fun z => (adamsOnWhole N p J).symm (adamsBoundary N p J z))
    ((congrArg (realizeChart J p f V M) h₁).trans h₂.symm)

end Masullo.ADIV.TateTwist
