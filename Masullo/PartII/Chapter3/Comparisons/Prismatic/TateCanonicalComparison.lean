module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsNormalization
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsTransport

/-!
# The distinguished Adams isomorphism and the signed comparisons

Complete II.3.8.1.2, p. 207. Invert the integral projective-class
map itself. The inverse does not use a fraction choice and is fixed
before passing to the quotient by the prism ideal.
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
  (k l : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "L₀" => ModuleCat.of B (CompletedLine J p)
local notation "β" => completedFibre N p J
local notation "H" => adamsSecond N p J
local notation "k₀" => Â ⧸ GlobalPrism.I (JointCompletion.prism J)
local notation "f" => projectiveLineMap k₀
local notation "Y" => adamsOver p (JointCompletion.normalization J) f

attribute [local instance] instBoundaryLine

local notation "Ω" => twistedOmega Y 1 0

/-- Paper: Complete II.3.8.1.2, p. 207. The weight minus one comparison
on the Adams module is inverse to the integral logarithmic boundary. -/
@[expose] def distinguishedAdams (hc : G.IsICrystalline) : H ≃ₗ[B] linePower L₀ (-1) :=
  (LinearEquiv.ofBijective (adamsChern N p J) (adamsChern_bijective N p J hc)).symm

theorem distinguishedAdams_apply (hc : G.IsICrystalline) (x : linePower L₀ (-1)) :
    distinguishedAdams N p J hc (adamsChern N p J x) = x :=
  (LinearEquiv.ofBijective _ (adamsChern_bijective N p J hc)).symm_apply_apply x

/-- Characterization on the actual integral class. -/
theorem distinguishedAdams_unique (hc : G.IsICrystalline) (e : H ≃ₗ[B] linePower L₀ (-1))
    (h : ∀ x, e (adamsChern N p J x) = x) : e = distinguishedAdams N p J hc := by
  ext y
  obtain ⟨x, rfl⟩ := (adamsChern_bijective N p J hc).surjective y
  exact (h x).trans (distinguishedAdams_apply N p J hc x).symm

/-- The named normalization follows from the comparison on the single
sheaf of twisted forms. -/
theorem distinguishedAdams_lift (hc : G.IsICrystalline) (hu : unitResolution Ω = resolutionIso Ω) :
    IsAdamsLift N k p J β hc (distinguishedAdams N p J hc) :=
  (adamsChern_normalization N k p J hc hu).lift

/-- Paper: Complete II.3.8.1.2, p. 207. The integral Tate comparison on
the completed bounded prism for every signed weight. -/
@[expose] def distinguishedTate (hc : G.IsICrystalline) (n : ℤ) :
    B ⊗[Â] tatePower N k n ≃ₗ[B] linePower L₀ n :=
  tateFibreComparison N k p J (distinguishedAdams N p J hc) hc n

theorem distinguishedTate_fraction (hc : G.IsICrystalline) (n : ℤ) (z : B ⊗[Â] tatePower N k n) :
    distinguishedTate N l p J hc n (signedFractionChange N k l p J hc n z) =
      distinguishedTate N k p J hc n z :=
  tateFibreComparison_fraction N k l p J (distinguishedAdams N p J hc) hc n z

/-- Integral transport along the unique identification of joint completions. -/
theorem distinguishedAdams_joint (J₁ : JointCompletion N) (hc : G.IsICrystalline) (y : H) :
    let h := jointCompletion_unique J J₁
    distinguishedAdams N p J₁ hc (h ▸ y) = h ▸ distinguishedAdams N p J hc y := by
  obtain rfl := jointCompletion_unique J J₁
  rfl

/-- On all signed powers, change of fractions commutes with change
of the joint completion. -/
theorem distinguishedTate_choices (J₁ : JointCompletion N) (hc : G.IsICrystalline)
    (n : ℤ) (z : B ⊗[Â] tatePower N k n) :
    let h := jointCompletion_unique J J₁
    distinguishedTate N l p J₁ hc n (h ▸ signedFractionChange N k l p J hc n z) =
      h ▸ distinguishedTate N k p J hc n z := by
  obtain rfl := jointCompletion_unique J J₁
  exact distinguishedTate_fraction N k l p J hc n z

/-- The joint-completion identification transports the distinguished
inverse itself, in the sense used by the signed comparison. -/
theorem distinguishedAdams_jointTransport (J₁ : JointCompletion N) (hc : G.IsICrystalline) :
    TransportsAdamsClass N p J (LinearEquiv.refl B L₀) (distinguishedAdams N p J hc)
      (jointCompletion_unique J₁ J ▸ distinguishedAdams N p J₁ hc) := by
  obtain rfl := jointCompletion_unique J J₁
  intro y
  exact lineMap_refl _ _

theorem distinguishedTate_unit (hc : G.IsICrystalline) :
    distinguishedTate N k p J hc 0 (1 ⊗ₜ[Â] tatePowerZero.symm 1) = (linePowerZero L₀).symm 1 :=
  tateFibreComparison_unit N k p J (distinguishedAdams N p J hc) hc

theorem distinguishedTate_negOne (hc : G.IsICrystalline) (b : B) (x : tatePower N k (-1)) :
    distinguishedTate N k p J hc (-1) (b ⊗ₜ[Â] x) =
      distinguishedAdams N p J hc (inverseTateAdams N k p J hc (b ⊗ₜ[Â] tatePowerNegOne hc x)) :=
  tateFibreComparison_negOne N k p J (distinguishedAdams N p J hc) hc b x

theorem distinguishedTate_mul (hc : G.IsICrystalline) (m n : ℤ) (b : B)
    (x : tatePower N k m) (y : tatePower N k n) :
    distinguishedTate N k p J hc (m + n) (b ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul L₀ m n (distinguishedTate N k p J hc m (b ⊗ₜ[Â] x) ⊗ₜ
        distinguishedTate N k p J hc n (1 ⊗ₜ[Â] y)) :=
  tateFibreComparison_mul N k p J (distinguishedAdams N p J hc) hc m n b x y

theorem distinguishedTate_pairing (hc : G.IsICrystalline) (n : ℤ) (b : B)
    (x : tatePower N k (-n)) (y : tatePower N k n) :
    linePairing L₀ n (distinguishedTate N k p J hc (-n) (b ⊗ₜ[Â] x) ⊗ₜ
        distinguishedTate N k p J hc n (1 ⊗ₜ[Â] y)) =
      toCompletedBase J.prism p (tatePairing hc n (x ⊗ₜ y)) * b :=
  tateFibreComparison_pairing N k p J (distinguishedAdams N p J hc) hc n b x y

/-- Simultaneous compatibility with the specified conormal specialization
for the comparison given by the localization unit. -/
theorem distinguishedTate_compatibility (hc : G.IsICrystalline)
    (hu : unitResolution Ω = resolutionIso Ω) :
    CompletedCompatibility N k p J hc (distinguishedAdams N p J hc)
      (distinguishedTate N k p J hc) (canonicalSpecialization k p J hc) :=
  completedCompatibility_of_adamsLift N k p J hc _ (distinguishedAdams_lift N k p J hc hu)

end Masullo.ADIV.TateTwist
