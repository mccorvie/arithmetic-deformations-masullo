module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCanonicalComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateReceivingFibre

/-!
# Canonicity of the signed Tate comparisons

Complete II.3.8.1.2, p. 207. Invert the two actual integral projective
classes and compare them along the specified change of presentation.
The same equality transports all signed powers and their pairings.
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
  (k l : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "π" => baseQuotient N p J
local notation "L₀" => ModuleCat.of B (CompletedLine J p)
local notation "H" => adamsSecond N p J
local notation "k₀" => Â ⧸ GlobalPrism.I (JointCompletion.prism J)
local notation "f" => projectiveLineMap k₀
local notation "Y" => adamsOver p (JointCompletion.normalization J) f

attribute [local instance] instBoundaryLine instClassDelta instClassNoeth instLogLine

local notation "D₀" => completedCover J p
local notation "V" => laurentChart k₀

variable {S : Type u} [CommRing S] [DeltaRing p.val S] [IsNoetherianRing S]
  {Q : Prism p.val S} (g : Q.Hom (completedBP p J.normalization).obj.prism)

theorem receivedChern_bijective (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    Function.Bijective (receivedChern N p J g hQ a) := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  exact transportedChern_bijective N p J d _ _ (adamsChern_bijective N p J hc)
    (receivedChern_change N p J g hQ a w)

/-- The inverse defined from the actual integral map on the receiving
presentation. No orientation is requested on either ring. -/
@[expose] def receivedAdams (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) : H ≃ₗ[B] linePower (ModuleCat.of B (Line g hQ)) (-1) :=
  let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  (LinearEquiv.ofBijective (receivedChern N p J g hQ a)
    (receivedChern_bijective N p J g hQ hc a w)).symm

/-- The same inverse is obtained in every frame and every chart
containing the Laurent coordinate as a marked unit. -/
theorem receivedAdams_inverse (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom)
    (E : Frame hQ) (M : Presentation J.normalization p (chartRing f V))
    (t : M.V.generators) (ht : IsUnit t.val) (h : (transition k₀).val = t.val)
    (x : linePower (ModuleCat.of B (Line g hQ)) (-1)) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    receivedAdams N p J g hQ hc a w (presentedChern N p J g hQ E M t ht x) = x := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  rw [← receivedChern_eq N p J g hQ a w E M t ht h]
  exact (LinearEquiv.ofBijective _ (receivedChern_bijective N p J g hQ hc a w)).symm_apply_apply _

theorem receivedAdams_independent (hQ : Q.IsTransversal) (hc : G.IsICrystalline) (a b : (D₀).source.Hom Q)
    (w : g.comp a = (D₀).hom) (v : g.comp b = (D₀).hom) :
    receivedAdams N p J g hQ hc a w = receivedAdams N p J g hQ hc b v := by
  let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  have he := receivedChern_independent N p J g hQ a b w
  have h₁ : (receivedAdams N p J g hQ hc a w).symm =
      (receivedAdams N p J g hQ hc b v).symm :=
    LinearEquiv.ext fun x => DFunLike.congr_fun he x
  exact congrArg LinearEquiv.symm h₁

/-- Paper: Complete II.3.8.1.2, p. 207. Transport in weight minus one,
proved on the integral maps before taking signed powers. -/
theorem distinguishedAdams_transport (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    TransportsAdamsClass N p J d (distinguishedAdams N p J hc)
      (receivedAdams N p J g hQ hc a w) := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  exact transportsChern_inverse N p J d _ _ (adamsChern_bijective N p J hc)
    (receivedChern_bijective N p J g hQ hc a w) (receivedChern_change N p J g hQ a w)

/-- Paper: Complete II.3.8.1.2, p. 207. The comparison computed from
the projective class on the receiving transversal presentation. -/
@[expose] def receivedTate (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) (n : ℤ) :
    B ⊗[Â] tatePower N k n ≃ₗ[B] linePower (ModuleCat.of B (Line g hQ)) n :=
  let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  tateFibreComparison N k p J (receivedAdams N p J g hQ hc a w) hc n

/-- Paper: Complete II.3.8.1.2, p. 207. Change of presentation and
change of fractions commute with the comparison in every degree. -/
theorem distinguishedTate_completedChange (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom)
    (n : ℤ) (z : B ⊗[Â] tatePower N k n) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    lineMap d n (distinguishedTate N k p J hc n z) =
      receivedTate N l p J g hQ hc a w n (signedFractionChange N k l p J hc n z) := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  exact tateFibreComparison_completedChange N k l p J hc a hQ w _ _
    (distinguishedAdams_transport N p J g hQ hc a w) n z

/-- Paper: Complete II.3.8.1.2, p. 207. Duality is preserved under
simultaneous change of fractions and transversal presentation. -/
theorem distinguishedTate_transport_pairing (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) (n : ℤ)
    (x : B ⊗[Â] tatePower N k (-n)) (y : B ⊗[Â] tatePower N k n) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    linePairing (ModuleCat.of B (Line g hQ)) n
      (receivedTate N l p J g hQ hc a w (-n) (signedFractionChange N k l p J hc (-n) x) ⊗ₜ
        receivedTate N l p J g hQ hc a w n (signedFractionChange N k l p J hc n y)) =
    linePairing L₀ n (distinguishedTate N k p J hc (-n) x ⊗ₜ distinguishedTate N k p J hc n y) := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  exact tateFibreComparison_transport_pairing N k l p J d _ _ hc
    (distinguishedAdams_transport N p J g hQ hc a w) n x y

local notation "Ω" => twistedOmega Y 1 0

/-- The inverse of the integral class has the prescribed normalization
in any orientation on the receiving transversal presentation. -/
theorem receivedAdams_lift (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) (t : Q.Orientation)
    (hu : unitResolution Ω = resolutionIso Ω) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    IsAdamsLift N k p J (receivedFibre N p J g hQ t) hc (receivedAdams N p J g hQ hc a w) := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  let _ := (π).toAlgebra
  intro y
  have he := distinguishedAdams_transport N p J g hQ hc a w y
  rw [← he]
  exact (receivedFibrePower_change N p J g hQ t a w (-1) _).trans
    (distinguishedAdams_lift N k p J hc hu y)

/-- The quotient via any receiving presentation is the canonical
specialization in all signed weights. -/
theorem receivedTate_reduction (hQ : Q.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom) (t : Q.Orientation)
    (hu : unitResolution Ω = resolutionIso Ω) :
    let d : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
    tateFibreReduction N k p J (receivedFibre N p J g hQ t) (receivedAdams N p J g hQ hc a w) hc =
      canonicalSpecialization k p J hc := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d
  exact tateFibreReduction_eq_canonical N k p J _ _ hc
    (receivedAdams_lift N k p J g hQ hc a w t hu)

section TwoPresentations

private theorem via_cover {R : Type u} [CommRing R] {U U₁ U₂ : ModuleCat.{u} R}
    [Module.Invertible R U] [Module.Invertible R U₁] [Module.Invertible R U₂]
    (d₁ : U ≃ₗ[R] U₁) (d₂ : U ≃ₗ[R] U₂) (n : ℤ)
    (x : linePower U n) (x₁ : linePower U₁ n) (x₂ : linePower U₂ n)
    (h₁ : lineMap d₁ n x = x₁) (h₂ : lineMap d₂ n x = x₂) :
    lineMap (d₁.symm.trans d₂) n x₁ = x₂ := by
  subst x₁
  have he : d₁.trans (d₁.symm.trans d₂) = d₂ :=
    LinearEquiv.ext fun v => congrArg d₂ (d₁.symm_apply_apply v)
  rw [← lineMap_trans, he, h₂]

/-- Paper: Complete II.3.8.1.2, p. 207. The actual inverses computed on
two receiving presentations agree under the comparison through the cover. -/
theorem receivedAdams_transport (hQ : Q.IsTransversal)
    {T : Type u} [CommRing T] [DeltaRing p.val T] [IsNoetherianRing T]
    {Q₂ : Prism p.val T} (g₂ : Q₂.Hom (completedBP p J.normalization).obj.prism)
    (h₂ : Q₂.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom)
    (b : (D₀).source.Hom Q₂) (v : g₂.comp b = (D₀).hom) :
    let d₁ : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    let d₂ : L₀ ≃ₗ[B] (ModuleCat.of B (Line g₂ h₂)) := completedChange J p b h₂ v
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d₁
    haveI : Module.Invertible B (ModuleCat.of B (Line g₂ h₂)) := Module.Invertible.congr d₂
    TransportsAdamsClass N p J (d₁.symm.trans d₂)
      (receivedAdams N p J g hQ hc a w) (receivedAdams N p J g₂ h₂ hc b v) := by
  intro d₁ d₂
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d₁
  have : Module.Invertible B (ModuleCat.of B (Line g₂ h₂)) := Module.Invertible.congr d₂
  intro y
  exact via_cover d₁ d₂ (-1) _ _ _
    (distinguishedAdams_transport N p J g hQ hc a w y)
    (distinguishedAdams_transport N p J g₂ h₂ hc b v y)

/-- Simultaneous comparison of two receiving presentations and two
fraction conventions in all signed weights. -/
theorem receivedTate_transport (hQ : Q.IsTransversal)
    {T : Type u} [CommRing T] [DeltaRing p.val T] [IsNoetherianRing T]
    {Q₂ : Prism p.val T} (g₂ : Q₂.Hom (completedBP p J.normalization).obj.prism)
    (h₂ : Q₂.IsTransversal) (hc : G.IsICrystalline)
    (a : (D₀).source.Hom Q) (w : g.comp a = (D₀).hom)
    (b : (D₀).source.Hom Q₂) (v : g₂.comp b = (D₀).hom)
    (n : ℤ) (z : B ⊗[Â] tatePower N k n) :
    let d₁ : L₀ ≃ₗ[B] (ModuleCat.of B (Line g hQ)) := completedChange J p a hQ w
    let d₂ : L₀ ≃ₗ[B] (ModuleCat.of B (Line g₂ h₂)) := completedChange J p b h₂ v
    haveI : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d₁
    haveI : Module.Invertible B (ModuleCat.of B (Line g₂ h₂)) := Module.Invertible.congr d₂
    lineMap (d₁.symm.trans d₂) n (receivedTate N k p J g hQ hc a w n z) =
      receivedTate N l p J g₂ h₂ hc b v n (signedFractionChange N k l p J hc n z) := by
  intro d₁ d₂
  have : Module.Invertible B (ModuleCat.of B (Line g hQ)) := Module.Invertible.congr d₁
  have : Module.Invertible B (ModuleCat.of B (Line g₂ h₂)) := Module.Invertible.congr d₂
  exact tateFibreComparison_transport N k l p J (d₁.symm.trans d₂) _ _ hc
    (receivedAdams_transport N p J g hQ g₂ h₂ hc a w b v) n z

end TwoPresentations

end Masullo.ADIV.TateTwist
