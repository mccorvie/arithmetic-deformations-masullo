module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSignedNaturality_Conormal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCompletedComparison

/-!
# Naturality of the signed Tate comparisons

Complete II.3.8.1.2, p. 207. The conormal comparison in the imported leaf is
unconditional. Over B we keep the transport of the projective class explicit.
In particular, a common normalization on the quotient does not enter the
hypothesis on the two lifts.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k l : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "H" => adamsSecond N p J

open Masullo.ADIV.PrimeComparison.TateBoundedLine Masullo.ADIV.TateTransversalLift

section Factorization

variable {U : ModuleCat.{u} (CompletedBase J.prism p)} [Module.Invertible (CompletedBase J.prism p) U]
  (e : adamsSecond N p J ≃ₗ[CompletedBase J.prism p] linePower U (-1))

private def onAdams (hc : G.IsICrystalline) (n : ℤ) :
    linePower (dualLine H) n ≃ₗ[B] linePower U n :=
  have := adamsSecond_invertible N p J hc
  (TensorProduct.lid B (linePower (dualLine H) n)).symm.trans
    (reducePower (M := H) (Λ := U) ((TensorProduct.lid B H).trans e) n)

private theorem onAdams_mul (hc : G.IsICrystalline) (m n : ℤ)
    (x : linePower (dualLine H) m) (y : linePower (dualLine H) n) :
    haveI := adamsSecond_invertible N p J hc
    onAdams N p J e hc (m + n) (lineMul (dualLine H) m n (x ⊗ₜ y)) =
      lineMul U m n (onAdams N p J e hc m x ⊗ₜ onAdams N p J e hc n y) :=
  have := adamsSecond_invertible N p J hc
  reducePower_mul (M := H) (Λ := U) ((TensorProduct.lid B H).trans e) n 1 x y

private theorem onAdams_negOne (hc : G.IsICrystalline) (x : linePower (dualLine H) (-1)) :
    haveI := adamsSecond_invertible N p J hc
    onAdams N p J e hc (-1) x = e (dualPowerNegOne H x) := by
  have := adamsSecond_invertible N p J hc
  refine (reducePower_negOne (M := H) (Λ := U) ((TensorProduct.lid B H).trans e) 1 x).trans ?_
  exact congrArg e (one_smul B _)

private theorem factor_adams (hc : G.IsICrystalline) (n : ℤ) :
    (tateAdams N k p J hc n).trans (onAdams N p J e hc n) =
      tateFibreComparison N k p J e hc n := by
  have := tateLineOne_invertible N k hc
  have := adamsSecond_invertible N p J hc
  refine congrFun (RespectsProducts.ext_negOne (S := B) (M := tateLineOne N k) (Λ := U)
    (Φ := tateFibreComparison N k p J e hc)
    (Ψ := fun i => (tateAdams N k p J hc i).trans (onAdams N p J e hc i))
    (fun m i x y => tateFibreComparison_mul N k p J e hc m i 1 x y) ?_ ?_) n
  · intro m i x y
    exact (congrArg (onAdams N p J e hc (m + i)) (tateAdams_mul N k p J hc m i 1 x y)).trans
      (onAdams_mul N p J e hc m i _ _)
  · intro x
    refine (onAdams_negOne N p J e hc (tateAdams N k p J hc (-1) (1 ⊗ₜ[Â] x))).trans ?_
    exact (congrArg e ((tateAdams_negOne N k p J hc 1 x).trans
      (inverseTateAdams_tmul N k p J hc 1 _).symm)).trans
        (tateFibreComparison_negOne N k p J e hc 1 x).symm

/-- Paper: Complete II.3.8.1.2, p. 207. With the projective class fixed,
the comparison over B commutes with the signed change of fractions. -/
theorem tateFibreComparison_fraction (hc : G.IsICrystalline) (n : ℤ)
    (z : B ⊗[Â] tatePower N k n) :
    tateFibreComparison N l p J e hc n (signedFractionChange N k l p J hc n z) =
      tateFibreComparison N k p J e hc n z := by
  rw [← factor_adams, ← factor_adams]
  exact congrArg (onAdams N p J e hc n) ((tateAdams N l p J hc n).apply_symm_apply _)

end Factorization

section Presentations

variable {U W : ModuleCat.{u} (CompletedBase J.prism p)}
  [Module.Invertible (CompletedBase J.prism p) U] [Module.Invertible (CompletedBase J.prism p) W]
  (d : U ≃ₗ[CompletedBase J.prism p] W)
  (e : adamsSecond N p J ≃ₗ[CompletedBase J.prism p] linePower U (-1))
  (f : adamsSecond N p J ≃ₗ[CompletedBase J.prism p] linePower W (-1))

/-- Paper: Complete II.3.8.1.2, p. 207. Transport of the distinguished
projective class in weight minus one, before taking the quotient by J. -/
@[expose] def TransportsAdamsClass : Prop :=
  ∀ y : H, lineMap d (-1) (e y) = f y

private theorem change_target (hc : G.IsICrystalline) (h : TransportsAdamsClass N p J d e f)
    (n : ℤ) :
    (tateFibreComparison N k p J e hc n).trans (lineMap d n) =
      tateFibreComparison N k p J f hc n := by
  have := tateLineOne_invertible N k hc
  refine congrFun (RespectsProducts.ext_negOne (S := B) (M := tateLineOne N k) (Λ := W)
    (Φ := tateFibreComparison N k p J f hc)
    (Ψ := fun i => (tateFibreComparison N k p J e hc i).trans (lineMap d i))
    (fun m i x y => tateFibreComparison_mul N k p J f hc m i 1 x y) ?_ ?_) n
  · intro m i x y
    exact (congrArg (lineMap d (m + i)) (tateFibreComparison_mul N k p J e hc m i 1 x y)).trans
      (lineMap_mul d i _ _)
  · intro x
    exact (congrArg (lineMap d (-1)) (tateFibreComparison_negOne N k p J e hc 1 x)).trans
      ((h _).trans (tateFibreComparison_negOne N k p J f hc 1 x).symm)

/-- Paper: Complete II.3.8.1.2, p. 207. Transport of the projective class
implies naturality over B for all signed powers and both fraction choices. -/
theorem tateFibreComparison_transport (hc : G.IsICrystalline)
    (h : TransportsAdamsClass N p J d e f) (n : ℤ) (z : B ⊗[Â] tatePower N k n) :
    lineMap d n (tateFibreComparison N k p J e hc n z) =
      tateFibreComparison N l p J f hc n (signedFractionChange N k l p J hc n z) :=
  (DFunLike.congr_fun (change_target N k p J d e f hc h n) z).trans
    (tateFibreComparison_fraction N k l p J f hc n z).symm


/-- Paper: Complete II.3.8.1.2, p. 207. The pairing on opposite powers
is unchanged by simultaneous transport of the source and target. -/
theorem tateFibreComparison_transport_pairing (hc : G.IsICrystalline)
    (h : TransportsAdamsClass N p J d e f) (n : ℤ)
    (x : B ⊗[Â] tatePower N k (-n)) (y : B ⊗[Â] tatePower N k n) :
    linePairing W n
      (tateFibreComparison N l p J f hc (-n) (signedFractionChange N k l p J hc (-n) x) ⊗ₜ
        tateFibreComparison N l p J f hc n (signedFractionChange N k l p J hc n y)) =
    linePairing U n (tateFibreComparison N k p J e hc (-n) x ⊗ₜ tateFibreComparison N k p J e hc n y) := by
  exact (congrArg₂ (fun a b => linePairing W n (a ⊗ₜ b))
    (tateFibreComparison_transport N k l p J d e f hc h (-n) x).symm
    (tateFibreComparison_transport N k l p J d e f hc h n y).symm).trans
      (lineMap_pairing d n _ _)

end Presentations

section Completed

open TauCeti
open scoped PowerSeries

local notation "Pₚ" => completedBP p J.normalization
local notation "K" => completedCover J p
local notation "L" => ModuleCat.of B (CompletedLine J p)

local instance instSignedDelta : DeltaRing p.val (Pₚ).obj.carrier⟦X⟧ := (K).delta
local instance instSignedCompleted : Module.Invertible B L := completed_invertible J p

/-- Paper: Complete II.3.8.1.2, p. 207. The same lift has the prescribed
quotient normalization for either marking. This tests a fixed lift only. -/
theorem isAdamsLift_fraction_iff (hc : G.IsICrystalline) (e : H ≃ₗ[B] linePower L (-1)) :
    IsAdamsLift N k p J (completedFibre N p J) hc e ↔
      IsAdamsLift N l p J (completedFibre N p J) hc e := by
  let _ := (baseQuotient N p J).toAlgebra
  constructor
  · intro h y
    exact (h y).trans (DFunLike.congr_fun (fibreLog_fraction N k l p J hc) _)
  · intro h y
    exact (h y).trans (DFunLike.congr_fun (fibreLog_fraction N l k p J hc) _)

variable {T : Type u} [CommRing T] [DeltaRing p.val T] [IsNoetherianRing T]
  {P : Prism p.val T} {g : P.Hom (completedBP p J.normalization).obj.prism}

local instance instSignedPresentation (hP : P.IsTransversal) : Module B (Line g hP) :=
  inferInstanceAs (Module (Pₚ).obj.carrier (Line g hP))

/-- Paper: Complete II.3.8.1.2, p. 207. For any receiving transversal
presentation the positive line changes by the actual completed map.
Transport on the inverse power is a separate hypothesis over B. -/
theorem tateFibreComparison_completedChange (hc : G.IsICrystalline)
    (a : (K).source.Hom P) (hP : P.IsTransversal) (w : g.comp a = (K).hom)
    (e : H ≃ₗ[B] linePower L (-1))
    (f : H ≃ₗ[B] linePower (ModuleCat.of B (Line g hP)) (-1)) :
    let d : L ≃ₗ[B] (ModuleCat.of B (Line g hP)) := completedChange J p a hP w
    haveI : Module.Invertible B (ModuleCat.of B (Line g hP)) := Module.Invertible.congr d
    TransportsAdamsClass N p J d e f →
      ∀ (n : ℤ) (z : B ⊗[Â] tatePower N k n),
        lineMap d n (tateFibreComparison N k p J e hc n z) =
          tateFibreComparison N l p J f hc n (signedFractionChange N k l p J hc n z) := by
  intro d
  have : Module.Invertible B (ModuleCat.of B (Line g hP)) := Module.Invertible.congr d
  exact tateFibreComparison_transport N k l p J d e f hc

end Completed

end Masullo.ADIV.TateTwist
