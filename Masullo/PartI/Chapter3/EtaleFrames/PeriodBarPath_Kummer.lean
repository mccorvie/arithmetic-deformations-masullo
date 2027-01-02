module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Integral
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodIntegral_Kummer
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Kummer

/-!
# The normalized Kummer square

Paper: Complete I.3.5.3.1, pp. 102–103. The two strict arrows through the integral preimage realize the named cochain map, with the prescribed powers of the cyclotomic parameter.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Scholze Masullo.Foundations
open PrismaticSite PrismaticSite.AOmega PrismaticSite.EnlargedKummer
open IntegralQPeriod PeriodChart Masullo.Foundations.ChartSite
open TauCeti TauCeti.Perfectoid BEPeriods
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "Qb" => QBase.period c
local notation "W" => Ainf c
local notation "RW" => CommRingCat.of (Ainf c)
local notation "P" => framePolynomial (QBase.period c) F
local notation "N" => smallNerve (QBase.period c) E (framePolynomial (QBase.period c) F)
local notation "M" => levelModules N
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "PC" => @IntegralQPeriod.coefficients p _ c pp E (tests c F s)
local notation "PM" => levelModules (@IntegralQPeriod.coefficients p _ c pp E (tests c F s))
local notation "CC" => continuousCochains c b U
local notation "μ" => BEPeriods.parameter c

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

open Masullo.Foundations.ChartSite.NormalizedLimit

local notation "W₀" => WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ))
local notation "μ₀" => (WittVector.teichmuller (p : ℕ) (Cyclo.ε c) - 1)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "cmp" => IntegralQPeriod.comparison c F s

open Masullo.ADI.Scholze
local notation "e" => ComplexShape.embeddingUpNat
local notation "Xₙ" => HomologicalComplex.extend (NormalizedLimit.normComplex M) e
local notation "Yₙ" => HomologicalComplex.extend (CC) e

/-- The identification of the source complex on the Kummer chart. -/
@[expose] def envelopePath : Xₙ ⟶ (envelopeBE c F).X :=
  fromNormalized N

theorem envelopePath_quasiIso : QuasiIso (envelopePath c F) :=
  fromNormalized_quasiIso N

/-- The identification of the target before taking décalage. -/
@[expose] def powerPath : Yₙ ⟶ (powerBE c F s).X :=
  @fromCochains W₀ _ PC CC (powerComplex c F s) (powerComplex_isIso c F s)

theorem powerPath_quasiIso : QuasiIso (powerPath c F s) :=
  @fromCochains_quasiIso W₀ _ PC CC (powerComplex c F s) (powerComplex_isIso c F s)

theorem power_square :
    envelopePath c F ≫ (powerComparison c F s).map =
      IntegralLift.underlying c F s ≫ powerPath c F s := by
  exact @comparison_square W₀ _ N PC CC cmp (powerComplex c F s) (powerComplex_isIso c F s)
    _ (power_factor c F s)

/-- The named integral lift agrees, already before localization, after
moving to a common source whose projection to the bar is fixed. -/
theorem kummer_triangle :
    ∃ l : Xₙ ⟶ (integralPowerSource c F s).X,
      l ≫ (powerForget c F s).map = envelopePath c F ∧
      l ≫ (powerLift c F s).map =
        IntegralLift.kummer c F s ≫ (etaComplex (R := W₀) μ₀).map (powerPath c F s) := by
  apply integral_factor (powerBE_regular c F s) (powerComparison c F s)
    (IntegralLift.negative (NormalizedLimit.normComplex M))
  erw [power_square c F s]
  exact (IntegralLift.kummer_realizes c F s).post (powerPath c F s)

end Masullo.Complete.EInfinity.BEDecalage.Residue
