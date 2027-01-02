module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodIntegral_PowerTests

/-!
# The integral comparison on Kummer tests

Paper: Complete I.3.5.3.1, pp. 102–103. Continuous division transfers through the degreewise isomorphism on the actual Witt tests. Both legs of the resulting span are strict algebra maps.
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

/-- The normalized evaluation into the actual cosimplicial coefficients
agrees with the given continuous evaluation in edge coordinates. -/
theorem power_factor :
    (inclusion M ≫ (Alt).map (nerveModulesMap cmp)) ≫ powerComplex c F s =
      inclusion M ≫ evaluationComplex c F s := by
  exact (Category.assoc _ _ _).trans
    (congrArg (inclusion M ≫ ·) (evaluationComplex_fac c F s))

theorem power_divisible (k : ℕ) :
    NormalDivisible (μ^k) cmp k := by
  have := powerComplex_isIso c F s
  let e := asIso ((powerComplex c F s).f k)
  intro x
  obtain ⟨y,hy⟩ := QInterval.evaluation_divisible c F s k x
  let z := ((inclusion M ≫ (Alt).map (nerveModulesMap cmp)).f k).hom x
  have hz : e.hom.hom z = μ₀^k • y :=
    (ConcreteCategory.congr_hom (congrArg (fun u => Hom.f u k) (power_factor c F s)) x).trans hy
  have hi : μ₀^k • e.inv.hom y = z := by
    rw [← map_smul, ← hz]
    exact ConcreteCategory.congr_hom e.hom_inv_id z
  exact ⟨e.inv.hom y,hi⟩

/-- The integral preimage algebra on the small envelope. -/
@[expose] def integralPowerSource : BEAlgebra RW :=
  Integral.source (powerBE_regular c F s) (powerComparison c F s)

/-- The projection to the given envelope algebra. -/
@[expose] def powerForget : integralPowerSource c F s ⟶ envelopeBE c F :=
  Integral.forget (powerBE_regular c F s) (powerComparison c F s)

/-- The map to décalage of the actual Witt test algebra. -/
@[expose] def powerLift : integralPowerSource c F s ⟶
    etaBE μ (powerBE c F s) (powerBE_regular c F s) :=
  Integral.lift (powerBE_regular c F s) (powerComparison c F s)

theorem powerForget_quasiIso : QuasiIso (powerForget c F s).map :=
  integral_quasiIso μ cmp (powerBE_regular c F s) (fun k _ => power_divisible c F s k)
end Masullo.Complete.EInfinity.BEDecalage.Residue
