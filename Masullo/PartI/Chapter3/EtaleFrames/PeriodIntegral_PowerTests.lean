module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Kummer
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodResidue_Correction

/-!
# The actual period tests as a Barratt–Eccles algebra

Paper: Complete I.3.5.3.1, pp. 102–103. The alternating complex of these Witt test rings is identified with the continuous Kummer cochains in every degree.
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

/-- Regularity on the actual Witt test coefficients, by the linear edge
coordinates on Kummer cochains. -/
theorem power_regular (m : SimplexCategory) :
    IsSMulRegular ((PC).obj m) (show (Qb).ring from μ) := by
  have := powerComplex_isIso c F s
  let e := asIso ((powerComplex c F s).f m.len)
  exact (e.toLinearEquiv.isSMulRegular_congr μ).mpr (towerTerms_regular c b U m.len).2

/-- The algebra on the nerve of the Witt tests, before décalage. -/
@[expose] def powerBE : BEAlgebra RW := (cochainsBE W).obj PC

theorem powerBE_regular : Regular (R := RW) μ (powerBE c F s) :=
  cochainsBE_regular PC (power_regular c F s)

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

/-- The actual maps of tests give a strict map of algebras. -/
@[expose] def powerComparison : envelopeBE c F ⟶ powerBE c F s :=
  (cochainsBE W).map (IntegralQPeriod.comparison c F s)
end Masullo.Complete.EInfinity.BEDecalage.Residue
