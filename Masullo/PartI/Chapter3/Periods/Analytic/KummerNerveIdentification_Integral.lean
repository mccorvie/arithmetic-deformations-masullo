module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Charts
import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Integral_Imports

/-!
# The integral presheaf on the analytic period tower

The chart isomorphism gives the colimit before sheafification. Its
completion identifies with the plus ring of the perfectoid Huber pair.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => periodTower c F s
local notation "M" n:max => (periodModel c F s n)
local notation "D" n:max => FiniteModel.chart (M n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Y" => op (periodObject c F s)

local instance periodLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

/-- Paper: Complete I.3.5.3.1, p. 102. The uncompleted integral presheaf on
the source of the actual analytic cover is the integral closure. -/
def periodIntegralIso : (integralPresheaf S (analyticPlus X)).obj Y ≅ CommRingCat.of P :=
  integralOnTower S (analyticPlus X) V (sequence_transitions S V (periodStep c F s)) ≪≫
    (Functor.Final.colimitIso (opOp ℕ) ((V).op ⋙ analyticPlus X)).symm ≪≫
    HasColimit.isoOfNatIso (periodIntegralCharts c F s) ≪≫ normalizedColimitIso c b U

/-- Its completion, computed before sheafification. -/
def periodCompletedIso : (completedColimit S (analyticPlus X) q).obj Y ≅ CommRingCat.of B :=
  (completeRing q).mapIso (periodIntegralIso c F s)

/-- Identification with the plus ring of the perfectoid Huber pair. -/
def periodCompletedPlus : (completedColimit S (analyticPlus X) q).obj Y ≅
    CommRingCat.of (GenericRing.pair q B).plus :=
  periodCompletedIso c F s ≪≫ (periodPlusEquiv c F s).toCommRingCatIso

theorem periodCompleted_perfectoid :
    Perfectoid.IsIntegralPerfectoid q ((completedColimit S (analyticPlus X) q).obj Y) := by
  have := period_isIntegralPerfectoid c F s
  exact Perfectoid.IsIntegralPerfectoid.of_ringEquiv
    (periodCompletedIso c F s).commRingCatIsoToRingEquiv.symm

end Masullo.Foundations.PrismaticSite.AOmega
