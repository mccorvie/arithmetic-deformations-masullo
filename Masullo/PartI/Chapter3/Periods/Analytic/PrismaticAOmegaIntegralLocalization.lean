module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralTesting
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChart

/-!
# Integral comparison and all enlarged continuous cochains

Paper: Complete I.3.5.3.1, p. 102 and BS §17 Theorem 17.2.
The specified integral comparison satisfies the first normalization
equation for every allowed enlargement of the very small frame.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison InvertMu
open IntegralSource IntegralSource.FrameNerve
open scoped NormedField Valued Simplicial

open JacksonLog FixedAssembly
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
local notation "W₀" => Ainf c
local notation "μ" => periodMu c


/-- Compatibility with the actual direct restriction for every larger set of units. -/
theorem source_localized
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (invertMu μ).map ((source c E F).hom ≫ (GlobalComparison.frameDecalageIso c E F).hom) ≫
        (removeEta μ).hom.app (frameCochains c E F) ≫
          (invertMu μ).map ((liftComplex W₀).map (frameInflate c F s)) =
      (invertMu μ).map (directContinuous c F s) := by
  letI := integralNonunit c F s
  refine source_localized_of_koszul c F (source_koszul_of_integral c F ?_) s
  obtain rfl := periodPair_unique c pp (instPeriodPairCyclo c)
  exact Labelled.chart_integral c F

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
