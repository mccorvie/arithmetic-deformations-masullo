module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Canonical
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# The analytic conditions on the actual integral chart map

Paper: Complete I.3.5.3.1, pp. 102–103. This criterion checks the small tower alone. It also covers the empty chart.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory DerivedCategory Masullo.ADI.Scholze
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit GlobalComparison IntegralLift
attribute [local instance] HasDerivedCategory.standard

open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open JacksonLog PeriodChart ToricPresentation PeriodChange
open IntegralSource FixedAssembly FixedCech IntegralQPeriod
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

attribute [local instance] IntegralQPeriod.modelNonunit coordinateNonunit
open AlmostCech

/-- The comparison on the original chart is invertible once the two analytic legs
on the small frame are invertible. -/
theorem chartMap_of_acyclicity
    (ha : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E))
    (hs : IsIso (proEtaleToFormalSections c (smoothModel c E))) :
    IsIso (IntegralLift.chartMap c F) := by
  obtain rfl := periodPair_unique c pp (instPeriodPairCyclo c)
  by_cases hE : Nontrivial ((qTarget (.period c)).obj E)
  · have := integralNonunit c F ⊥
    exact (chartMap_isIso_iff c F).mpr (two_legs c E F ha hs)
  · have := not_nontrivial_iff_subsingleton.mp hE
    exact IntegralLift.chartMap_zero c F

/-- Coverwise almost exactness and principal Mayer–Vietoris suffice.
The map is independent of these hypotheses. -/
theorem chartMap_of_descent
    (h : PerfectoidCechObligation c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E))
    (hmv : FormalLeg.PrincipalMayerVietoris c (smoothModel c E)) :
    IsIso (IntegralLift.chartMap c F) :=
  chartMap_of_acyclicity c F (FrameMap.tilted c h) (FormalLeg.legTwo_isIso_of_mayerVietoris c E hmv)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
