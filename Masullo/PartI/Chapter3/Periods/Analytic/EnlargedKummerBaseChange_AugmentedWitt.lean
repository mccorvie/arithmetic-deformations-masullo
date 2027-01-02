module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ModelTransport

/-!
# The augmented Witt Čech comparison under refinement

Paper: Complete I.3.5.3.1, p. 102. The augmentation commutes with the coefficient change on the actual analytic sites.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

open GlobalComparison FixedCech AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow
open ConstantsAssembly DirectComparison.Refinement DirectComparison.BasePowers
open Masullo.Foundations.ChartSite.NormalizedLimit ComplexShape HomologicalComplex DerivedCategory
open scoped Simplicial
attribute [local instance] analyticPowerLimits analyticPowerPreserves fibreTarget
attribute [local instance 2000] frameSheafify frameGrothendieck
local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c E'
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hX
local notation "K" => ProEtale.analyticTopology Y hY
local notation "a" => affineGenericScalars c E
local notation "a'" => affineGenericScalars c E'
local notation "r" => affineGenericMap c f
local notation "u" => proChange r hX hY

local notation "X₀" => analyticPeriodModule c a hX
local notation "Y₀" => analyticPeriodModule c a' hY
local notation "W" => CategoryTheory.Functor.sheafPushforwardContinuous u (ModuleCat R : Type 2) J K
local notation "w" => wittModuleChange c r hX hY a a' (affineGenericScalars_natural c f)

theorem cechToSections_change (h : Carries c f F G s t) :
    Q.map (extendMap (wittCechChange c f F G s t h) embeddingUpNat) ≫
        PeriodCech.cechToSections c G t R Y₀ =
      PeriodCech.cechToSections c F s R X₀ ≫ singleWittChange c f := by
  rw [PeriodCech.cechToSections_eq_fixed, PeriodCech.cechToSections_eq_fixed]
  exact fromCech_change J K R u (analyticDiagram c f F G s t h)
    (fun i => (periodFibrePowers c F s i).proj)
    (fun i => (periodFibrePowers c G t i).proj)
    (fun i => (periodFibrePowers c F s i).power)
    (fun _ i j => (periodFibrePowers c F s _).select_proj (periodFibrePowers c F s _)
      (SimplexCategory.δ i).toOrderHom j)
    (PeriodCech.coversTop c F s)
    (fun i => (periodFibrePowers c G t i).power)
    (fun _ i j => (periodFibrePowers c G t _).select_proj (periodFibrePowers c G t _)
      (SimplexCategory.δ i).toOrderHom j)
    (PeriodCech.coversTop c G t) w

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
