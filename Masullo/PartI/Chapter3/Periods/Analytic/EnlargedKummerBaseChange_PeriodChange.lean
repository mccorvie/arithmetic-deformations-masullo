module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_AugmentedWitt

/-!
# The period Čech map under change of frame

Paper: Complete I.3.5.3.1, p. 102. The change on the period side is the derived pullback of the completed period complex along the smooth formal map.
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

@[expose] def proEtaleChange :
    formalProEtaleSections c (smoothModel c E) ⟶ formalProEtaleSections c (smoothModel c E') :=
  (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
    (modelPeriodChange c f)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]

attribute [local instance] periodNerve_nonunit

theorem wittCechToModel_change (h : Carries c f F G s t) :
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
        (Q.map (extendMap (wittCechChange c f F G s t h) embeddingUpNat)) ≫
        PeriodCech.wittCechToModel c G t =
      PeriodCech.wittCechToModel c F s ≫ proEtaleChange c f := by
  rw [PeriodCech.wittCechToModel_eq, PeriodCech.wittCechToModel_eq, proEtaleChange]
  erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  apply congrArg
  erw [← Category.assoc, cechToSections_change, Category.assoc, completeToModel_change,
    Category.assoc]
  rfl

theorem periodCechToModel_change (h : Carries c f F G s t) :
    (liftComplex (Ainf c)).map (chartCochains c f F G s t h) ≫ periodCechToModel c G t =
      periodCechToModel c F s ≫ proEtaleChange c f :=
  period_change_of_witt c f F G s t h _ (wittCechToModel_change c f F G s t h)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
