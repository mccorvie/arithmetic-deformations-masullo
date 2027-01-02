module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedEdges_Pointwise
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerComplex
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Normalized

/-!
# The parameter on the geometric power

Paper: Complete I.3.5.3.1, pp. 102–103. The q-PD parameter is regular and takes the value μ at each point of the labelled Kummer power.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod IntegralSource Selection
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "V" => units c F
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)

open scoped TensorProduct Simplicial
local notation "nL" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "W₀" => WittVector q (PreTilt O q)
local notation "W" => WittVector q (PreTilt T q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
attribute [local instance] wNerve rNerve

theorem nerve_param (k : ℕ) :
    QInterval.param (point c F k).obj = EtaleKummerTower.periodMap q (show O →+* N k from sc k) (μ) := by
  change EtaleKummerTower.periodMap q (show O →+* N k from sc k) (WittVector.teichmuller q c.ε) - 1 = _
  rw [map_sub, map_one]

theorem nerve_regular (k : ℕ) : IsRegular (QInterval.param (point c F k).obj) := by
  rw [nerve_param]
  exact isRegular_iff_mem_nonZeroDivisors.mpr (regularMu c (show O →+* N k from sc k) (reg_nerve c b V k))

theorem nerve_param_point (k : ℕ) (g : Hₛ k) :
    EtaleKummerTower.periodMap q (Starred.point c b V g)
      (QInterval.param (point c F k).obj : YV k) = towerScalars c b V μ := by
  rw [nerve_param, towerScalars_eq]
  exact period_comp (r := q) (show O →+* N k from sc k) _ (towerBase c b V) (scalars c F k g) _

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
