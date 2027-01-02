module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedEdges_Values
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedEdges_Parameter
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodLifts
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Actions

/-!
# Congruence of all labelled vertices

Paper: Complete I.3.5.3.1, pp. 102–103. Ranks in the stabilized presentation are accounted for individually. A label taken from the tower is translated by a Kummer character. A padding label is constant.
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
variable (D : Stabilized F) {k n : ℕ}
local notation "nL" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "φ" => JacksonLog.fibre E
local notation "W₀" => WittVector q (PreTilt O q)
local notation "W" => WittVector q (PreTilt T q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
attribute [local instance] wNerve rNerve

theorem label_action (g h : Gₛ) (j : Fin ((nL)+D.e)) :
    towerScalars c b V μ ∣
      AOmega.wittAction c b V g (D.value c j) - AOmega.wittAction c b V h (D.value c j) := by
  apply action_of_label c b V g h
  induction j using Fin.addCases with
  | left i => exact Or.inr ⟨i,D.value_left c i⟩
  | right j => exact Or.inl (D.value_right c j)

theorem generator_congruent (k : ℕ) (i i' : Fin (k+1)) (j : Fin ((nL)+D.e)) :
    (QInterval.param (point c F k).obj : YV k) ∣
      generator c F D i j - generator c F D i' j := by
  apply nerve_divisible c b V k _ _ (nerve_param_point c F k)
  intro g
  erw [map_sub (EtaleKummerTower.periodMap q (Starred.point c b V g)),
    generator_point c F D i j g, generator_point c F D i' j g]
  exact label_action c F D _ _ _

theorem lifts_adjacent (i : Fin (n+1)) :
    QInterval.adjacent (lifts c F D ⦋n+1⦌) i :=
  fun j => generator_congruent c F D (n+1) i.succ i.castSucc j

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
