module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Markings
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Realization

/-!
# The marked Čech diagram over all smooth rings

Paper: Complete I.3.5.3.1, pp. 102–103. Any degree, refinement and ordinal operator is included. Charts with zero completion are sent to the terminal chart.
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
local notation "Qb" => QBase.period c


open Masullo.Complete.EInfinity

namespace Principal.Tuple.Factor

/-- The diagram of all framed Čech factors, using their own minimal lists of completed units. -/
@[expose] def charts : Factor ⥤ WithTerminal (Marked c) :=
  FramedDiagram.collapse c rings frames images

/-- The underlying unmarked diagram agrees with the geometric diagram of intersections. -/
@[expose] def unmarked : charts c ⋙ WithTerminal.map (Marked.forgetLists c) ≅
    SmallCharts.collapse c rings frames :=
  FramedDiagram.forgetIso c rings frames images

/-- Whole input diagram for the integral comparison of chain algebras. -/
@[expose] def evaluations :=
  charts c ⋙ Marked.Boundary.inputs c

theorem eval_live (X : Factor) (h : Nontrivial ((qTarget Qb).obj (rings.obj X))) :
    (charts c).obj X = .of ⟨rings.obj X, frames X, ⊥, h⟩ :=
  FramedDiagram.node_of c rings frames X h

theorem eval_empty (X : Factor) (h : ¬Nontrivial ((qTarget Qb).obj (rings.obj X))) :
    (charts c).obj X = .star :=
  FramedDiagram.node_empty c rings frames X h

end Principal.Tuple.Factor

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
