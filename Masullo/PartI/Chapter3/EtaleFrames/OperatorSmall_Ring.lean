module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Base
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# The chart map on an arbitrary diagram of very small rings

Paper: Complete I.3.5.3.1, pp. 102–103. A chart has nonempty completion or contributes the terminal
value. No homomorphism from a ring with zero completion can have
nonzero target completion.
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

namespace SmallCharts

variable {J : Type 1} [SmallCategory J] (V : J ⥤ smoothZ.FullSubcategory)
  (H : ∀ j, VerySmallFrame (V.obj j).obj)
local notation "Um" => WithTerminal (Unmarked c)
local notation "inc" => WithTerminal.incl

theorem pull {x y : J} (f : x ⟶ y) (hy : Nontrivial ((qTarget Qb).obj (V.obj y))) : Nontrivial ((qTarget Qb).obj (V.obj x)) := by
  have := hy
  let u := ((qTarget Qb).map (V.map f)).hom
  refine ⟨0, 1, fun e => ?_⟩
  have g := congrArg u e
  rw [map_zero, map_one] at g
  exact zero_ne_one g

/-- A chart with nonzero completion, without a distinguished frame. -/
@[expose] def live (x : J) (h : Nontrivial ((qTarget Qb).obj (V.obj x))) : Unmarked c :=
  ⟨V.obj x, ⟨H x⟩, h⟩

/-- Collapse all charts with empty completion to the added terminal chart. -/
@[expose] def node (x : J) : Um :=
  if h : Nontrivial ((qTarget Qb).obj (V.obj x)) then .of (live c V H x h) else .star

theorem node_of (x : J) (h : Nontrivial ((qTarget Qb).obj (V.obj x))) :
    node c V H x = .of (live c V H x h) := dite_eq_left h

theorem node_empty (x : J) (h : ¬Nontrivial ((qTarget Qb).obj (V.obj x))) :
    node c V H x = .star := dite_eq_right h

def empty_terminal (x : J) (h : ¬Nontrivial ((qTarget Qb).obj (V.obj x))) : IsTerminal (node c V H x) := by
  rw [node_empty c V H x h]
  exact WithTerminal.starTerminal

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
