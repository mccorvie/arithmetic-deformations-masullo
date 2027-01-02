module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Forget

/-!
# Extending the framed diagram across zero completion

Paper: Complete I.3.5.3.1, pp. 102–103. A target with nonzero completion forces the same property at its source. All remaining arrows land at a terminal object.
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

namespace Principal.FramedDiagram

variable {J : Type 1} [SmallCategory J] (V : J ⥤ smoothZ.FullSubcategory)
  (H : ∀ j, VerySmallFrame (V.obj j).obj)
local notation "Um" => WithTerminal (Marked c)
local notation "inc" => WithTerminal.incl

open VerySmallFrame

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


/-- A map on the nonempty part with the two required conditions on units. -/
@[expose] def arrow
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y))
    {x y : J} (f : x ⟶ y) (hx : Nontrivial ((qTarget Qb).obj (V.obj x)))
    (hy : Nontrivial ((qTarget Qb).obj (V.obj y))) :
    live c V H x hx ⟶ live c V H y hy :=
  ⟨V.map f, maps f, carries c (V.map f) (H x) (H y) (maps f)⟩

end Principal.FramedDiagram

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
