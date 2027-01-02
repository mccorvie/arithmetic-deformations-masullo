module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Face

/-!
# Forgetting the markings on a completed diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The canonical comparison with the unmarked diagram is the identity on every chart on which we made choices.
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

local notation "pr" => WithTerminal.map (Marked.forgetLists c)

theorem forget_node (x : J) : (pr).obj (node c V H x) = SmallCharts.node c V H x := by
  by_cases h : Nontrivial ((qTarget Qb).obj (V.obj x))
  · rw [node_of c V H x h, SmallCharts.node_of c V H x h]
    rfl
  · rw [node_empty c V H x h, SmallCharts.node_empty c V H x h]
    rfl

theorem forget_natural
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y))
    {x y : J} (f : x ⟶ y) :
    (pr).map (collapseMap c V H maps f) ≫ eqToHom (forget_node c V H y) =
      eqToHom (forget_node c V H x) ≫ SmallCharts.collapseMap c V H f := by
  by_cases hy : Nontrivial ((qTarget Qb).obj (V.obj y))
  · have hx := SmallCharts.pull c V f hy
    have e : (pr).map ((inc).map (arrow c V H maps f hx hy)) =
        (inc).map (SmallCharts.arrow c V H f hx hy) := rfl
    rw [collapseMap_of c V H maps f hx hy, SmallCharts.collapseMap_of c V H f hx hy,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, e, eqToHom_map, eqToHom_map]
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl
  · exact (SmallCharts.empty_terminal c V H y hy).hom_ext _ _

/-- Projecting to unmarked charts agrees with collapsing just the empty charts. -/
@[expose] def forgetIso
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y)) :
    collapse c V H maps ⋙ (pr) ≅ SmallCharts.collapse c V H :=
  NatIso.ofComponents (fun x => eqToIso (forget_node c V H x))
    fun f => forget_natural c V H maps f

end Principal.FramedDiagram

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
