module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Morphism

/-!
# Functorial collapse to the category with a terminal chart

Paper: Complete I.3.5.3.1, pp. 102–103. Empty completions are allowed throughout an arbitrary diagram.
For each nonempty target the composition is the one on smooth rings.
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

theorem collapseMap_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    collapseMap c V H (f ≫ g) = collapseMap c V H f ≫ collapseMap c V H g := by
  by_cases hz : Nontrivial ((qTarget Qb).obj (V.obj z))
  · have hy := pull c V g hz
    have hx := pull c V f hy
    have e : arrow c V H (f ≫ g) hx hz = arrow c V H f hx hy ≫ arrow c V H g hy hz :=
      congrArg ULift.up (V.map_comp f g)
    erw [collapseMap_of c V H _ hx hz, collapseMap_of c V H _ hx hy,
      collapseMap_of c V H _ hy hz, e, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · exact (empty_terminal c V H z hz).hom_ext _ _

/-- The diagram of charts after identifying all zero completions. -/
@[expose] def collapse : J ⥤ Um where
  obj := node c V H
  map := collapseMap c V H
  map_id := collapseMap_id c V H
  map_comp := collapseMap_comp c V H

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
