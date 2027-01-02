module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Simplicial

/-!
# Functoriality of the completed diagram

Paper: Complete I.3.5.3.1, pp. 102–103. This diagram keeps the markings on the nonempty locus, as required by the comparison on chain algebras.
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

theorem collapseMap_comp
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y))
    {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    collapseMap c V H maps (f ≫ g) = collapseMap c V H maps f ≫ collapseMap c V H maps g := by
  by_cases hz : Nontrivial ((qTarget Qb).obj (V.obj z))
  · have hy := SmallCharts.pull c V g hz
    have hx := SmallCharts.pull c V f hy
    have e : arrow c V H maps (f ≫ g) hx hz = arrow c V H maps f hx hy ≫ arrow c V H maps g hy hz :=
      Marked.Change.ext (V.map_comp f g)
    erw [collapseMap_of c V H maps _ hx hz, collapseMap_of c V H maps _ hx hy,
      collapseMap_of c V H maps _ hy hz, e, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · exact (empty_terminal c V H z hz).hom_ext _ _

/-- The diagram of charts after identifying all zero completions. -/
@[expose] def collapse
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y))
    : J ⥤ Um where
  obj := node c V H
  map := collapseMap c V H maps
  map_id := collapseMap_id c V H maps
  map_comp := collapseMap_comp c V H maps


end Principal.FramedDiagram

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
