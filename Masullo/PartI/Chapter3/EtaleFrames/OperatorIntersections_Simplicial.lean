module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Diagram

/-!
# Maps in the completed diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Use the original ring homomorphism on nonempty charts and the terminal map in the remaining case.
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

/-- The map on collapsed charts. -/
@[expose] def collapseMap
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y))
    {x y : J} (f : x ⟶ y) : node c V H x ⟶ node c V H y :=
  if h : Nontrivial ((qTarget Qb).obj (V.obj y)) then
    eqToHom (node_of c V H x (SmallCharts.pull c V f h)) ≫
      (inc).map (arrow c V H maps f (SmallCharts.pull c V f h) h) ≫ eqToHom (node_of c V H y h).symm
  else (empty_terminal c V H y h).from _

theorem collapseMap_of
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y))
    {x y : J} (f : x ⟶ y) (hx : Nontrivial ((qTarget Qb).obj (V.obj x))) (hy : Nontrivial ((qTarget Qb).obj (V.obj y))) :
    collapseMap c V H maps f = eqToHom (node_of c V H x hx) ≫
      (inc).map (arrow c V H maps f hx hy) ≫ eqToHom (node_of c V H y hy).symm := dite_eq_left hy

theorem collapseMap_id
    (maps : ∀ {x y : J} (f : x ⟶ y), IntegralImages (V.map f) (H x) (H y))
    (x : J) : collapseMap c V H maps (𝟙 x) = 𝟙 _ := by
  by_cases h : Nontrivial ((qTarget Qb).obj (V.obj x))
  · have e : arrow c V H maps (𝟙 x) h h = 𝟙 _ :=
      Marked.Change.ext (V.map_id x)
    erw [collapseMap_of c V H maps _ h h, e, CategoryTheory.Functor.map_id, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  · exact (empty_terminal c V H x h).hom_ext _ _


end Principal.FramedDiagram

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
