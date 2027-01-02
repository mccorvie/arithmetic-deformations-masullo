module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Pair

/-!
# The inclusions into the union

Paper: Complete I.3.5.3.1, pp. 102–103. Over one smooth ring the union comes with two vertical morphisms. Either one detects equality of maps out of it.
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

open Masullo.Complete.EInfinity OperatorDescent
open OperatorDescent.Union

namespace Marked
variable {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F G : VerySmallFrame E.obj) (H I : VerySmallFrame E'.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c))) (w : Set.Ici (I.completedUnits (.period c)))
local notation "R" => qTarget Qb
local notation "pr" => forgetLists c

/-- The two markings over a common base have a common refinement over that base. -/
@[expose] def pairOf (h : Nontrivial ((qTarget (.period c)).obj E)) :
    Pair (forgetLists c) ⟨E, F, s, h⟩ ⟨E, G, t, h⟩ where
  obj := merged c F G s t h
  l := ⟨𝟙 E, integral_of_subset F (enlargeFrame F G.units)
    (fun _ ha => Finset.mem_union_left G.units ha),
      completed_of_subset c F (enlargeFrame F G.units) s (mergeLists c F G s t)
        (fun _ ha => Finset.mem_union_left t.val ha)⟩
  r := ⟨𝟙 E, integral_of_subset G (enlargeFrame F G.units)
    (fun _ ha => Finset.mem_union_right F.units ha),
      completed_of_subset c G (enlargeFrame F G.units) t (mergeLists c F G s t)
        (fun _ ha => Finset.mem_union_right s.val ha)⟩
  left := ⟨rfl, rfl⟩
  right := ⟨rfl, rfl⟩
  joint {z} a b ha _ := by
    apply Change.ext
    exact (Category.id_comp a.ring).symm.trans
      ((congrArg Change.ring ha).trans (Category.id_comp b.ring))

/-- Extend this pair to any fibre, using equality only of the base rings. -/
@[expose] def pairAbove {x y : Marked c} (e : (pr).obj x = (pr).obj y) :
    Pair (forgetLists c) x y := by
  obtain ⟨A, L, i, a⟩ := x
  obtain ⟨B, M, j, b⟩ := y
  have h : A = B := congrArg Unmarked.base e
  subst B
  exact pairOf c L M i j a

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
