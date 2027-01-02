module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Inclusions

/-!
# Maps between unions

Paper: Complete I.3.5.3.1, pp. 102–103. Two parallel changes of markings over a common map of smooth rings extend together to the common refinements.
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

theorem integral_union (r : IntegralImages f F H) (r' : IntegralImages f G I) :
    IntegralImages f (enlargeFrame F G.units) (enlargeFrame H I.units) := by
  intro u hu
  rcases Finset.mem_union.mp hu with a | a
  · exact Finset.mem_union_left _ (r _ a)
  · exact Finset.mem_union_right _ (r' _ a)

theorem completed_union (a : Carries c f F H s v) (b : Carries c f G I t w) :
    Carries c f (enlargeFrame F G.units) (enlargeFrame H I.units)
      (mergeLists c F G s t) (mergeLists c H I v w) := by
  apply (completed_iff c f _ _ _ _).mpr
  intro u hu
  rcases Finset.mem_union.mp hu with r | r
  · exact Finset.mem_union_left _ ((completed_iff c f F H s v).mp a _ r)
  · exact Finset.mem_union_right _ ((completed_iff c f G I t w).mp b _ r)

theorem lift_pairOf (h : Nontrivial ((qTarget (.period c)).obj E))
    (k : Nontrivial ((qTarget (.period c)).obj E'))
    (a : (⟨E, F, s, h⟩ : Marked c) ⟶ ⟨E', H, v, k⟩)
    (b : (⟨E, G, t, h⟩ : Marked c) ⟶ ⟨E', I, w, k⟩)
    (hab : a.ring = b.ring) :
    ∃ r : (pairOf c F G s t h).obj ⟶ (pairOf c H I v w k).obj,
      (pairOf c F G s t h).l ≫ r = a ≫ (pairOf c H I v w k).l ∧
      (pairOf c F G s t h).r ≫ r = b ≫ (pairOf c H I v w k).r := by
  obtain ⟨f, fu, fc⟩ := a
  obtain ⟨g, gu, gc⟩ := b
  change f = g at hab
  subst g
  refine ⟨⟨f, integral_union f F G H I fu gu, completed_union c f F G H I s t v w fc gc⟩, ?_, ?_⟩
  · exact Change.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
  · exact Change.ext ((Category.id_comp f).trans (Category.comp_id f).symm)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
