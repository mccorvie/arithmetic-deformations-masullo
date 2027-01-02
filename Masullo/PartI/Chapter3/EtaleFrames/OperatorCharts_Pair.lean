module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Images

/-!
# Unions of markings over a fixed chart

Paper: Complete I.3.5.3.1, pp. 102–103. Keep either étale coordinate system. The two sets of integral units and the two lists of completed units are separately united.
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

/-- Adjoin finitely many integral units while keeping the same étale coordinates. -/
@[expose] def enlargeFrame (U : Finset E.objˣ) : VerySmallFrame E.obj where
  d := F.d
  x := F.x
  etale := F.etale
  units := F.units ∪ U
  coord_mem j := by
    obtain ⟨a, h, r⟩ := F.coord_mem j
    exact ⟨a, Finset.mem_union_left _ h, r⟩
  generate := top_unique (F.generate.ge.trans (Algebra.adjoin_mono
    (Set.image_mono (show (F.units : Set E.objˣ) ⊆
      (↑(F.units ∪ U) : Set E.objˣ) from fun _ h => Finset.mem_union_left _ h))))

/-- The integral image of a union lies in the union of the two lists. -/
@[expose] def mergeLists :
    Set.Ici ((enlargeFrame F G.units).completedUnits (.period c)) := by
  refine ⟨s.val ∪ t.val, ?_⟩
  change VerySmallFrame.unitImage (integralInput Qb E) (F.units ∪ G.units) ⊆ s.val ∪ t.val
  rw [VerySmallFrame.unitImage, Finset.image_union]
  exact Finset.union_subset_union s.property t.property

/-- The common marking of a pair over a single smooth ring. -/
@[expose] def merged (h : Nontrivial ((qTarget (.period c)).obj E)) : Marked c :=
  ⟨E, enlargeFrame F G.units, mergeLists c F G s t, h⟩

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
