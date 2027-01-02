module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Pair

/-!
# Lifting maps of unmarked smooth rings

Paper: Complete I.3.5.3.1, pp. 102–103. A joint frame for integral generators and a common list for the completed units give a lift over each receiving smooth ring.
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

/-- A receiving frame with the images of the integral generators added. -/
@[expose] def extendFrame : VerySmallFrame E'.obj :=
  enlargeFrame H (VerySmallFrame.unitImage f.hom.hom F.units)


theorem jointImages : IntegralImages f F (extendFrame f F H) :=
  fun _ h => Finset.mem_union_right _ (VerySmallFrame.unitImage_mem f.hom.hom h)

theorem reachable : Reach (forgetLists c) where
  start d := by
    obtain ⟨x, hx⟩ := forgetLists_obj c d
    exact ⟨x, ⟨eqToHom hx⟩⟩
  step x d u := by
    let a : x.base ⟶ d.base := u.down
    let y := extendFrame a x.frame d.frames.some
    let v := common c a x.frame y x.units ⊥
    let z : Marked c := ⟨d.base, y, v, d.good⟩
    let k : x ⟶ z := ⟨a, jointImages a x.frame d.frames.some,
      carries_common c a x.frame y x.units ⊥⟩
    refine ⟨z, k, rfl, ?_⟩
    exact (Category.comp_id u).symm

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
