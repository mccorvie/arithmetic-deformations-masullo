module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Lift
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Reach

/-!
# The choice of markings contracts over every diagram of arrows

Paper: Complete I.3.5.3.1, pp. 102–103. The union of two markings supplies the joining maps. The lifts contract each category of marked strings and the same holds with any small parameter.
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

/-- The operation of uniting markings in the fibres of the projection. -/
@[expose] def unionOperation : Addition (forgetLists c) where
  pair e := pairAbove c e
  lift {x y x' y'} e e' a b h := by
    obtain ⟨A, L, i, a₀⟩ := x
    obtain ⟨B, M, j, b₀⟩ := y
    obtain ⟨A', L', i', a₁⟩ := x'
    obtain ⟨B', M', j', b₁⟩ := y'
    have r : A = B := congrArg Unmarked.base e
    have r' : A' = B' := congrArg Unmarked.base e'
    subst B
    subst B'
    have hf : (pr).map a = (pr).map b := by
      exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact lift_pairOf c L M L' M' i j i' j' a₀ a₁ a b (congrArg ULift.down hf)

theorem contractions (n : ℕ) :
    Nonempty (Strings.Contraction (forgetLists c) n) :=
  Union.contractions _ (reachable c) (unionOperation c) n

theorem contractions_param (T : Type 1) [SmallCategory T] (n : ℕ) :
    Nonempty (Strings.Contraction (withParam (forgetLists c) T) n) :=
  Union.contractions_param _ _ (reachable c) (unionOperation c) n

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
