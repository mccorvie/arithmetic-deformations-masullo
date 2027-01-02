module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Base

/-!
# Testing maps of completed lists on units

Paper: Complete I.3.5.3.1, pp. 102–103. Express the index condition as inclusion of the direct image of the finite set of units. This formulation is preserved by unions.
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

theorem completed_iff :
    Carries c f F H s v ↔
      ∀ a ∈ s.val, Units.map ((R).map f).hom.toRingHom.toMonoidHom a ∈ v.val := by
  constructor
  · intro h a ha
    let i := s.val.equivFin (⟨a, ha⟩ : s.val)
    obtain ⟨j, hj⟩ := h i
    have hj' : Units.map ((R).map f).hom.toRingHom.toMonoidHom
        (s.val.equivFin.symm i).val = (v.val.equivFin.symm j).val := Units.ext hj
    dsimp only [i] at hj'
    rw [Equiv.symm_apply_apply] at hj'
    exact hj'.symm ▸ (v.val.equivFin.symm j).property
  · intro h i
    let j : v.val := ⟨_, h _ (s.val.equivFin.symm i).property⟩
    refine ⟨v.val.equivFin j, ?_⟩
    rw [Equiv.symm_apply_apply]
    rfl

theorem completed_of_subset (h : s.val ⊆ t.val) :
    Carries c (𝟙 E) F G s t := by
  apply (completed_iff c (𝟙 E) F G s t).mpr
  intro a ha
  rw [CategoryTheory.Functor.map_id]
  exact h ha

theorem integral_of_subset (h : F.units ⊆ G.units) :
    IntegralImages (𝟙 E) F G :=
  fun _ ha => h ha

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
