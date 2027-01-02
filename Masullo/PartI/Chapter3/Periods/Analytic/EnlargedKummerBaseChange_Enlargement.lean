module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Functoriality

/-!
# Agreement with the existing maps for enlarging one frame

Paper: Complete I.3.5.3.1–2, pp. 102–104. For a list inclusion in
the same chart the new map agrees with the map used by the period
comparison, from the auxiliary rings to the completed integral closures.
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
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v


variable (s' : Set.Ici (F.completedUnits (.period c)))
local notation "inc" hs:max => slots (s := s.val) (t := s'.val) hs
local notation "incT" hs:max => enlarge c F s s' hs

theorem Carries.inclusion (hs : s ≤ s') : Carries c (𝟙 E) F F s s' := by
  intro i
  refine ⟨(inc hs) i, ?_⟩
  rw [CategoryTheory.Functor.map_id, slots_val]
  rfl

local notation "incC" hs:max => chartChange c (𝟙 E) F F s s' (Carries.inclusion c F s s' hs)

theorem chartChange_inclusion_index (hs : s ≤ s') (i : Fin s.val.card) :
    (incC hs).index i = (inc hs) i := by
  apply s'.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [← chartChange_index, CategoryTheory.Functor.map_id, slots_val]
  rfl

theorem chartChange_inclusion_level (hs : s ≤ s') (n : ℕ) :
    (incC hs).atLevel n = (incT hs).app n := by
  apply aux_ext
  · intro x
    rw [Change.atLevel_base, TowerMap.over, chartChange_over]
    congr 1
    apply (EnlargedKummer.formalEquiv c F).injective
    rw [formalChange_apply, CategoryTheory.Functor.map_id]
    rfl
  · intro i
    rw [Change.atLevel_root, chartChange_inclusion_index, enlarge_eq, reindex_root]

theorem chartChange_inclusion_generic (hs : s ≤ s') (x : GenericLimit c b U) :
    (incC hs).generic x = (incT hs).generic x := by
  obtain ⟨n, y, rfl⟩ := exists_stage c b U x
  have h : (incC hs).atK n = (incT hs).atK n := by
    apply generic_ext q
    intro a
    rw [Change.atK_apply, chartChange_inclusion_level, TowerMap.atK_apply]
  rw [Change.generic_intoK, h, TowerMap.generic_intoK]

theorem chartChange_inclusion_completed (hs : s ≤ s') :
    (incC hs).completed = (incT hs).completed := by
  apply finish_ext c b U
  intro x
  have h : (incC hs).onPlus x = (incT hs).onPlus x := by
    apply Subtype.ext
    rw [Change.onPlus_val, TowerMap.onPlus_val, chartChange_inclusion_generic]
  rw [Change.completed_finish, h, TowerMap.completed_finish]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
