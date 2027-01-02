module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Charts

/-!
# Coherence of the enlarged Kummer maps between charts

Paper: Complete I.3.5.3.1–2, pp. 102–104. The uniqueness of the index
in a finite set of units makes the lift functorial. This does not
require the scalar map to be injective.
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


private theorem uniqueChange (u v : Change c b b' U V) (h : u.baseMap = v.baseMap) :
    u = v := by
  have hi : u.index = v.index := by
    funext i
    apply t.val.equivFin.symm.injective
    apply Subtype.ext
    apply Units.ext
    rw [← periodUnits_val c G t, ← periodUnits_val c G t, ← u.image, ← v.image, h]
  cases u
  cases v
  congr

theorem Carries.refl : Carries c (𝟙 E) F F s s := by
  intro i
  refine ⟨i, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem Carries.trans (h : Carries c f F G s t) (k : Carries c g G H t v) :
    Carries c (f ≫ g) F H s v := by
  intro i
  obtain ⟨j, hj⟩ := h i
  obtain ⟨l, hl⟩ := k j
  refine ⟨l, ?_⟩
  rw [CategoryTheory.Functor.map_comp]
  exact (congrArg ((R).map g).hom hj).trans hl

theorem chartChange_id :
    chartChange c (𝟙 E) F F s s (Carries.refl c F s) = Change.identity c b U := by
  apply uniqueChange
  apply RingHom.ext
  intro x
  apply (EnlargedKummer.formalEquiv c F).injective
  rw [chartChange_over, formalChange_apply, CategoryTheory.Functor.map_id]
  rfl

theorem chartChange_comp (h : Carries c f F G s t) (k : Carries c g G H t v) :
    chartChange c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) =
      (chartChange c f F G s t h).comp (chartChange c g G H t v k) := by
  apply uniqueChange
  apply RingHom.ext
  intro x
  apply (EnlargedKummer.formalEquiv c H).injective
  dsimp only [Change.comp, RingHom.comp_apply]
  rw [chartChange_over, chartChange_over, chartChange_over,
    formalChange_apply, formalChange_apply, formalChange_apply, CategoryTheory.Functor.map_comp]
  rfl

theorem chartChange_frame (h : Carries c f F G s t) (i : Fin F.units.card) :
    (chartChange c f F G s t h).index (integralSlot Qb F s i) =
      imageSlot c f F G t (Carries.hasImages c f F G s t h) i := by
  apply t.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [← chartChange_index, integralSlot_val, imageSlot_val]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
