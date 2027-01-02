module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Vertical
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Adding an empty chart preserves lifting of strings

Paper: Complete I.3.5.3.1, pp. 102–103. Every arrow to the adjoined empty chart lifts uniquely to
that chart, and no arrow returns to a nonempty chart.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory WithTerminal
universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
local notation "W" => WithTerminal.map P

theorem terminal_reach (r : Reach P) : Reach (W) where
  start d := by
    cases d with
    | of x =>
      obtain ⟨y, ⟨f⟩⟩ := r.start x
      exact ⟨of y, ⟨f⟩⟩
    | star => exact ⟨.star, ⟨𝟙 WithTerminal.star⟩⟩
  step x d f := by
    cases d with
    | star => exact ⟨.star, default, rfl, (starTerminal (C := D)).hom_ext _ _⟩
    | of d =>
      cases x with
      | star => exact (false_of_from_star (X := d) f).elim
      | of x =>
        obtain ⟨y, g, rfl, h⟩ := r.step x d f
        rw [eqToHom_refl, Category.comp_id] at h
        exact ⟨of y, g, rfl, h.trans (Category.comp_id _).symm⟩

theorem terminal_over {x y : C} {f : x ⟶ y} :
    OverId (W) (incl.map f) ↔ OverId P f := by
  constructor
  · rintro ⟨e,h⟩
    change of (P.obj x) = of (P.obj y) at e
    refine ⟨of.inj e, ?_⟩
    exact incl.map_injective (by rw [eqToHom_map]; exact h)
  · rintro ⟨e,h⟩
    exact ⟨congrArg of e, show incl.map (P.map f) = _ by rw [h, eqToHom_map]⟩

end Masullo.Complete.EInfinity.OperatorDescent.Union
