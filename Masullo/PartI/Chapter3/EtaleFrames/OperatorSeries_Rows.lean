module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Strings

/-!
# A functorial resolution for each category of strings

The universal family supplies strict naturality for all vertical transformations, including arbitrary maps between different choices of resolutions.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open ComposableArrows

namespace Series

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D) (G : ObjectProperty C) (W : MorphismProperty C)

variable {J : Type u} [SmallCategory J] {n : ℕ}

/-- A replacement on all the strings in one length, with vertical naturality. -/
structure Replacement (n : ℕ) where
  diagram : Strings P n ⥤ ComposableArrows C n
  map : diagram ⟶ Strings.forget P n
  good (x : Strings P n) (j : Fin (n+1)) : G ((diagram.obj x).obj j)
  weak (x : Strings P n) (j : Fin (n+1)) : W ((map.app x).app j)

theorem replace (s : Steps (J := Strings P n) P G W) :
    Nonempty (Replacement P G W n) := by
  obtain ⟨Y,a,hY,ha⟩ := resolve P G W s (universal P n) (universal_rows P n)
  exact ⟨⟨Y.flip,transpose a,fun x j => hY j x,fun x j => ha j x⟩⟩

end Series

end Masullo.Complete.EInfinity.OperatorDescent
