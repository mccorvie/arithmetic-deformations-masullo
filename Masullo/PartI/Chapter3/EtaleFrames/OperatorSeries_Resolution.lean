module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Step

/-!
# A replacement with prescribed incoming map

The first leg in the replacement remains part of the data. It supplies the morphism needed when a vertex is prepended.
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

/-- The output of one induction on the horizontal length. -/
@[expose] def Lifts (X : ComposableArrows (J ⥤ C) n) {L : J ⥤ C} (t : L ⟶ X.left) : Prop :=
  ∃ Y : ComposableArrows (J ⥤ C) n, ∃ a : Y ⟶ X, ∃ i : L ⟶ Y.left,
    (∀ k, Good G (Y.obj k)) ∧ (∀ k j, W ((a.app k).app j)) ∧ i ≫ a.app 0 = t

theorem good_tail (X : ComposableArrows (J ⥤ C) (n+1)) (h : Rows P X) :
    Rows P X.δ₀ := fun i => h i.succ

theorem append_first {A : J ⥤ C} (Y : ComposableArrows (J ⥤ C) n) (a : A ⟶ Y.left) :
    (Y.precomp a).map' 0 1 = a :=
  Precomp.map_zero_one Y a

end Series

end Masullo.Complete.EInfinity.OperatorDescent
