module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Augment

/-!
# Projection of a resolution and its augmentation

The left projection sends every arrow vertical for the right projection to a weak arrow.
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


/-- Original object of a resolution. -/
@[expose] def projection : Choice G W ⥤ C where
  obj x := x.target
  map a := a.right

/-- Resolved object. -/
@[expose] def source : Choice G W ⥤ C where
  obj x := x.source
  map a := a.left

/-- The universal map to the original diagram. -/
@[expose] def augment : source G W ⟶ projection G W where
  app x := x.arrow
  naturality _ _ a := a.comm

theorem weak_of_over (h : Weak P W) {x y : Choice G W} (a : x ⟶ y)
    (ha : OverId (projection G W) a) : W ((source G W).map a) := by
  obtain ⟨e,he⟩ := ha
  have hw : W a.right := by
    change W ((projection G W).map a)
    rw [he]
    exact weak_cast P W h e
  apply h.cancel y.weak
  exact a.comm.symm ▸ h.comp x.weak hw

end Series

end Masullo.Complete.EInfinity.OperatorDescent
