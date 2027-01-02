module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Rows

/-!
# Weak arrows over identities

The cancellation law suffices to see that a morphism between two resolutions of the same object is weak at the source.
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

/-- Stability of the class used for resolutions over the fixed base. -/
structure Weak : Prop where
  ident (x : C) : W (𝟙 x)
  comp {x y z : C} {f : x ⟶ y} {g : y ⟶ z} (hf : W f) (hg : W g) : W (f ≫ g)
  cancel {x y z : C} {f : x ⟶ y} {g : y ⟶ z} (hg : W g) (h : W (f ≫ g)) : W f
  vertical {x y : C} {f : x ⟶ y} (h : W f) : OverId P f

theorem weak_cast (h : Weak P W) {x y : C} (e : x = y) : W (eqToHom e) := by
  subst y
  exact h.ident x

end Series

end Masullo.Complete.EInfinity.OperatorDescent
