module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Projection

/-!
# The vertices given by the strings themselves

These vertical vertices recover the ordinary nerves on both sides of the projection.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings

variable {n m : ℕ}


/-- Mark a string by the corresponding object in the category of strings. -/
@[expose] def marks : Marks (nerve C) (rows P) where
  atSimplex t x := ComposableArrows.mk₀ (⟨x⟩ : Strings P t.unop.len)
  natural _ _ := ComposableArrows.ext₀ rfl

/-- Mark each base string at its unique vertex. -/
@[expose] def discreteMarks (D : Type u) [SmallCategory D] :
    Marks (nerve D) (discreteRows D) where
  atSimplex _ x := ComposableArrows.mk₀ (Discrete.mk x)
  natural _ _ := ComposableArrows.ext₀ rfl

theorem projects : Projects (projection P) (nerveMap P) (marks P) (discreteMarks D) :=
  fun _ _ => ComposableArrows.ext₀ rfl

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
