module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Identity

/-!
# Descending the original relative functor

The resulting equivalence lives in the quasicategory of functors out of the ordinary nerve of the total category.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings

variable {n m : ℕ}


variable {Q : SSet.{u}} (F : nerve C ⟶ Q)

/-- Descent under independent contractions of the categories of strings. -/
theorem descend_relative [Quasicategory Q] (h : Inverts P F)
    (hc : ∀ k : ℕ, Nonempty (Contraction P k)) :
    ∃ g : nerve D ⟶ Q, Equivalent Q F (nerveMap P ≫ g) := by
  obtain ⟨g,hg⟩ := descend P hc (relative P F h)
  rw [read_relative] at hg
  exact ⟨g,hg⟩

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
