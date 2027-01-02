module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Evaluation

/-!
# Changing the horizontal parameter of evaluation

Precomposing a string with an ordinal map agrees with moving along the simplex.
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


theorem evaluate_horizontal (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Δ[m] ◁ nerveMap (reindex P (SimplexCategory.toCat.map f).toFunctor) ≫
        evaluate P m =
      stdSimplex.map f ▷ nerve (Strings P n) ≫ evaluate P n := rfl

theorem curry_horizontal {Q : SSet.{u}} (F : nerve C ⟶ Q) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (reindex P (SimplexCategory.toCat.map f).toFunctor) ≫
        curry (evaluate P m ≫ F) =
      curry (evaluate P n ≫ F) ≫ (pre (stdSimplex.map f)).app Q := by
  rw [← curry_natural_left,curry_pre_app,← Category.assoc,evaluate_horizontal,Category.assoc]

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
