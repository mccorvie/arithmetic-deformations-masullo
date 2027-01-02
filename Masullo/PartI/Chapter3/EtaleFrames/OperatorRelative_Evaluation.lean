module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Weak

/-!
# Evaluation of a string at a simplex

The first variable is the position in the string. The second is a simplex of vertical transformations between strings.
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


/-- The diagonal evaluation functor on a pair of simplices. -/
@[expose] def evaluateAt (n : ℕ) {t : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj t) (a : (nerve (Strings P n)).obj t) :
    ComposableArrows C t.unop.len :=
  (SimplexCategory.toCat.map (stdSimplex.objEquiv x)).toFunctor.prod'
    (a ⋙ forget P n) ⋙ evaluationUncurried (Fin (n+1)) C

/-- Simplicial family of evaluations on all choices of the string. -/
@[expose] def evaluate (n : ℕ) :
    (Δ[n] : SSet.{u}) ⊗ nerve (Strings P n) ⟶ nerve C where
  app _ := ↾fun x => evaluateAt P n x.1 x.2
  naturality _ _ _ := rfl

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
