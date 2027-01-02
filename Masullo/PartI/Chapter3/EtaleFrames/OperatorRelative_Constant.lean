module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Functor

/-!
# Reading off the constant vertical simplex

Evaluating the marked point of a string at the fundamental simplex recovers that string.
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


theorem evaluate_mark (x : ComposableArrows C n) :
    SSet.yonedaEquiv
      (lift (𝟙 (Δ[n] : SSet.{u})) (SSet.const ((marks P).atSimplex (op ⦋n⦌) x)) ≫
        evaluate P n) = x := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change x.map f ≫ 𝟙 _ = 𝟙 _ ≫ x.map f ≫ 𝟙 _
  rw [Category.id_comp]

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
