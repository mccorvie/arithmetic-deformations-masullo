module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Constant

/-!
# The relative construction preserves the specified functor

Reading the relative construction recovers the input exactly, in all simplicial degrees.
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

variable [Quasicategory Q]

theorem read_relative (h : Inverts P F) : read Q (marks P) (relative P F h) = F := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change SSet.yonedaEquiv (ihomObj₀Equiv Δ[n] Q
      ((curry (evaluate P n ≫ F)).app (op ⦋0⦌) ((marks P).atSimplex (op ⦋n⦌) x))) =
    F.app (op ⦋n⦌) x
  erw [ihomObj₀Equiv_app (curry (evaluate P n ≫ F)),uncurry_curry]
  rw [← Category.assoc,SSet.yonedaEquiv_comp]
  exact congrArg (fun y => F.app (op ⦋n⦌) y) (evaluate_mark P x)

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
