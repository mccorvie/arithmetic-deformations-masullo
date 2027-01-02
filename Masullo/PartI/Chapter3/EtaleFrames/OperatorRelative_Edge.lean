module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Point

/-!
# The edge at each position

Evaluating a curried vertical edge at one position yields the corresponding component of the transformation.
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

theorem curry_entry (i : Fin (n+1)) :
    curry (evaluate P n ≫ F) ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Q =
      nerveMap (entry P i) ≫ F := by
  rw [curry_evalAt,← Category.assoc,evaluate_entry]

theorem curry_edge (a : ComposableArrows (Strings P n) 1) (i : Fin (n+1)) :
    ((Edge.mk' ((curry (evaluate P n ≫ F)).app (op ⦋1⦌) a)).map
      (evalAt (stdSimplex.obj₀Equiv.symm i) Q)).edge =
        ((nerve.edgeMk (a.hom.map.app i)).map F).edge := by
  change ((curry (evaluate P n ≫ F) ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Q).app (op ⦋1⦌)) a =
    F.app (op ⦋1⦌) (ComposableArrows.mk₁ ((entry P i).map a.hom))
  rw [curry_entry]
  apply congrArg (fun x => F.app (op ⦋1⦌) x)
  exact (congrArg (fun x => (nerveMap (entry P i)).app (op ⦋1⦌) x)
    (ComposableArrows.mk₁_hom a).symm).trans (nerveMap_app_mk₁ (entry P i) a.hom)

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
