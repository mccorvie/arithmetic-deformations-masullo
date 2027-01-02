module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Partial

/-!
# Passing faces past degeneracies

The two outer cases use the previous dimension. The identity cases do not require a previous row.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite SimplicialObject

variable {X Y : SimplicialObject SSet.{u}} (i : X ⟶ Y)

variable {Z : SimplicialObject SSet.{u}} (f : X ⟶ Z)

variable {n : ℕ}

theorem lower_left (p : Partial i f (n+2))
    (j : Fin (n+1)) (k : Fin (n+2)) (h : k ≤ j.castSucc) :
    Y.σ j.succ ≫ Y.δ k.castSucc ≫ p.row (n+1) (by omega) =
      p.row (n+1) (by omega) ≫ Z.σ j.succ ≫ Z.δ k.castSucc := by
  rw [← Category.assoc,Y.δ_comp_σ_of_le h,Z.δ_comp_σ_of_le h,Category.assoc,
    p.degen,← Category.assoc,p.face,Category.assoc]

theorem lower_right (p : Partial i f (n+2))
    (j : Fin (n+1)) (k : Fin (n+2)) (h : j.castSucc < k) :
    Y.σ j.castSucc ≫ Y.δ k.succ ≫ p.row (n+1) (by omega) =
      p.row (n+1) (by omega) ≫ Z.σ j.castSucc ≫ Z.δ k.succ := by
  rw [← Category.assoc,Y.δ_comp_σ_of_gt h,Z.δ_comp_σ_of_gt h,Category.assoc,
    p.degen,← Category.assoc,p.face,Category.assoc]

end Masullo.Complete.EInfinity.OperatorDescent
