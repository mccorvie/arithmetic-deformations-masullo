module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Low

/-!
# The mixed simplicial equations

Commutativity for every face of a prescribed degenerate simplex.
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

theorem lower_face (p : Partial i f (n+1)) (j : Fin (n+1)) (k : Fin (n+2)) :
    Y.σ j ≫ Y.δ k ≫ p.row n (by omega) =
      p.row n (by omega) ≫ Z.σ j ≫ Z.δ k := by
  by_cases h : k = j.castSucc
  · subst k
    rw [← Category.assoc,δ_comp_σ_self,δ_comp_σ_self,Category.id_comp,Category.comp_id]
  by_cases h' : k = j.succ
  · subst k
    rw [← Category.assoc,δ_comp_σ_succ,δ_comp_σ_succ,Category.id_comp,Category.comp_id]
  have hn : k.val ≠ j.val := fun e => h (Fin.ext e)
  have hs : k.val ≠ j.val+1 := fun e => h' (Fin.ext e)
  cases n with
  | zero => omega
  | succ n =>
    by_cases hlt : k.val < j.val
    · let j' : Fin (n+1) := ⟨j.val-1,by omega⟩
      let k' : Fin (n+2) := ⟨k.val,by omega⟩
      have ej : j'.succ = j := Fin.ext (show j.val-1+1 = j.val by omega)
      have ek : k'.castSucc = k := rfl
      rw [← ej,← ek]
      exact lower_left i f p j' k' (show k.val ≤ j.val-1 by omega)
    · let j' : Fin (n+1) := ⟨j.val,by omega⟩
      let k' : Fin (n+2) := ⟨k.val-1,by omega⟩
      have ej : j'.castSucc = j := rfl
      have ek : k'.succ = k := Fin.ext (show k.val-1+1 = k.val by omega)
      rw [← ej,← ek]
      exact lower_right i f p j' k' (show j.val < k.val-1 by omega)

end Masullo.Complete.EInfinity.OperatorDescent
