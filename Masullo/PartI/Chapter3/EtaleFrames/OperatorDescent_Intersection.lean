module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Filtration

/-!
# Pulling a stage back along its next degeneracy

The inverse image is the corresponding stage one dimension below.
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

theorem stage_pre_zero (n : ℕ) :
    (stage i (n+1) 0).preimage (Y.σ (0 : Fin (n+1))) = stage i n 0 := by
  rw [stage_zero,stage_zero]
  ext a x
  exact sigma_old i 0 a x

theorem stage_pre_succ {n : ℕ} (k : Fin (n+1)) :
    (stage i (n+2) (k.val+1)).preimage (Y.σ k.succ) = stage i (n+1) (k.val+1) := by
  ext a x
  change (Y.σ k.succ).app a x ∈ (stage i (n+2) (k.val+1)).obj a ↔ _
  rw [stage_mem,stage_mem,sigma_old]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,hj,hz⟩
    let t : Fin (n+1) := ⟨j.val,by omega⟩
    have ht : t ≤ k := Nat.le_of_lt_succ hj
    exact ⟨t,hj,(sigma_prev t k ht a x).mp hz⟩
  · rintro ⟨j,hj,hz⟩
    exact ⟨j.castSucc,hj,(sigma_prev j k (Nat.le_of_lt_succ hj) a x).mpr hz⟩

theorem stage_pre {n : ℕ} (k : Fin (n+1)) :
    (stage i (n+1) k.val).preimage (Y.σ k) = stage i n k.val := by
  cases n with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (show k.val = 0 by omega)
    exact stage_pre_zero i 0
  | succ n =>
    cases k using Fin.cases with
    | zero => exact stage_pre_zero i (n+1)
    | succ k => exact stage_pre_succ i k

end Masullo.Complete.EInfinity.OperatorDescent
