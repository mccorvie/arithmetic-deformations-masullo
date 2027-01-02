module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Successor

/-!
# Compatible lifts in all dimensions

The map in degree n is the last row after the first n+1 stages.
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

/-- Choose each extension using the preceding one. -/
@[expose] def sequence (hi : Rowwise i) (hz : Fibrant Z) : ∀ n, Partial i f n
  | 0 => initial i f
  | n+1 => (more i f hi hz (sequence hi hz n)).choose

theorem sequence_old (hi : Rowwise i) (hz : Fibrant Z) (k : ℕ) (hk : k < n) :
    (sequence i f hi hz (n+1)).row k (by omega) =
      (sequence i f hi hz n).row k hk := by
  rw [sequence]
  exact (more i f hi hz (sequence i f hi hz n)).choose_spec k hk

/-- The assembled row in each horizontal degree. -/
@[expose] def row (hi : Rowwise i) (hz : Fibrant Z) (k : ℕ) : Y _⦋k⦌ ⟶ Z _⦋k⦌ :=
  (sequence i f hi hz (k+1)).row k (by omega)

theorem row_face (hi : Rowwise i) (hz : Fibrant Z) (k : Fin (n+2)) :
    Y.δ k ≫ row i f hi hz n = row i f hi hz (n+1) ≫ Z.δ k := by
  have h := (sequence i f hi hz (n+2)).face (show n+1 < n+2 by omega) k
  rw [sequence_old i f hi hz n (by omega)] at h
  exact h

theorem row_degen (hi : Rowwise i) (hz : Fibrant Z) (k : Fin (n+1)) :
    Y.σ k ≫ row i f hi hz (n+1) = row i f hi hz n ≫ Z.σ k := by
  have h := (sequence i f hi hz (n+2)).degen (show n+1 < n+2 by omega) k
  rw [sequence_old i f hi hz n (by omega)] at h
  exact h

end Masullo.Complete.EInfinity.OperatorDescent
