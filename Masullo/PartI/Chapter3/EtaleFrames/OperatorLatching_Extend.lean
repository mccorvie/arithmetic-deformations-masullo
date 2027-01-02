module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Step

/-!
# Adding a row to a partial map

Use the previously chosen rows unchanged in all lower degrees.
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

/-- Extension of a dependent list by its final entry. -/
@[expose] def append (p : Partial i f n) (a : Y _⦋n⦌ ⟶ Z _⦋n⦌) (k : ℕ) (hk : k < n+1) :
    Y _⦋k⦌ ⟶ Z _⦋k⦌ :=
  if h : k < n then p.row k h else (show n = k by omega) ▸ a

theorem append_old (p : Partial i f n) (a : Y _⦋n⦌ ⟶ Z _⦋n⦌) (k : ℕ) (hk : k < n) :
    append i f p a k (by omega) = p.row k hk := by
  rw [append,dif_pos hk]

theorem append_last (p : Partial i f n) (a : Y _⦋n⦌ ⟶ Z _⦋n⦌) :
    append i f p a n (by omega) = a := by
  rw [append,dif_neg (lt_irrefl n)]

theorem append_agrees (p : Partial i f n) (a : Y _⦋n⦌ ⟶ Z _⦋n⦌)
    (ha : i.app (op ⦋n⦌) ≫ a = f.app (op ⦋n⦌))
    (k : ℕ) (hk : k < n+1) :
    i.app (op ⦋k⦌) ≫ append i f p a k hk = f.app (op ⦋k⦌) := by
  by_cases h : k < n
  · rw [append_old i f p a k h,p.agrees]
  obtain rfl : k = n := by omega
  rw [append_last]
  exact ha

end Masullo.Complete.EInfinity.OperatorDescent
