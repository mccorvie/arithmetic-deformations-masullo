module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Compatible
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Glue

/-!
# A cover of the relative latching object

The index none is the old row and each remaining summand is the source of one degeneracy.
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

/-- Sources of the prescribed maps. -/
@[expose] def pieces (n : ℕ) : Option (Fin (n+1)) → SSet.{u}
  | none => X _⦋n+1⦌
  | some _ => Y _⦋n⦌

/-- Maps from the pieces into the latching object. -/
@[expose] def into (n : ℕ) : ∀ j, pieces (X := X) (Y := Y) n j ⟶ (latch i (n+1) : SSet)
  | none => old i (n+1)
  | some k => lower i k

/-- The prescribed value of the new map on each piece. -/
@[expose] def values (p : Partial i f (n+1)) :
    ∀ j, pieces (X := X) (Y := Y) n j ⟶ Z _⦋n+1⦌
  | none => f.app (op ⦋n+1⦌)
  | some k => p.row n (by omega) ≫ Z.σ k

theorem cover (n : ℕ) (t : SimplexCategoryᵒᵖ) (x : (latch i (n+1)).obj t) :
    ∃ j, ∃ y, (into i n j).app t y = x := by
  obtain ⟨x,hx⟩ := x
  rcases (latch_mem i n t _).mp hx with ⟨y,rfl⟩|⟨k,z,rfl⟩
  · exact ⟨none,y,rfl⟩
  · exact ⟨some k,z,rfl⟩

end Masullo.Complete.EInfinity.OperatorDescent
