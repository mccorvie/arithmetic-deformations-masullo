module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Latching

/-!
# Partial maps on simplicial spaces

Record actual maps of vertical simplicial sets and the horizontal face and degeneracy equations.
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

/-- Horizontal maps below a specified dimension, agreeing on the original subdiagram. -/
structure Partial (m : ℕ) where
  row (n : ℕ) (h : n < m) : Y _⦋n⦌ ⟶ Z _⦋n⦌
  agrees (n : ℕ) (h : n < m) : i.app (op ⦋n⦌) ≫ row n h = f.app (op ⦋n⦌)
  face {n : ℕ} (h : n+1 < m) (k : Fin (n+2)) :
    Y.δ k ≫ row n (by omega) = row (n+1) h ≫ Z.δ k
  degen {n : ℕ} (h : n+1 < m) (k : Fin (n+1)) :
    Y.σ k ≫ row (n+1) h = row n (by omega) ≫ Z.σ k

/-- Empty horizontal range. -/
@[expose] def initial : Partial i f 0 where
  row _ h := False.elim (by omega)
  agrees _ h := False.elim (by omega)
  face h _ := False.elim (by omega)
  degen h _ := False.elim (by omega)

theorem degen_square {n : ℕ} (p : Partial i f (n+1)) (j : Fin (n+1)) :
    X.σ j ≫ f.app (op ⦋n+1⦌) =
      i.app (op ⦋n⦌) ≫ p.row n (by omega) ≫ Z.σ j := by
  rw [σ_naturality,← Category.assoc,p.agrees]

end Masullo.Complete.EInfinity.OperatorDescent
