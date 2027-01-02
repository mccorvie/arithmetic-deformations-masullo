module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Faces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Squares

/-!
# Matching fibrations of simplicial spaces

Specify the matching object by its face maps and its universal property.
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

/-- A fibrant matching object in positive horizontal degree. -/
structure Matching (Z : SimplicialObject SSet.{u}) (n : ℕ) where
  obj : SSet.{u}
  proj : Z _⦋n+1⦌ ⟶ obj
  face : Fin (n+2) → (obj ⟶ Z _⦋n⦌)
  comm (k : Fin (n+2)) : proj ≫ face k = Z.δ k
  kan : KanComplex obj
  fib : Fibration proj
  lift {T : SSet.{u}} (v : Fin (n+2) → (T ⟶ Z _⦋n⦌)) :
    Faces (Z := Z) n v → ∃ g : T ⟶ obj, ∀ k, g ≫ face k = v k
  ext {T : SSet.{u}} (a b : T ⟶ obj) : (∀ k, a ≫ face k = b ≫ face k) → a = b

/-- Reedy fibrancy of a simplicial space. -/
structure Fibrant (Z : SimplicialObject SSet.{u}) : Prop where
  start : KanComplex (Z _⦋0⦌)
  next (n : ℕ) : Nonempty (Matching Z n)

theorem match_square (p : Partial i f (n+1)) (m : Matching Z n)
    (g : (latch i (n+1) : SSet) ⟶ Z _⦋n+1⦌)
    (ho : old i (n+1) ≫ g = f.app (op ⦋n+1⦌))
    (hd : ∀ j : Fin (n+1), lower i j ≫ g = p.row n (by omega) ≫ Z.σ j)
    (b : Y _⦋n+1⦌ ⟶ m.obj)
    (hb : ∀ k : Fin (n+2), b ≫ m.face k = Y.δ k ≫ p.row n (by omega)) :
    CommSq g (latch i (n+1)).ι m.proj b := by
  constructor
  apply m.ext
  intro k
  rw [Category.assoc,m.comm,Category.assoc,hb]
  exact glued_face i f p g ho hd k

end Masullo.Complete.EInfinity.OperatorDescent
