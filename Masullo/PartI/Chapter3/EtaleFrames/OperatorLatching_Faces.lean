module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Partial

/-!
# Compatibility on the matching faces

Twice restricting a prospective new simplex is independent of the order of the two faces.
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

/-- The relations of codimension two. -/
@[expose] def Faces {Z : SimplicialObject SSet.{u}} {D : SSet.{u}} :
    ∀ n : ℕ, (Fin (n+2) → (D ⟶ Z _⦋n⦌)) → Prop
  | 0, _ => True
  | m+1, d => ∀ j k : Fin (m+2), j ≤ k →
      d j.castSucc ≫ Z.δ k = d k.succ ≫ Z.δ j

theorem faces (p : Partial i f (n+1)) :
    Faces (Z := Z) n (fun j => Y.δ j ≫ p.row n (by omega)) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro j k hj
    rw [Category.assoc,← p.face,← Category.assoc,← Y.δ_comp_δ hj,Category.assoc,
      Category.assoc (Y.δ k.succ),p.face]

end Masullo.Complete.EInfinity.OperatorDescent
