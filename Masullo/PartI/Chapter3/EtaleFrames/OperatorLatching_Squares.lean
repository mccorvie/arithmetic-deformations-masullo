module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Glued
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Outer

/-!
# The relative latching and matching square

The latching map restricts to the prescribed values on every horizontal face.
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

theorem glued_face (p : Partial i f (n+1))
    (g : (latch i (n+1) : SSet) ⟶ Z _⦋n+1⦌)
    (ho : old i (n+1) ≫ g = f.app (op ⦋n+1⦌))
    (hd : ∀ j : Fin (n+1), lower i j ≫ g = p.row n (by omega) ≫ Z.σ j)
    (k : Fin (n+2)) :
    g ≫ Z.δ k = (latch i (n+1)).ι ≫ Y.δ k ≫ p.row n (by omega) := by
  apply latch_ext
  · rw [← Category.assoc,ho,← Category.assoc (old i (n+1))]
    change f.app _ ≫ _ = i.app _ ≫ Y.δ k ≫ _
    rw [← Category.assoc (i.app _),← δ_naturality i k,Category.assoc,p.agrees,δ_naturality]
  · intro j
    rw [← Category.assoc,hd,← Category.assoc (lower i j),Category.assoc]
    exact (lower_face i f p j k).symm

end Masullo.Complete.EInfinity.OperatorDescent
