module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Cover

/-!
# The prescribed map on the latching subcomplex

Gluing the old row to all degenerate simplices gives a map of simplicial sets.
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

theorem values_match (hi : Rowwise i) (p : Partial i f (n+1))
    (t : SimplexCategoryᵒᵖ) (j k : Option (Fin (n+1)))
    (y : (pieces (X := X) (Y := Y) n j).obj t) (z : (pieces (X := X) (Y := Y) n k).obj t)
    (e : (into i n j).app t y = (into i n k).app t z) :
    (values i f p j).app t y = (values i f p k).app t z := by
  have he := congrArg Subtype.val e
  cases j <;> cases k
  · have hm := hi.inject (n+1)
    have h : y = z := map_inj (i.app (op ⦋n+1⦌)) t he
    rw [h]
  · rename_i k
    exact agree_cross i f hi p t k y z he
  · rename_i j
    exact (agree_cross i f hi p t j z y he.symm).symm
  · rename_i j k
    exact agree_degen i f p t j k y z he

theorem glue_latch (hi : Rowwise i) (p : Partial i f (n+1)) :
    ∃ g : (latch i (n+1) : SSet) ⟶ Z _⦋n+1⦌,
      old i (n+1) ≫ g = f.app (op ⦋n+1⦌) ∧
        ∀ j : Fin (n+1), lower i j ≫ g = p.row n (by omega) ≫ Z.σ j := by
  obtain ⟨g,hg⟩ := glue _ (into i n) (values i f p) (cover i n) (values_match i f hi p)
  exact ⟨g,hg none,fun j => hg (some j)⟩

end Masullo.Complete.EInfinity.OperatorDescent
