module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Extend

/-!
# Extending a partial map through a horizontal degree

The gluing and matching equations apply at the new degree and all lower equations are inherited.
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

theorem more (hi : Rowwise i) (hz : Fibrant Z) (p : Partial i f n) :
    ∃ q : Partial i f (n+1), ∀ k (hk : k < n), q.row k (by omega) = p.row k hk := by
  cases n with
  | zero =>
    obtain ⟨a,ha⟩ := start i f hi hz
    exact ⟨{ row := append i f p a
             agrees := append_agrees i f p a ha
             face := fun h _ => False.elim (by omega)
             degen := fun h _ => False.elim (by omega) }, append_old i f p a⟩
  | succ n =>
    obtain ⟨a,ha,hf,hd⟩ := step i f hi hz p
    refine ⟨{ row := append i f p a
              agrees := append_agrees i f p a ha
              face := ?_
              degen := ?_ }, append_old i f p a⟩
    · intro m h j
      rw [append_old i f p a m (by omega)]
      by_cases hm : m < n
      · rw [append_old i f p a (m+1) (by omega),p.face]
      · obtain rfl : m = n := by omega
        rw [append_last]
        exact hf j
    · intro m h j
      rw [append_old i f p a m (by omega)]
      by_cases hm : m < n
      · rw [append_old i f p a (m+1) (by omega),p.degen]
      · obtain rfl : m = n := by omega
        rw [append_last]
        exact hd j

end Masullo.Complete.EInfinity.OperatorDescent
