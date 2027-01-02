module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Intersection

/-!
# Weak equivalence of relative latching inclusions

The old row suffices at stage zero. Each successor follows by cobase change and cancellation.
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

/-- Rowwise monic weak equivalence of simplicial spaces. -/
structure Rowwise : Prop where
  inject (n : ℕ) : Mono (i.app (op ⦋n⦌))
  weak (n : ℕ) : IsWeakHomotopyEquivalence (i.app (op ⦋n⦌))

theorem stage_weak (h : Rowwise i) (n k : ℕ) (hk : k ≤ n) :
    IsWeakHomotopyEquivalence (stage i n k).ι := by
  induction n generalizing k with
  | zero =>
    have := h.inject 0
    have := h.weak 0
    exact weak_range (i.app (op ⦋0⦌))
  | succ n ih =>
    induction k with
    | zero =>
      have := h.inject (n+1)
      have := h.weak (n+1)
      rw [stage_zero]
      exact weak_range _
    | succ k ik =>
      let t : Fin (n+1) := ⟨k,hk⟩
      let U := stage i (n+1) k
      have hm := sigma_mono (Y := Y) t
      have hw : IsWeakHomotopyEquivalence (U.preimage (Y.σ t)).ι := by
        change IsWeakHomotopyEquivalence
          ((stage i (n+1) t.val).preimage (Y.σ t)).ι
        rw [stage_pre]
        exact ih k (by omega)
      have hl := enlarge U (Y.σ t)
      have he : IsWeakHomotopyEquivalence
          (Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ Subcomplex.range (Y.σ t)) ≫
            (U ⊔ Subcomplex.range (Y.σ t)).ι) := ik (by omega)
      rw [stage_step i n t]
      exact IsWeakHomotopyEquivalence.of_precomp
        (Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ Subcomplex.range (Y.σ t))) _

theorem latching_lift (h : Rowwise i) (n : ℕ) {A B : SSet.{u}} (p : A ⟶ B)
    [Fibration p] [KanComplex B] : HasLiftingProperty (stage i n n).ι p := by
  have := stage_weak i h n n le_rfl
  exact good_llp _ _ ⟨inferInstance,inferInstance⟩

end Masullo.Complete.EInfinity.OperatorDescent
