module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Cancellation

/-!
# Elements of the relative latching object

The old row and the individual degeneracies cover the subcomplex degree by degree.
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

/-- The old row and all the horizontal degeneracies. -/
@[expose] def latch (n : ℕ) : (Y _⦋n⦌).Subcomplex := stage i n n

theorem latch_mem (n : ℕ) (a : SimplexCategoryᵒᵖ) (x : (Y _⦋n+1⦌).obj a) :
    x ∈ (latch i (n+1)).obj a ↔ (∃ y, (i.app (op ⦋n+1⦌)).app a y = x) ∨
      ∃ j : Fin (n+1), ∃ z, (Y.σ j).app a z = x := by
  rw [latch,stage_mem]
  exact or_congr Iff.rfl (exists_congr fun j => and_iff_right j.isLt)

/-- The inclusion of the old row. -/
@[expose] def old (n : ℕ) : X _⦋n⦌ ⟶ (latch i n : SSet) :=
  (latch i n).lift (i.app (op ⦋n⦌)) (by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_sup_left)

/-- The degeneracy to the latching subcomplex. -/
@[expose] def lower {n : ℕ} (k : Fin (n+1)) : Y _⦋n⦌ ⟶ (latch i (n+1) : SSet) :=
  (latch i (n+1)).lift (Y.σ k) (by
    intro a x hx
    exact (latch_mem i n a x).mpr (.inr ⟨k,hx⟩))

theorem latch_ext {T : SSet.{u}} {n : ℕ} (a b : (latch i (n+1) : SSet) ⟶ T)
    (ho : old i (n+1) ≫ a = old i (n+1) ≫ b)
    (hd : ∀ k : Fin (n+1), lower i k ≫ a = lower i k ≫ b) : a = b := by
  ext t x
  obtain ⟨x,hx⟩ := x
  rcases (latch_mem i n t x).mp hx with ⟨y,rfl⟩|⟨k,z,rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ho t) y
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hd k) t) z

end Masullo.Complete.EInfinity.OperatorDescent
