module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Prepend

/-!
# Resolving strings of arbitrary length

Induct on the length while keeping the incoming object in the induction hypothesis.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open ComposableArrows

namespace Series

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D) (G : ObjectProperty C) (W : MorphismProperty C)

variable {J : Type u} [SmallCategory J] {n : ℕ}

theorem resolve_from (s : Steps (J := J) P G W) (X : ComposableArrows (J ⥤ C) n)
    (hX : Rows P X) {L : J ⥤ C} (t : L ⟶ X.left) (hL : Family P L) (gL : Good G L) :
    Lifts G W X t := by
  induction n generalizing L with
  | zero => exact lifts_zero P G W s X hX t hL gL
  | succ n ih =>
    obtain ⟨M,i,p,hM,gM,hp,e⟩ := s.step t hL gL (hX 0)
    exact prepend G W X t i p gM hp e
      (ih X.δ₀ (good_tail P X hX) (p ≫ X.map' 0 1) hM gM)

theorem resolve (s : Steps (J := J) P G W) (X : ComposableArrows (J ⥤ C) n)
    (hX : Rows P X) : ∃ Y : ComposableArrows (J ⥤ C) n, ∃ a : Y ⟶ X,
      (∀ k, Good G (Y.obj k)) ∧ ∀ k j, W ((a.app k).app j) := by
  obtain ⟨L,hL,gL,⟨t⟩⟩ := s.start (hX 0)
  obtain ⟨Y,a,_,gY,ha,_⟩ := resolve_from P G W s X hX t hL gL
  exact ⟨Y,a,gY,ha⟩

end Series

end Masullo.Complete.EInfinity.OperatorDescent
