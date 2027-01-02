module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Initial

/-!
# Prepending a resolved vertex

The second factorization at the next vertex already carries the required arrow over the horizontal arrow of the original string.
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

theorem prepend (X : ComposableArrows (J ⥤ C) (n+1)) {L M : J ⥤ C}
    (t : L ⟶ X.left) (i : L ⟶ M) (p : M ⟶ X.left) (gM : Good G M)
    (hp : ∀ j, W (p.app j)) (e : i ≫ p = t) (h : Lifts G W X.δ₀ (p ≫ X.map' 0 1)) :
    Lifts G W X t := by
  obtain ⟨Y,a,l,gY,ha,hl⟩ := h
  have w : (Y.precomp l).map' 0 1 ≫ app' a 0 = p ≫ X.map' 0 1 := by
    rw [append_first]
    exact hl
  refine ⟨Y.precomp l,homMkSucc p a w,i,?_,?_,e⟩
  · rintro ⟨_ | k,hk⟩
    · exact gM
    · exact gY ⟨k,Nat.lt_of_succ_lt_succ hk⟩
  · rintro ⟨_ | k,hk⟩ j
    · exact hp j
    · exact ha ⟨k,Nat.lt_of_succ_lt_succ hk⟩ j

end Series

end Masullo.Complete.EInfinity.OperatorDescent
