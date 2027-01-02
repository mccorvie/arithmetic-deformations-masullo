module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Resolution

/-!
# Resolving the first vertex

The relative factorization solves the length-zero lifting problem.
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

theorem lifts_zero (s : Steps (J := J) P G W) (X : ComposableArrows (J ⥤ C) 0)
    (hX : Rows P X) {L : J ⥤ C} (t : L ⟶ X.left)
    (hL : Family P L) (gL : Good G L) : Lifts G W X t := by
  obtain ⟨M,i,p,_,gM,hp,e⟩ := s.step t hL gL (hX 0)
  refine ⟨mk₀ M,homMk₀ p,i,fun _ => gM,?_,e⟩
  intro k j
  obtain rfl : k = 0 := by omega
  exact hp j

end Series

end Masullo.Complete.EInfinity.OperatorDescent
