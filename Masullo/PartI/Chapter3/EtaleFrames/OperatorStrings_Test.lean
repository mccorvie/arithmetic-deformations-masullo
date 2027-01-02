module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Zigzag

/-!
# Recognizing weak equivalences of nerves

No adjunction is needed for this test. The criterion applies to any pair of back-and-forth natural zigzags.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)


theorem nerve_weak (L : D ⥤ C) (h : Linked (P ⋙ L) (𝟭 C))
    (k : Linked (L ⋙ P) (𝟭 D)) : IsWeakHomotopyEquivalence (nerveMap P) := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  refine fun Z _ => ⟨fun φ => ⟨nerveMap L ≫ φ, ?_⟩, fun g g' hgg => ?_⟩
  · exact h.homotopy φ
  · obtain ⟨a⟩ := k.symm.homotopy g
    obtain ⟨b⟩ := k.homotopy g'
    obtain ⟨c⟩ := hgg
    obtain ⟨d⟩ := a.nonempty_trans (c.precomp (nerveMap L))
    exact d.nonempty_trans b


end Masullo.Complete.EInfinity.OperatorDescent
