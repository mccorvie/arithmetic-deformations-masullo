module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Join

/-!
# Comparison after a vertical weak equivalence

Paper: Complete I.3.5.3.1, pp. 102–103. The fold of the double mapping cylinder is a weak equivalence. Descent along it gives a common comparison for the two endpoint diagrams.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {X Y Z : SimplicialObject SSet.{u}} (p : X ⟶ Y)

/-- Precompose a vertical homotopy. -/
@[expose] def Vertical.pull {U : SimplicialObject SSet.{u}} {a b : Y ⟶ Z}
    (h : Vertical a b) (k : U ⟶ Y) : Vertical (k ≫ a) (k ≫ b) where
  app m := k.app m ▷ Δ[1] ≫ h.app m
  atZero m := by rw [ι₀_comp_assoc, h.atZero]; rfl
  atOne m := by rw [ι₁_comp_assoc, h.atOne]; rfl
  natural f := by
    rw [← Category.assoc, ← comp_whiskerRight, k.naturality, comp_whiskerRight,
      Category.assoc, h.natural, Category.assoc]

variable {Q S : SSet.{u}} [Quasicategory Q]

theorem compare_ends (hw : ∀ n : ℕ, IsWeakHomotopyEquivalence (p.app (op ⦋n⦌)))
    {a b : Y ⟶ space Q} (h : Vertical (p ≫ a) (p ≫ b)) :
    ∃ t : Y ⟶ space Q, Nonempty (Vertical a t) ∧ Nonempty (Vertical b t) := by
  obtain ⟨t,⟨w⟩⟩ := descend_space (foldCyl p) Q (fold_weak p hw) (joinEnds p h)
  have h₀ := w.pull (pushout.inr (front p) p)
  have h₁ := w.pull (back p ≫ pushout.inl (front p) p)
  rw [join_left, ← Category.assoc, left_foldCyl, Category.id_comp] at h₀
  rw [join_right, ← Category.assoc, right_foldCyl, Category.id_comp] at h₁
  exact ⟨t, ⟨h₀⟩, ⟨h₁⟩⟩

end Masullo.Complete.EInfinity.OperatorDescent
