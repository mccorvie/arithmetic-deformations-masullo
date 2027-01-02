module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Symmetric

/-!
# Reordering two disjoint unions

The middle exchange groups the two left families and the two right families separately.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

/-- Separate two pairs of families into their first and second summands. -/
@[expose] def swap (A B C D : Label) :
    sum (sum A B) (sum C D) ≅ sum (sum A C) (sum B D) :=
  iso (Equiv.sumSumSumComm A.val B.val C.val D.val)

theorem swap_left (A B C D : Label) :
    (left A B ⊗ₘ left C D) ≫ (swap A B C D).hom = left (A ⊗ C) (B ⊗ D) := by
  apply ext
  rintro (_ | _) <;> rfl

theorem swap_right (A B C D : Label) :
    (right A B ⊗ₘ right C D) ≫ (swap A B C D).hom = right (A ⊗ C) (B ⊗ D) := by
  apply ext
  rintro (_ | _) <;> rfl

/-- The empty indexing set splits uniquely as the sum of two empty sets. -/
@[expose] def emptySplit : 𝟙_ Label ≅ sum (𝟙_ Label) (𝟙_ Label) :=
  (λ_ (𝟙_ Label)).symm

theorem emptySplit_left : (emptySplit.hom) = left (𝟙_ Label) (𝟙_ Label) :=
  ext fun i => Fin.elim0 i

theorem emptySplit_right : (emptySplit.hom) = right (𝟙_ Label) (𝟙_ Label) :=
  ext fun i => Fin.elim0 i

end Label

end Masullo.Complete.EInfinity.OperatorLabels
