module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_TensorPair

/-!
# Disjoint inputs to an operation

Two operations on a paired family agree if they agree on both summands of the ordered tensor.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

variable {I : Type} (A B : I → Label)


theorem split_joint (l : List I) {Z : Label} (f g : listTensor (pairs A B) l ⟶ Z)
    (hl : listTensorMap (lside A B) l ≫ f = listTensorMap (lside A B) l ≫ g)
    (hr : listTensorMap (rside A B) l ≫ f = listTensorMap (rside A B) l ≫ g) : f = g := by
  rw [← cancel_epi (splitTensor A B l).inv]
  apply joint
  · rw [← splitTensor_left, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc]
    exact hl
  · rw [← splitTensor_right, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc]
    exact hr

/-- Apply the two operations in their respective summands. -/
@[expose] def combine (l : List I) {U V : Label} (f : listTensor A l ⟶ U)
    (g : listTensor B l ⟶ V) : listTensor (pairs A B) l ⟶ sum U V :=
  (splitTensor A B l).hom ≫ add f g

theorem combine_left (l : List I) {U V : Label} (f : listTensor A l ⟶ U)
    (g : listTensor B l ⟶ V) :
    listTensorMap (lside A B) l ≫ combine A B l f g = f ≫ left U V := by
  rw [combine, ← Category.assoc, splitTensor_left, add_left]

theorem combine_right (l : List I) {U V : Label} (f : listTensor A l ⟶ U)
    (g : listTensor B l ⟶ V) :
    listTensorMap (rside A B) l ≫ combine A B l f g = g ≫ right U V := by
  rw [combine, ← Category.assoc, splitTensor_right, add_right]
end Label

end Masullo.Complete.EInfinity.OperatorLabels
