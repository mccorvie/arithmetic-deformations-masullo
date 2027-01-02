module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Disjoint

/-!
# Tensor of the two inclusions

The two composites with the regrouping map are the ordinary summand injections.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

variable {I : Type} (A B : I → Label)



theorem splitTensor_left (l : List I) :
    listTensorMap (lside A B) l ≫ (splitTensor A B l).hom =
      left (listTensor A l) (listTensor B l) := by
  induction l with
  | nil =>
    rw [listTensorMap_nil]
    erw [Category.id_comp]
    exact emptySplit_left
  | cons i t ih =>
    rw [listTensorMap_cons, splitTensor_cons]
    erw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ih]
    exact swap_left _ _ _ _

theorem splitTensor_right (l : List I) :
    listTensorMap (rside A B) l ≫ (splitTensor A B l).hom =
      right (listTensor A l) (listTensor B l) := by
  induction l with
  | nil =>
    rw [listTensorMap_nil]
    erw [Category.id_comp]
    exact emptySplit_right
  | cons i t ih =>
    rw [listTensorMap_cons, splitTensor_cons]
    erw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ih]
    exact swap_right _ _ _ _
end Label

end Masullo.Complete.EInfinity.OperatorLabels
