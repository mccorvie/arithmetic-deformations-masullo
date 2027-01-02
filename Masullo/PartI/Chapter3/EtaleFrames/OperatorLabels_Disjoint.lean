module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Maps

/-!
# Splitting a tensor of pairs

An ordered sum of disjoint unions is identified with the disjoint union of the two ordered sums.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

variable {I : Type} (A B : I → Label)

/-- Sum two labellings at every entry. -/
@[expose] def pairs : I → Label := fun i => sum (A i) (B i)

/-- Include the left indices of a labelling. -/
@[expose] def lside : A ⟶ pairs A B := fun i => left (A i) (B i)

/-- Include the right indices of a labelling. -/
@[expose] def rside : B ⟶ pairs A B := fun i => right (A i) (B i)

/-- Regroup the left and right terms in the ordered disjoint union. -/
@[expose] def splitTensor : (l : List I) →
    listTensor (pairs A B) l ≅ sum (listTensor A l) (listTensor B l)
  | [] => emptySplit
  | i :: t => whiskerLeftIso (sum (A i) (B i)) (splitTensor t) ≪≫
      swap (A i) (B i) (listTensor A t) (listTensor B t)

theorem splitTensor_cons (i : I) (t : List I) :
    (splitTensor A B (i :: t)).hom =
      (𝟙 (sum (A i) (B i)) ⊗ₘ (splitTensor A B t).hom) ≫
        (swap (A i) (B i) (listTensor A t) (listTensor B t)).hom := rfl

end Label

end Masullo.Complete.EInfinity.OperatorLabels
