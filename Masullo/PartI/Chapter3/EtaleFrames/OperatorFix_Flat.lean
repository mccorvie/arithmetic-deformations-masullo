module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Form

/-!
# K-flat tensors on every fibre

An ordered list of K-flat inputs has K-flat tensor, including the empty list.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {m n : FinPointed.{1}}


theorem flat_list (X : Fin m.len → Ch) (h : ∀ i, (X i).KFlat) (l : List (Fin m.len)) :
    (listTensor X l).KFlat := by
  induction l with
  | nil => exact ObjectProperty.prop_unit (flatCochains R)
  | cons i l ih => exact CochainComplex.KFlat.tensor R _ _ (h i) ih

end Masullo.Complete.EInfinity.OperatorTuples
