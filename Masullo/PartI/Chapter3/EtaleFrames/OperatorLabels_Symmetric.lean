module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Monoidal

/-!
# Symmetry of the indexing category

Interchange the two summands. The hexagon identities reduce to the inclusions of the three summands.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

instance instSymmetric : SymmetricCategory Label where
  braiding X Y := iso (Equiv.sumComm X.val Y.val)
  braiding_naturality_right X {_ _} f := by
    apply ext
    rintro (_ | _) <;> rfl
  braiding_naturality_left f X := by
    apply ext
    rintro (_ | _) <;> rfl
  hexagon_forward X Y Z := by
    apply ext
    rintro ((_ | _) | _) <;> rfl
  hexagon_reverse X Y Z := by
    apply ext
    rintro (_ | _ | _) <;> rfl
  symmetry X Y := by
    apply ext
    rintro (_ | _) <;> rfl

end Label

end Masullo.Complete.EInfinity.OperatorLabels
