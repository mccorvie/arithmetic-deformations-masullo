module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Square

/-!
# Reading a square of operators component by component

The equality of operators over a fixed pointed map is exactly the commuting square on each output.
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

variable {X X' X'' : Fin m.len → CochainComplex (ModuleCat.{0} R) ℤ}
variable {Y Y' Y'' : Fin n.len → CochainComplex (ModuleCat.{0} R) ℤ}

theorem square_iff (u : m ⟶ n) (a : Inputs R u X Y) (b : Inputs R u X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    op R u a ≫ (ι Ch n).map g = (ι Ch m).map f ≫ op R u b ↔
      ∀ j, a j ≫ g j = listTensorMap f (u.fiber j) ≫ b j := by
  rw [post,pre]
  constructor
  · intro h j
    exact congrFun (op_injective R u h) j
  · intro h
    exact congrArg (op R (X := X) (Y := Y') u) (funext h)

end Masullo.Complete.EInfinity.OperatorTuples
