module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Fibre

/-!
# Graph of the resolved square with varying arities

The graph records the specified operator in family coordinates and permits transport to arbitrary input tuples.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory


/-- The canonical choice of a resolved arrow for a vertical square. -/
inductive Graph :
    {X X' Y Y' : CategoryOfOperators.{1} Ch} →
    (a : X ⟶ Y) → (b : X' ⟶ Y') → (X ⟶ X') → (Y ⟶ Y') →
      (resolved R a ⟶ resolved R b) → Prop
  | mk {m n : FinPointed.{1}} {X X' : Fin m.len → Ch} {Y Y' : Fin n.len → Ch}
    (u : m ⟶ n) (a : Inputs R u X Y) (b : Inputs R u X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : op R u a ≫ (ι Ch n).map g = (ι Ch m).map f ≫ op R u b) :
    @Graph ⟨m,X⟩ ⟨m,X'⟩ ⟨n,Y⟩ ⟨n,Y'⟩ (op R u a) (op R u b)
      ((ι Ch m).map f) ((ι Ch n).map g) (onSquare R u a b f g h)

end Masullo.Complete.EInfinity.OperatorTuples
