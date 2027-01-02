module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Factor

/-!
# Resolution of a commuting square at fixed arities

Resolve the square at each output, using the induced tensor map on the incoming fibre.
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

/-- The family of resolved vertical component maps. -/
@[expose] def components
    (u : m ⟶ n) (a : Inputs R u X Y) (b : Inputs R u X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : op R u a ≫ (ι Ch n).map g = (ι Ch m).map f ≫ op R u b) :
    (resolved R (op R u a)).obj ⟶ (resolved R (op R u b)).obj :=
  fun j => RelativeFlat.square R (a j) (b j) (listTensorMap f (u.fiber j)) (g j)
    ((square_iff R u a b f g).mp h j)

/-- The vertical operator assembled from the resolved component maps. -/
@[expose] def onSquare
    (u : m ⟶ n) (a : Inputs R u X Y) (b : Inputs R u X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : op R u a ≫ (ι Ch n).map g = (ι Ch m).map f ≫ op R u b) :
    resolved R (op R u a) ⟶ resolved R (op R u b) :=
  (ι Ch n).map (components R u a b f g h)

end Masullo.Complete.EInfinity.OperatorTuples
