module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Middle

/-!
# Naturality of the operator inclusion

The square criterion on components reduces the assertion to naturality of the maps into the relative cones.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {X X' X'' Y Y' Y'' : CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}

theorem graph_first {a : X ⟶ Y} {b : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {z : resolved R a ⟶ resolved R b} (h : Graph R a b f g z) :
    first R a ≫ z = f ≫ first R b := by
  cases h with
  | @mk m n X X' Y Y' u a b φ ψ h =>
    apply (square_iff R (X := X) (X' := X')
      (Y := (resolved R (op R u a)).obj) (Y' := (resolved R (op R u b)).obj)
      u (fun j => RelativeFlat.left R (a j)) (fun j => RelativeFlat.left R (b j))
      φ (components R u a b φ ψ h)).mpr
    intro j
    exact RelativeFlat.left_natural R (a j) (b j) (listTensorMap φ (u.fiber j))
      (ψ j) ((square_iff R u a b φ ψ).mp h j)

end Masullo.Complete.EInfinity.OperatorTuples
