module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Source

/-!
# Naturality of the operator augmentation

The square on resolved targets is a square of families over one arity.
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

theorem graph_last {a : X ⟶ Y} {b : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {z : resolved R a ⟶ resolved R b} (h : Graph R a b f g z) :
    z ≫ last R b = last R a ≫ g := by
  cases h with
  | @mk m n X X' Y Y' u a b φ ψ h =>
    let p : (resolved R (op R u a)).obj ⟶ Y := fun j => RelativeFlat.proj R (a j)
    let q : (resolved R (op R u b)).obj ⟶ Y' := fun j => RelativeFlat.proj R (b j)
    change (ι Ch n).map (components R u a b φ ψ h) ≫ (ι Ch n).map q =
      (ι Ch n).map p ≫ (ι Ch n).map ψ
    refine ((ι Ch n).map_comp (components R u a b φ ψ h) q).symm.trans (Eq.trans ?_
      ((ι Ch n).map_comp p ψ))
    apply congrArg (ι Ch n).map
    funext j
    exact RelativeFlat.proj_natural R (a j) (b j) (listTensorMap φ (u.fiber j))
      (ψ j) ((square_iff R u a b φ ψ).mp h j)

end Masullo.Complete.EInfinity.OperatorTuples
