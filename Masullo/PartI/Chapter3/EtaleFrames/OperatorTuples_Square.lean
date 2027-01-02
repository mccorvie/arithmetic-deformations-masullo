module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Maps

/-!
# Composition on either side with a map in a fibre

Postcomposition acts componentwise. Precomposition applies the tensor of the component maps.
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

theorem post (u : m ⟶ n) (a : Inputs R u X Y) (g : Y ⟶ Y') :
    op R u a ≫ (ι Ch n).map g =
      op R (X := X) (Y := Y') u (fun j => a j ≫ g j) := by
  refine CategoryOfOperators.hom_ext (Category.comp_id u) fun j => ?_
  dsimp only [ι]
  rw [comp_ofFamily_app]
  rfl

theorem pre (u : m ⟶ n) (a : Inputs R u X' Y) (f : X ⟶ X') :
    (ι Ch m).map f ≫ op R u a =
      op R (X := X) (Y := Y) u (fun j => listTensorMap f (u.fiber j) ≫ a j) := by
  refine CategoryOfOperators.hom_ext (Category.id_comp u) fun j => ?_
  dsimp only [ι]
  rw [ofFamily_comp_app]
  rfl

end Masullo.Complete.EInfinity.OperatorTuples
