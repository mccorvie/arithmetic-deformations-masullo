module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Unit

/-!
# Composition of the component maps

The only change of presentation in the incoming maps is functoriality of the ordered tensor.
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

theorem components_comp
    (u : m ⟶ n) (a : Inputs R u X Y) (b : Inputs R u X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : op R u a ≫ (ι Ch n).map g = (ι Ch m).map f ≫ op R u b)
    (c : Inputs R u X'' Y'') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'')
    (h' : op R u b ≫ (ι Ch n).map g' = (ι Ch m).map f' ≫ op R u c)
    (h'' : op R u a ≫ (ι Ch n).map (g ≫ g') = (ι Ch m).map (f ≫ f') ≫ op R u c) :
    components R u a b f g h ≫ components R u b c f' g' h' =
      components R u a c (f ≫ f') (g ≫ g') h'' := by
  funext j
  have v := (square_iff R u a b f g).mp h j
  have w := (square_iff R u b c f' g').mp h' j
  refine (RelativeFlat.square_comp R (a j) (b j) (c j) _ _ v _ _ w).trans ?_
  change _ = RelativeFlat.square R (a j) (c j)
    (listTensorMap (fun i => f i ≫ f' i) (u.fiber j)) (g j ≫ g' j) _
  simp only [listTensorMap_comp]

end Masullo.Complete.EInfinity.OperatorTuples
