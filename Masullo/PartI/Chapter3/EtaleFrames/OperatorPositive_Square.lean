module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Arrows

/-!
# Input and output inclusions

Composition with vertical maps on the source or the target acts on each component.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent

variable {m n : FinPointed.{1}}
variable {X X' : Fin m.len → Label} {Y Y' : Fin n.len → Label}

theorem post (u : m ⟶ n) (a : Inputs u X Y) (g : Y ⟶ Y') :
    op u a ≫ (ι Label n).map g =
      op (X := X) (Y := Y') u (fun j => a j ≫ g j) := by
  refine CategoryOfOperators.hom_ext (Category.comp_id u) fun j => ?_
  dsimp only [ι]
  rw [comp_ofFamily_app]
  rfl

theorem pre (u : m ⟶ n) (a : Inputs u X' Y) (f : X ⟶ X') :
    (ι Label m).map f ≫ op u a =
      op (X := X) (Y := Y) u (fun j => listTensorMap f (u.fiber j) ≫ a j) := by
  refine CategoryOfOperators.hom_ext (Category.id_comp u) fun j => ?_
  dsimp only [ι]
  rw [ofFamily_comp_app]
  rfl

end Masullo.Complete.EInfinity.OperatorLabels
