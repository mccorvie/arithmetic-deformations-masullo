module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Union

/-!
# Tensor structure on finite injections

Use the elementary rebracketing and unit bijections for sums.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

instance instTensor : MonoidalCategoryStruct Label where
  tensorObj := sum
  whiskerLeft X {_ _} f := add (𝟙 X) f
  whiskerRight f X := add f (𝟙 X)
  tensorHom f g := add f g
  tensorUnit := zero
  associator X Y Z := iso (Equiv.sumAssoc X.val Y.val Z.val)
  leftUnitor X := iso (Equiv.emptySum (Fin 0) X.val)
  rightUnitor X := iso (Equiv.sumEmpty X.val (Fin 0))

theorem tensor_id (X Y : Label) : 𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  apply ext
  rintro (x | y) <;> rfl

theorem tensor_comp {X Y Z X' Y' Z' : Label} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    (f ⊗ₘ f') ≫ (g ⊗ₘ g') = (f ≫ g) ⊗ₘ (f' ≫ g') := by
  apply ext
  rintro (x | y) <;> rfl

end Label

end Masullo.Complete.EInfinity.OperatorLabels
