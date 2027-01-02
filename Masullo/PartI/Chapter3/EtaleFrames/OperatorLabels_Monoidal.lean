module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Associative

/-!
# Monoidal category of labels

Disjoint union is associative up to its usual bijection and the empty set is its unit.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

theorem natural_left {X Y : Label} (f : X ⟶ Y) :
    (𝟙 (𝟙_ Label) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  apply ext
  rintro (i | _)
  · exact Fin.elim0 i
  · rfl

theorem natural_right {X Y : Label} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ Label)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  apply ext
  rintro (_ | i)
  · rfl
  · exact Fin.elim0 i

instance instMonoidal : MonoidalCategory Label :=
  MonoidalCategory.ofTensorHom tensor_id (fun _ {_ _} _ => rfl) (fun _ _ => rfl)
    tensor_comp assoc_natural natural_left natural_right pentagon_law triangle_law

end Label

end Masullo.Complete.EInfinity.OperatorLabels
