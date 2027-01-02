module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Tensor

/-!
# Coherence of disjoint union

Both composites in the pentagon preserve the position and the value of each summand.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

theorem assoc_natural {X Y Z U V W : Label} (f : X ⟶ U) (g : Y ⟶ V) (h : Z ⟶ W) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ U V W).hom = (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h) := by
  apply ext
  rintro ((_ | _) | _) <;> rfl

theorem pentagon_law (W X Y Z : Label) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  apply ext
  rintro (((_ | _) | _) | _) <;> rfl

theorem triangle_law (X Y : Label) :
    (α_ X (𝟙_ Label) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  apply ext
  rintro ((_ | i) | _)
  · rfl
  · exact Fin.elim0 i
  · rfl

end Label

end Masullo.Complete.EInfinity.OperatorLabels
