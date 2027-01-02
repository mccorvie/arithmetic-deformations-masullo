module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Cone

/-!
# Maps of relative resolutions

The mapping cone map is functorial on commuting squares of arrows.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Functorial cone map associated to a commuting square. -/
@[expose] def square (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ g) : object R f ⟶ object R g :=
  mappingCone.map _ _ _ _ (relation_natural R f g a b h)

theorem map_id (X Y : Ch) : biprod.map (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  apply biprod.hom_ext <;> simp

theorem map_comp (a : X ⟶ X') (b : Y ⟶ Y') (c : X' ⟶ X'') (d : Y' ⟶ Y'') :
    biprod.map (a ≫ c) (b ≫ d) = biprod.map a b ≫ biprod.map c d := by
  apply biprod.hom_ext <;> simp

theorem square_id (f : X ⟶ Y) :
    square R f f (𝟙 _) (𝟙 _) (by rw [Category.comp_id,Category.id_comp]) = 𝟙 _ := by
  simp only [square,CategoryTheory.Functor.map_id,map_id,mappingCone.map_id,object]

theorem square_comp (f : X ⟶ Y) (g : X' ⟶ Y') (k : X'' ⟶ Y'')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g)
    (c : X' ⟶ X'') (d : Y' ⟶ Y'') (i : g ≫ d = c ≫ k) :
    square R f g a b h ≫ square R g k c d i =
      square R f k (a ≫ c) (b ≫ d)
        (by rw [← Category.assoc,h,Category.assoc,i,Category.assoc]) := by
  simp only [square,← mappingCone.map_comp,CategoryTheory.Functor.map_comp,map_comp]

end Masullo.Complete.EInfinity.RelativeFlat
