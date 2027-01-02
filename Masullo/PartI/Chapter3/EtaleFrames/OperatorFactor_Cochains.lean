module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Square

/-!
# The source inclusion and augmentation commute with all squares

Check the two summands of the cone separately. The cochain defining the augmentation is zero on the suspended source.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}

theorem cone_square (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ g) :
    mappingCone.inr (relation R f) ≫ square R f g a b h =
      biprod.map a ((resolution R).map b) ≫ mappingCone.inr (relation R g) := by
  rw [square,mappingCone.map,mappingCone.inr_desc]

theorem left_natural (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ g) :
    left R f ≫ square R f g a b h = a ≫ left R g := by
  rw [left,Category.assoc,cone_square,biprod.inl_map_assoc,left]

theorem proj_natural (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ g) :
    square R f g a b h ≫ proj R g = proj R f ≫ b := by
  ext n : 1
  apply mappingCone.ext_from (relation R f) (n+1) n rfl
  · simp [proj,square,mappingCone.map]
  · have hp : mappingCone.inr (relation R f) ≫ square R f g a b h ≫ proj R g =
        mappingCone.inr (relation R f) ≫ proj R f ≫ b := by
      rw [← Category.assoc,cone_square,Category.assoc,cone_proj,
        ← Category.assoc (mappingCone.inr _),cone_proj,cofork_natural R f g a b h]
    exact congrArg (fun u => HomologicalComplex.Hom.f u n) hp

end Masullo.Complete.EInfinity.RelativeFlat
