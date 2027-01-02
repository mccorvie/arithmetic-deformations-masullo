module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Equation

/-!
# Factoring the arrow through a cone

The inclusions of the original source and the resolved target have the required composites with the augmentation.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Homotopy pushout of the functorially resolved arrow along the source augmentation. -/
@[expose, implicit_reducible] def object (f : X ⟶ Y) : Ch := mappingCone (relation R f)

/-- Inclusion of the original source. -/
@[expose] def left (f : X ⟶ Y) : X ⟶ object R f :=
  biprod.inl ≫ mappingCone.inr (relation R f)

/-- Inclusion of the resolved target. -/
@[expose] def right (f : X ⟶ Y) : (resolution R).obj Y ⟶ object R f :=
  biprod.inr ≫ mappingCone.inr (relation R f)

/-- Augmentation to the original target. -/
@[expose] def proj (f : X ⟶ Y) : object R f ⟶ Y :=
  mappingCone.desc (relation R f) 0 (cofork R f) (by simp [relation_cofork])

theorem cone_proj (f : X ⟶ Y) : mappingCone.inr (relation R f) ≫ proj R f = cofork R f :=
  mappingCone.inr_desc _ _ _ _

theorem left_proj (f : X ⟶ Y) : left R f ≫ proj R f = f := by
  rw [left,Category.assoc,cone_proj,cofork,biprod.inl_desc]

theorem right_proj (f : X ⟶ Y) : right R f ≫ proj R f = (aug R).app Y := by
  rw [right,Category.assoc,cone_proj,cofork,biprod.inr_desc]

end Masullo.Complete.EInfinity.RelativeFlat
