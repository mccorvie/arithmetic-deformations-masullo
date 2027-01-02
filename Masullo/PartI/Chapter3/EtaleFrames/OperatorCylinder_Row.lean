module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCylinder_Base

/-!
# The mapping cylinder in simplicial spaces

Construct the cylinder in each vertical row and its horizontal structure maps by the pushout property.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory Opposite

variable {X Y : SimplicialObject SSet.{u}} (p : X ⟶ Y)

local notation "Cyl(" p ")" => pushout ι₁ p

/-- Functoriality of the vertical cylinders. -/
@[expose] def cylinderMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    Cyl(p.app m) ⟶ Cyl(p.app n) :=
  pushout.desc (X.map f ▷ Δ[1] ≫ pushout.inl ι₁ (p.app n))
    (Y.map f ≫ pushout.inr ι₁ (p.app n)) (by
      rw [ι₁_comp_assoc, pushout.condition, ← Category.assoc, p.naturality, Category.assoc])

theorem cylinderMap_inl {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    pushout.inl ι₁ (p.app m) ≫ cylinderMap p f =
      X.map f ▷ Δ[1] ≫ pushout.inl ι₁ (p.app n) := by
  rw [cylinderMap,pushout.inl_desc]

theorem cylinderMap_inr {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    pushout.inr ι₁ (p.app m) ≫ cylinderMap p f =
      Y.map f ≫ pushout.inr ι₁ (p.app n) := by
  rw [cylinderMap,pushout.inr_desc]

/-- The vertical mapping cylinder of a map of simplicial spaces. -/
@[expose] def cylinder : SimplicialObject SSet.{u} where
  obj m := Cyl(p.app m)
  map f := cylinderMap p f
  map_id m := by
    apply pushout.hom_ext
    · rw [cylinderMap_inl,X.map_id,id_whiskerRight,Category.id_comp,Category.comp_id]
    · rw [cylinderMap_inr,Y.map_id,Category.id_comp,Category.comp_id]
  map_comp f g := by
    apply pushout.hom_ext
    · rw [cylinderMap_inl,← Category.assoc,cylinderMap_inl,Category.assoc,
        cylinderMap_inl,X.map_comp,comp_whiskerRight,Category.assoc]
    · rw [cylinderMap_inr,← Category.assoc,cylinderMap_inr,Category.assoc,
        cylinderMap_inr,Y.map_comp,Category.assoc]

end Masullo.Complete.EInfinity.OperatorDescent
