module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Identity

/-!
# Composition of restricted operations

Restriction respects the permutation into the composite fibre, its grouping and each subsequent operation.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

open CategoryOfOperators

variable [SymmetricCategory C]

variable {X Y Z : CategoryOfOperators.{w} P.FullSubcategory}

theorem restrict_comp (f : underlying X ⟶ underlying Y) (g : underlying Y ⟶ underlying Z) :
    restrict X Z (f ≫ g) = restrict X Y f ≫ restrict Y Z g := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self,Iso.refl_hom,Category.id_comp]
  apply ObjectProperty.hom_ext P
  erw [restrict_app,comp_app f g j,comp_app (restrict X Y f) (restrict Y Z g) j]
  have h := act X.obj f.base.fiber Y.obj (restrict X Y f).app f.app
    (restrict_app f) (g.base.fiber j)
  erw [← Category.assoc,reorder X.obj (FinPointed.perm_fiber_comp f.base g.base j),
    Category.assoc,reassoc_of% h]
  simp only [ObjectProperty.FullSubcategory.comp_hom,Category.assoc]
  erw [restrict_app g j]
  rfl

end Masullo.Complete.EInfinity.OperatorRestriction
