module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Shape

/-!
# The singleton operation

Restriction preserves the identity maps over each arity.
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

theorem singleton (X : I → P.FullSubcategory) (i : I) :
    (forgetTensor X [i]).hom = 𝟙 ((X i).obj ⊗ 𝟙_ C) := by
  rw [forgetTensor_cons,forgetTensor_nil]
  exact MonoidalCategory.whiskerLeft_id _ _

theorem restrict_id (X : CategoryOfOperators.{w} P.FullSubcategory) :
    restrict X X (𝟙 (underlying X)) = 𝟙 X := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self,Iso.refl_hom,Category.id_comp]
  apply ObjectProperty.hom_ext P
  erw [restrict_app,id_app (underlying X) j,id_app X j,ObjectProperty.FullSubcategory.comp_hom]
  erw [← Category.assoc,reorder X.obj (.of_eq (FinPointed.fiber_id j)),
    singleton,Category.comp_id]
  rfl

end Masullo.Complete.EInfinity.OperatorRestriction
