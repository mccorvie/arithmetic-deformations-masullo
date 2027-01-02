module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Tensor

/-!
# Swapping neighbouring terms

The braiding on the full subcategory is the restriction of the given braiding.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

variable [SymmetricCategory C]

theorem exchange (X : I → P.FullSubcategory) (a b : I) (t : List I) :
    (forgetTensor X (a :: b :: t)).hom ≫
        (listTensorSwapIso (fun i => (X i).obj) a b t).hom =
      (listTensorSwapIso X a b t).hom.hom ≫ (forgetTensor X (b :: a :: t)).hom := by
  rw [listTensorSwapIso_hom,listTensorSwapIso_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom,Category.assoc]
  exact whiskerLeft_whiskerLeft_comp_associator_inv_braiding_associator_hom
    (X a).obj (X b).obj (forgetTensor X t).hom

end Masullo.Complete.EInfinity.OperatorRestriction
