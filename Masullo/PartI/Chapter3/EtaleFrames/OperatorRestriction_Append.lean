module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Tensor

/-!
# Splitting a concatenation of two lists

Forgetting the subcategory commutes with cutting a list into two consecutive pieces.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

theorem split (X : I → P.FullSubcategory) (s t : List I) :
    (forgetTensor X (s ++ t)).hom ≫ (listTensorAppendIso (fun i => (X i).obj) s t).hom =
      (listTensorAppendIso X s t).hom.hom ≫
        ((forgetTensor X s).hom ⊗ₘ (forgetTensor X t).hom) := by
  induction s with
  | nil =>
    rw [listTensorAppendIso_nil,listTensorAppendIso_nil]
    erw [forgetTensor_nil,id_tensorHom]
    exact leftUnitor_inv_naturality (forgetTensor X t).hom
  | cons a s ih =>
    simp only [List.cons_append,forgetTensor_cons,listTensorAppendIso_cons,Iso.trans_hom,
      Iso.symm_hom,whiskerLeftIso_hom,ObjectProperty.FullSubcategory.comp_hom,Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,ih,
      MonoidalCategory.whiskerLeft_comp,Category.assoc]
    have e := associator_inv_naturality (𝟙 (X a).obj) (forgetTensor X s).hom
      (forgetTensor X t).hom
    rw [id_tensorHom,id_tensorHom] at e
    rw [e]
    rfl

end Masullo.Complete.EInfinity.OperatorRestriction
