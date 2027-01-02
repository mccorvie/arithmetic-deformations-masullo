module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Group

/-!
# Applying operators after regrouping

The comparison on the ordered tensor intertwines simultaneous application of the component maps over consecutive disjoint groups.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

theorem act (X : I → P.FullSubcategory) (L : J → List I) (Y : J → P.FullSubcategory)
    (a : ∀ j, listTensor X (L j) ⟶ Y j)
    (b : ∀ j, listTensor (fun i => (X i).obj) (L j) ⟶ (Y j).obj)
    (e : ∀ j, (a j).hom = (forgetTensor X (L j)).hom ≫ b j) (t : List J) :
    (forgetTensor X (t.flatMap L)).hom ≫
        (listTensorFlatMapIso (fun i => (X i).obj) L t).hom ≫ listTensorMap b t =
      ((listTensorFlatMapIso X L t).hom ≫ listTensorMap a t).hom ≫
        (forgetTensor Y t).hom := by
  induction t with
  | nil =>
    rw [listTensorFlatMapIso_nil,listTensorFlatMapIso_nil,
      listTensorMap_nil,listTensorMap_nil]
    erw [Category.comp_id,Category.comp_id,Category.comp_id,Category.id_comp]
    rfl
  | cons j t ih =>
    erw [act_cons _ L _ b,act_cons X L Y a,← Category.assoc,
      split X (L j) (t.flatMap L),Category.assoc,tensorHom_comp_tensorHom,ih,← e,
      ObjectProperty.FullSubcategory.comp_hom P (listTensorAppendIso X (L j) (t.flatMap L)).hom,
      Category.assoc (listTensorAppendIso X (L j) (t.flatMap L)).hom.hom,forgetTensor_cons]
    rw [← id_tensorHom]
    have hh := tensorHom_comp_tensorHom (a j).hom
      ((listTensorFlatMapIso X L t).hom ≫ listTensorMap a t).hom (𝟙 (Y j).obj)
      (forgetTensor Y t).hom
    rw [Category.comp_id] at hh
    exact congrArg ((listTensorAppendIso X (L j) (t.flatMap L)).hom.hom ≫ ·) hh.symm

end Masullo.Complete.EInfinity.OperatorRestriction
