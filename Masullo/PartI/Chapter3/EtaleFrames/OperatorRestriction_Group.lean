module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Append

/-!
# Applying maps to consecutive groups

For a nonempty list of groups, apply the first map tensored with the operator on the remaining groups.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

theorem act_cons (X : I → C) (L : J → List I) (Y : J → C)
    (a : ∀ j, listTensor X (L j) ⟶ Y j) (j : J) (t : List J) :
    (listTensorFlatMapIso X L (j :: t)).hom ≫ listTensorMap a (j :: t) =
      (listTensorAppendIso X (L j) (t.flatMap L)).hom ≫
        (a j ⊗ₘ ((listTensorFlatMapIso X L t).hom ≫ listTensorMap a t)) := by
  rw [listTensorFlatMapIso_cons,Iso.trans_hom,whiskerLeftIso_hom,
    listTensorMap_cons,Category.assoc,← id_tensorHom,tensorHom_comp_tensorHom,
    Category.id_comp]

end Masullo.Complete.EInfinity.OperatorRestriction
