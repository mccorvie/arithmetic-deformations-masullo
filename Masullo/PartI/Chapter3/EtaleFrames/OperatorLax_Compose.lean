module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Permutation
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Group

/-!
# Groups of operations and ordered multiplication

The multiplication over the concatenated list is compatible with applying a single operation to every group.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable (F : C ⥤ D) [F.LaxMonoidal]

open OperatorRestriction

theorem groups (X : I → C) (L : J → List I) (Y : J → C)
    (a : ∀ j, listTensor X (L j) ⟶ Y j) (t : List J) :
    collect F X (t.flatMap L) ≫ F.map ((listTensorFlatMapIso X L t).hom ≫ listTensorMap a t) =
      ((listTensorFlatMapIso (fun i => F.obj (X i)) L t).hom ≫
        listTensorMap (fun j => collect F X (L j) ≫ F.map (a j)) t) ≫ collect F Y t := by
  induction t with
  | nil =>
    rw [listTensorFlatMapIso_nil,listTensorFlatMapIso_nil,listTensorMap_nil,listTensorMap_nil]
    erw [Category.comp_id, Category.comp_id, F.map_id, Category.comp_id, Category.id_comp]
    rfl
  | cons j t ih =>
    erw [act_cons, act_cons, F.map_comp, ← Category.assoc, split, Category.assoc,
      pair_post, ih, Category.assoc (listTensorAppendIso _ _ _).hom, collect_cons,
      pair_pre, Category.comp_id]
    rfl

end Masullo.Complete.EInfinity.OperatorLax
