module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Exchange

/-!
# Reordering tensor factors

The ordered tensor comparison intertwines the chosen permutation isomorphisms.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

variable [SymmetricCategory C]

theorem reorder (X : I → P.FullSubcategory) {s t : List I} (h : s.Perm t) :
    (forgetTensor X s).hom ≫ (listTensorPermIso (fun i => (X i).obj) h).hom =
      (listTensorPermIso X h).hom.hom ≫ (forgetTensor X t).hom := by
  induction h with
  | nil =>
    rw [listTensorPermIso_self,listTensorPermIso_self]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | cons a h ih =>
    rw [listTensorPermIso_cons,listTensorPermIso_cons]
    have e := congrArg ((X a).obj ◁ ·) ih
    rw [MonoidalCategory.whiskerLeft_comp,MonoidalCategory.whiskerLeft_comp] at e
    exact e
  | swap a b t =>
    by_cases e : b = a
    · subst b
      rw [listTensorPermIso_self,listTensorPermIso_self]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    rw [listTensorPermIso_swap _ e,listTensorPermIso_swap _ e]
    exact exchange X b a t
  | trans h k ih ik =>
    rw [← listTensorPermIso_hom_listTensorPermIso_hom _ h k,
      ← listTensorPermIso_hom_listTensorPermIso_hom X h k,
      ← Category.assoc,ih,Category.assoc,ik,← Category.assoc]
    rfl

end Masullo.Complete.EInfinity.OperatorRestriction
