module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Exchange

/-!
# Arbitrary reordering

Ordered multiplication respects every permutation of the input indices.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable [SymmetricCategory C] [SymmetricCategory D] (F : C ⥤ D) [F.LaxBraided]

theorem reorder (X : I → C) {s t : List I} (h : s.Perm t) :
    collect F X s ≫ F.map (listTensorPermIso X h).hom =
      (listTensorPermIso (fun i => F.obj (X i)) h).hom ≫ collect F X t := by
  induction h with
  | nil =>
    rw [listTensorPermIso_self,listTensorPermIso_self,Iso.refl_hom,Iso.refl_hom,
      F.map_id,Category.comp_id,Category.id_comp]
  | cons a h ih =>
    rw [listTensorPermIso_cons _ a h,listTensorPermIso_cons _ a h,collect_cons,collect_cons,
      whiskerLeftIso_hom,whiskerLeftIso_hom,pair_whisker,whisker_pair,ih]
  | swap a b t =>
    by_cases e : b = a
    · subst b
      rw [listTensorPermIso_self,listTensorPermIso_self,Iso.refl_hom,Iso.refl_hom,
        F.map_id,Category.comp_id,Category.id_comp]
    rw [listTensorPermIso_swap _ e,listTensorPermIso_swap _ e]
    exact exchange F X b a t
  | trans h k ih ik =>
    rw [← listTensorPermIso_hom_listTensorPermIso_hom _ h k,
      ← listTensorPermIso_hom_listTensorPermIso_hom (fun i => F.obj (X i)) h k,
      F.map_comp,← Category.assoc,ih,Category.assoc,ik,Category.assoc]

end Masullo.Complete.EInfinity.OperatorLax
