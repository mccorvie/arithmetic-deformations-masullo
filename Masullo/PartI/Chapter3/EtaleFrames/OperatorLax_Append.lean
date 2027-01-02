module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_List

/-!
# Concatenating input fibres

Multiplying a list partitioned into two blocks may be computed one block at a time.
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

theorem split (X : I → C) (s t : List I) :
    collect F X (s ++ t) ≫ F.map (listTensorAppendIso X s t).hom =
      (listTensorAppendIso (fun i => F.obj (X i)) s t).hom ≫
        pair F (collect F X s) (collect F X t) := by
  induction s with
  | nil =>
    simp only [List.nil_append,listTensorAppendIso_nil,Iso.symm_hom,collect_nil]
    exact left_empty F (collect F X t)
  | cons i s ih =>
    simp only [List.cons_append,listTensorAppendIso_cons,Iso.trans_hom,whiskerLeftIso_hom,
      Iso.symm_hom,F.map_comp,Category.assoc,collect_cons]
    rw [← Category.assoc, pair_whisker, ih, ← whisker_pair, Category.assoc, associate]

end Masullo.Complete.EInfinity.OperatorLax
