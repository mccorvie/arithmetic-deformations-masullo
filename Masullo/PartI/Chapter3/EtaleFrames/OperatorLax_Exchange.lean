module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Append

/-!
# Transposing neighbouring inputs

The lax braiding axiom gives the transposition of the two leading arguments.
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

theorem pair_braid (X Y : C) :
    pair F (𝟙 (F.obj X)) (𝟙 (F.obj Y)) ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ pair F (𝟙 (F.obj Y)) (𝟙 (F.obj X)) := by
  simp only [pair,tensorHom_id,MonoidalCategory.id_whiskerRight,Category.id_comp]
  rw [Functor.LaxBraided.braided]

theorem exchange (X : I → C) (a b : I) (t : List I) :
    collect F X (a :: b :: t) ≫ F.map (listTensorSwapIso X a b t).hom =
      (listTensorSwapIso (fun i => F.obj (X i)) a b t).hom ≫ collect F X (b :: a :: t) := by
  simp only [listTensorSwapIso_hom,F.map_comp,collect_cons,Category.assoc]
  rw [← Category.assoc, associate, Category.assoc,
    ← tensorHom_id, ← tensorHom_id, ← Category.assoc (pair F _ _),
    pair_post, F.map_id, Category.comp_id, pair_braid,
    ← Category.id_comp (collect F X t), ← pair_pre, Category.assoc, associate_hom, Category.id_comp]

end Masullo.Complete.EInfinity.OperatorLax
