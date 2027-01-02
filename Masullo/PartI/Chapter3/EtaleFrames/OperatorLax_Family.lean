module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Operators

/-!
# Changing a lax symmetric monoidal functor

A monoidal natural transformation commutes with multiplication on an arbitrary ordered list.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable [SymmetricCategory C] [SymmetricCategory D]
  {F G : C ⥤ D} [F.LaxBraided] [G.LaxBraided] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

theorem collect_natural (X : I → C) (t : List I) :
    collect F X t ≫ τ.app (listTensor X t) =
      listTensorMap (fun i => τ.app (X i)) t ≫ collect G X t := by
  induction t with
  | nil =>
    erw [collect_nil, collect_nil, listTensorMap_nil, Category.id_comp]
    exact NatTrans.IsMonoidal.unit (τ := τ)
  | cons i t ih =>
    erw [collect_cons, collect_cons, listTensorMap_cons, pair_pre, pair,
      Category.assoc, NatTrans.IsMonoidal.tensor, ← Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, ih]
    rfl

theorem operation_natural (X : I → C) (t : List I) {Y : C} (a : listTensor X t ⟶ Y) :
    (collect F X t ≫ F.map a) ≫ τ.app Y =
      listTensorMap (fun i => τ.app (X i)) t ≫ collect G X t ≫ G.map a := by
  rw [Category.assoc,τ.naturality,← Category.assoc,collect_natural,Category.assoc]

end Masullo.Complete.EInfinity.OperatorLax
