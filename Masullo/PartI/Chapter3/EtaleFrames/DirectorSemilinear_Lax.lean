module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Operators
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax

/-!
# Extending lax monoidal diagrams on ordinary operators

Postcomposing with a strong symmetric monoidal functor commutes with
the operator construction, including operations with empty fibres.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Functor.LaxMonoidal OperatorLax
open scoped CategoryTheory.Prod

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [SymmetricCategory C] [SymmetricCategory D] [SymmetricCategory E]

variable (F : C ⥤ D) [F.LaxBraided] (G : D ⥤ E) [G.Braided]

theorem tensor_collect {I : Type} (X : I → C) (l : List I) :
    (tensor G (fun i => F.obj (X i)) l).hom ≫ G.map (collect F X l) =
      collect (F ⋙ G) X l := by
  induction l with
  | nil =>
    rw [tensor_nil, collect_nil, collect_nil]
    rfl
  | cons i l ih =>
    rw [tensor_cons, collect_cons, collect_cons, OperatorLax.pair, OperatorLax.pair,
      id_tensorHom, id_tensorHom, G.map_comp, Category.assoc,
      ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    rfl

theorem applyOp_send {X Y : CategoryOfOperators.{1} C} (f : X ⟶ Y) :
    applyOp G (send F f) = send (F ⋙ G) f := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  change (tensor G (fun i => F.obj (X.obj i)) (f.base.fiber j)).hom ≫
    G.map (collect F X.obj (f.base.fiber j) ≫ F.map (f.app j)) = _
  erw [G.map_comp, ← Category.assoc, tensor_collect F G X.obj (f.base.fiber j)]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
