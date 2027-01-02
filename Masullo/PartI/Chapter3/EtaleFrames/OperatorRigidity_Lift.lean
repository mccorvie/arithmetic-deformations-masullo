module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Equality

/-!
# Images of vertical arrows

A functor factoring through the projection takes vertical arrows to equality morphisms in the homotopy category.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)


theorem projected_id {x y : C} (f : x ⟶ y) (h : OverId P f)
    (F : nerve D ⟶ X) :
    Equality ((mapHomotopyCategory (nerveMap P ≫ F)).map (homMk (nerve.edgeMk f))) := by
  erw [mapHomotopyCategory_map_homMk (nerveMap P ≫ F) (nerve.edgeMk f)]
  apply equality_hom _ (t := F.app (op ⦋0⦌) (nerveEquiv.symm (P.obj x)))
  change F.app (op ⦋1⦌) (((nerve.edgeMk f).map (nerveMap P)).edge) = _
  exact (congrArg (fun e => F.app (op ⦋1⦌) e)
    ((nerveMap_app_mk₁ P f).trans (nerve_equality (P.map f) h))).trans
      (congrArg Edge.edge (Edge.map_id _ F))

theorem projected_functor {x y : C} (f : x ⟶ y) (h : OverId P f)
    (F : nerve D ⟶ X) :
    Equality (((ihomHoFunctor (nerve C) X).obj
      (.mk ((ihomObj₀Equiv _ _).symm (nerveMap P ≫ F)))).map (homMk (nerve.edgeMk f))) := by
  rw [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm]
  exact projected_id P f h F

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
