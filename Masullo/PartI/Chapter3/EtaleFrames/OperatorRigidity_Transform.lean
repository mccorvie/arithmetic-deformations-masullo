module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Lift

/-!
# Constancy on vertical transformations

Components of an edge over projected diagrams are constant on each vertical arrow, even when the projections agree only propositionally.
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


theorem constant_component {F G : nerve D ⟶ nerve B}
    (a : Edge ((ihomObj₀Equiv _ _).symm (nerveMap P ≫ F))
      ((ihomObj₀Equiv _ _).symm (nerveMap P ≫ G)))
    {x y : C} (f : x ⟶ y) (h : OverId P f) :
    (a.map (evalAt (nerveEquiv.symm x) (nerve B))).edge =
      (a.map (evalAt (nerveEquiv.symm y) (nerve B))).edge := by
  apply arrowMk_homMk_eq_arrowMk_homMk_iff.mp
  refine (components a (nerveEquiv.symm x)).symm.trans (Eq.trans ?_
    (components a (nerveEquiv.symm y)))
  exact same_arrow ((ihomHoFunctor (nerve C) (nerve B)).map (homMk a))
    (homMk (nerve.edgeMk f)) (projected_functor P f h F) (projected_functor P f h G)

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
