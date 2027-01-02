module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Pre

/-!
# Evaluating at any lift of a vertex

The two endpoints are pulled back from the base. The projected transformation is constant on the component over each base vertex.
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

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

theorem at_rep (a : Strings.Contraction P 0) {F G : nerve D ⟶ nerve B}
    (e : Edge point(nerveMap P ≫ F) point(nerveMap P ≫ G)) (x : (nerve C) _⦋0⦌) :
    (e.map (evalAt x (nerve B))).edge =
      (e.map (evalAt (sectionVertex P a ((nerveMap P).app _ x)) (nerve B))).edge := by
  obtain ⟨x,rfl⟩ := nerveEquiv.symm.surjective x
  rw [sectionVertex,nerveMap_app_nerveEquiv_symm]
  erw [nerveEquiv.apply_symm_apply (P.obj x)]
  exact constant_rep P (fun y => (e.map (evalAt (nerveEquiv.symm y) (nerve B))).edge)
    (fun _ _ f hf => constant_component P e f hf) a x

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
