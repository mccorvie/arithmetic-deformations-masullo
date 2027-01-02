module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Representative

/-!
# Lifting over a vertex

Lift the projected equivalence at a single representative over each vertex, using the prescribed source.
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

variable (q : X ⟶ nerve B) (G : nerve D ⟶ X) (b : nerve D ⟶ nerve B)

theorem lift_vertex [CategoricalFibration q] (a : Strings.Contraction P 0)
    (e : Edge point(nerveMap P ≫ (G ≫ q)) point(nerveMap P ≫ b))
    (he : e.IsEquivalence) (y : (nerve D) _⦋0⦌) :
    ∃ z, ∃ d : Edge (G.app _ y) z, d.IsEquivalence ∧ q.app _ d.edge =
      (e.map (evalAt (sectionVertex P a y) (nerve B))).edge := by
  let v := sectionVertex P a y
  have hs : (evalAt v (nerve B)).app _ point(nerveMap P ≫ (G ≫ q)) =
      q.app _ (G.app _ y) := by
    rw [evalAt_app_ihomObj₀Equiv_symm,NatTrans.comp_app_apply]
    exact congrArg (fun z => q.app _ (G.app _ z)) (project_sectionVertex P a y)
  obtain ⟨z,d,hd,hdq⟩ := CategoricalFibration.exists_isEquivalence_lift
    (p := q) (G.app _ y) ((e.map (evalAt v (nerve B))).ofEq hs rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _))
  exact ⟨z,d,hd,hdq.trans (Edge.ofEq_edge _ _ _)⟩

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
