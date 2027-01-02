module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Extend

/-!
# Cancelling equal base edges

Apply cancellation in the homotopy category of a strict Segal simplicial set, as in DerivedCAlgCategoricalFibration.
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

variable {K X : SSet.{u}}

theorem edge_tgt {A B : SSet.{u}} {x y : A _⦋0⦌} {z w : B _⦋0⦌}
    (p : A ⟶ B) (e : Edge x y) (d : Edge z w) (h : p.app _ e.edge = d.edge) :
    p.app _ y = w := by
  rw [← e.tgt_eq, ← d.tgt_eq, ← h, δ_naturality_apply]

theorem post_vertex {Y : SSet.{u}} (q : X ⟶ Y) (F : K ⟶ X) :
    ((ihom K).map q).app _ ((ihomObj₀Equiv _ _).symm F) =
      (ihomObj₀Equiv _ _).symm (F ≫ q) :=
  (Equiv.eq_symm_apply _).2 (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply])

theorem inv_cancel {B : SSet.{u}} {x y z : B _⦋0⦌} (e : Edge x y) (d : Edge x z)
    [IsIso (homMk e)] (h : e.edge = d.edge) :
    Arrow.mk (inv (homMk e) ≫ homMk d) = Arrow.mk (homMk (Edge.id z)) := by
  obtain rfl : y = z := by rw [← e.tgt_eq, ← d.tgt_eq, h]
  obtain rfl : e = d := Edge.ext h
  rw [IsIso.inv_hom_id, homMk_id]

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
