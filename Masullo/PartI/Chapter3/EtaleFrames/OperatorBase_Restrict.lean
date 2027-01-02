module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Family

/-!
# Pulling back an edge and projecting it

Whiskering the lifted equivalence on either side commutes with evaluation on vertices.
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


/-- The restricted edge with endpoints identified by precomposition. -/
@[expose] def restrictEdge {H : nerve D ⟶ X} (d : Edge point(G) point(H)) :
    Edge point(nerveMap P ≫ G) point(nerveMap P ≫ H) :=
  (d.map ((pre (nerveMap P)).app X)).ofEq (pre_app_app_ihomObj₀Equiv_symm _ _)
    (pre_app_app_ihomObj₀Equiv_symm _ _)

theorem restrict_equiv {H : nerve D ⟶ X} (d : Edge point(G) point(H)) (hd : d.IsEquivalence) :
    (restrictEdge P G d).IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).mpr (hd.map _)

theorem restrict_project {H : nerve D ⟶ X} (d : Edge point(G) point(H)) (x : (nerve C) _⦋0⦌) :
    (((restrictEdge P G d).map ((ihom (nerve C)).map q)).map
      (evalAt x (nerve B))).edge =
      q.app _ (d.map (evalAt ((nerveMap P).app _ x) X)).edge := by
  change (evalAt x (nerve B)).app _ (((ihom (nerve C)).map q).app _
    (restrictEdge P G d).edge) = _
  rw [← NatTrans.comp_app_apply,post_eval,NatTrans.comp_app_apply]
  have hd : (restrictEdge P G d).edge =
      ((pre (nerveMap P)).app X).app _ d.edge := by
    exact Edge.ofEq_edge (d.map ((pre (nerveMap P)).app X))
      (pre_app_app_ihomObj₀Equiv_symm (nerveMap P) G)
      (pre_app_app_ihomObj₀Equiv_symm (nerveMap P) H)
  rw [hd]
  apply congrArg (fun y => q.app (op ⦋1⦌) y)
  change (evalAt x X).app (op ⦋1⦌) (((pre (nerveMap P)).app X).app (op ⦋1⦌) d.edge) =
    (evalAt ((nerveMap P).app (op ⦋0⦌) x) X).app (op ⦋1⦌) d.edge
  rw [← NatTrans.comp_app_apply,pre_eval]

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
