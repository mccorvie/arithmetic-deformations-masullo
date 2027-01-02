module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Composition
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Cylinder
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Lift

/-!
# The vertical arrow of an ordinary natural transformation

This uses the whole nerve homotopy of the given transformation. The
ordinary identity condition on each component holds strictly after
localization and projection to the base.
-/

public section
noncomputable section

universe u
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory SSet HomotopyCategory MonoidalClosed
open scoped Simplicial
open OperatorDescent

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

namespace OverIdentity

open Rigid AlgebraRoof.Family

variable {C D B : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {X : SSet.{1}}

/-- Test verticality on vertices when the base is an ordinary category. -/
theorem test_components {x y : ((ihom (nerve C)).obj X) _⦋0⦌}
    (e : Edge x y) (q : X ⟶ nerve B)
    (h : ∀ c : C, ∃ t : (nerve B) _⦋0⦌,
      q.app _ (e.map (evalAt (nerveEquiv.symm c) X)).edge = (Edge.id t).edge) :
    ((ihom (nerve C)).map q).app _ e.edge =
      (Edge.id (((ihom (nerve C)).map q).app _ x)).edge := by
  change (e.map ((ihom (nerve C)).map q)).edge = _
  symm
  apply eval_ext _ _ (Edge.isEquivalence_id _)
  intro v
  obtain ⟨c,rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨t,ht⟩ := h c
  have ev := Rigid.post_eval (K := nerve C) q (nerveEquiv.symm c)
  erw [Edge.map_id, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply,
    ev, NatTrans.comp_app_apply]
  conv_rhs => rw [← NatTrans.comp_app_apply, ev, NatTrans.comp_app_apply]
  have hs : q.app _ ((evalAt (nerveEquiv.symm c) X).app _ x) = t := by
    rw [← (e.map (evalAt (nerveEquiv.symm c) X)).src_eq, ← (Edge.id t).src_eq,
      ← ht, δ_naturality_apply]
  rw [Edge.map_edge] at ht
  exact (congrArg (fun t => (Edge.id t).edge) hs).trans ht.symm

/-- Apply a simplicial map to the nerve of an ordinary transformation
that lies over identities. The resulting edge remains vertical. -/
@[expose] def ofTransformation (p : nerve D ⟶ X) {q : X ⟶ nerve B} (P : D ⥤ B)
    (hp : p ≫ q = nerveMap P) {F G : C ⥤ D} (a : F ⟶ G)
    (ha : ∀ c, OverId P (a.app c)) :
    OverIdentity q (nerveMap F ≫ p) (nerveMap G ≫ p) := by
  refine ⟨mapTransformation p a, test_components _ q ?_⟩
  intro c
  refine ⟨nerveEquiv.symm (P.obj (F.obj c)), ?_⟩
  rw [mapTransformation_at]
  change q.app (.op ⦋1⦌) (p.app (.op ⦋1⦌) (nerve.edgeMk (a.app c)).edge) = _
  rw [← NatTrans.comp_app_apply, hp]
  exact (nerveMap_app_mk₁ P (a.app c)).trans (nerve_equality (P.map (a.app c)) (ha c))

end OverIdentity

end Masullo.Complete.EInfinity.AlgebraScalar
