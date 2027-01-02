module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Lift
import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Cancellation

/-!
# Vertical natural transformations over an ordinary base

Keep the chosen transformation, including its class in the homotopy
category. This allows comparisons with noninvertible augmentations.
-/

public section
noncomputable section

universe u
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory SSet HomotopyCategory MonoidalClosed
open scoped Simplicial
open OperatorDescent

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {U V K X Y B : SSet.{u}}

/-- A specified edge between diagrams over a fixed base diagram. -/
structure OverIdentity (q : X ⟶ B) (f g : K ⟶ X) where
  val : Edge pt(f) pt(g)
  over : ((ihom K).map q).app _ val.edge =
    (Edge.id (((ihom K).map q).app _ pt(f))).edge

namespace OverIdentity

variable {q : X ⟶ B} {f g h : K ⟶ X}

/-- Transport without changing the underlying edge. -/
@[expose] def cast {f' g' : K ⟶ X} (e : OverIdentity q f g) (a : f = f') (b : g = g') :
    OverIdentity q f' g' := by
  subst f' g'
  exact e

theorem cast_val {f' g' : K ⟶ X} (e : OverIdentity q f g) (a : f = f') (b : g = g') :
    (e.cast a b).val.edge = e.val.edge := by subst f' g'; rfl

/-- Pull back a transformation along a map of diagrams. -/
@[expose] def pull (e : OverIdentity q f g) (a : U ⟶ K) :
    OverIdentity q (a ≫ f) (a ≫ g) := by
  refine ⟨(e.val.map ((pre a).app X)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm a f) (pre_app_app_ihomObj₀Equiv_symm a g), ?_⟩
  · have hv := Edge.ofEq_edge (e.val.map ((pre a).app X))
      (pre_app_app_ihomObj₀Equiv_symm a f) (pre_app_app_ihomObj₀Equiv_symm a g)
    refine (congrArg (fun v => ((ihom U).map q).app (.op ⦋1⦌) v) hv).trans ?_
    erw [Edge.map_edge, ← NatTrans.comp_app_apply,
      pre_comm_ihom_map, NatTrans.comp_app_apply, e.over]
    erw [← Edge.map_edge, Edge.map_id, ← NatTrans.comp_app_apply,
      ← pre_comm_ihom_map, NatTrans.comp_app_apply, pre_app_app_ihomObj₀Equiv_symm]

/-- Compose a transformation with a map that respects the projections. -/
@[expose] def push (e : OverIdentity q f g) (a : X ⟶ Y) {p : Y ⟶ B} (ha : a ≫ p = q) :
    OverIdentity p (f ≫ a) (g ≫ a) := by
  refine ⟨(e.val.map ((ihom K).map a)).ofEq (Rigid.post_vertex a f) (Rigid.post_vertex a g), ?_⟩
  · have hv := Edge.ofEq_edge (e.val.map ((ihom K).map a))
      (Rigid.post_vertex a f) (Rigid.post_vertex a g)
    refine (congrArg (fun v => ((ihom K).map p).app (.op ⦋1⦌) v) hv).trans ?_
    erw [Edge.map_edge, ← NatTrans.comp_app_apply,
      ← CategoryTheory.Functor.map_comp, ha, e.over, Rigid.post_vertex, Rigid.post_vertex,
      Category.assoc, ha]

end OverIdentity

end Masullo.Complete.EInfinity.AlgebraScalar
