module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity_Nerve
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Base

/-!
# Verticality of an equivalence over the arity projection

Paper: Complete I.3.5.3.1, pp. 102–103. The induced automorphism of the arity functor of a family is necessarily the identity. This holds uniformly in every parameter.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Arity

open CategoryTheory SSet TauCeti
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet.HomotopyCategory

variable {K X : SSet.{1}}
local notation "B" => nerve (FinPointed : Type 1)
local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

theorem over_base {C : Type 1} [SmallCategory C] (q : X ⟶ B)
    (f g : nerve (C × FinPointed.{1}) ⟶ X)
    (hf : f ≫ q = nerveMap (CategoryTheory.Prod.snd C FinPointed.{1}))
    (hg : g ≫ q = nerveMap (CategoryTheory.Prod.snd C FinPointed.{1}))
    (h : Equivalent X f g) : OperatorSingleton.Vertical q f g := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,he,?_⟩
  let k := (ihom (nerve (C × FinPointed.{1}))).map q
  have h₀ := (Rigid.post_vertex q f).trans
    (congrArg (ihomObj₀Equiv _ _).symm hf)
  have h₁ := (Rigid.post_vertex q g).trans
    (congrArg (ihomObj₀Equiv _ _).symm hg)
  let d := (e.map k).ofEq h₀ h₁
  have hd := fixed_edge _ (fixed_projection C) d
    ((Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _))
  rw [hg]
  exact (Edge.ofEq_edge (e.map k) h₀ h₁).symm.trans (congrArg Edge.edge hd)

theorem path_over {q : X ⟶ B} {f g : K ⟶ X}
    (e : Edge point(f) point(g))
    (h : ((ihom K).map q).app _ e.edge = (Edge.id point(g ≫ q)).edge) :
    (ihomEdgeEquiv f g e).h ≫ q = fst K Δ[1] ≫ g ≫ q := by
  rw [ihomEdgeEquiv_apply_h]
  rw [← ihomObjEquiv_apply, ← ihomObjEquiv_ihom_map_app, h, ihomObjEquiv_apply,
    ← yonedaEquiv_const_one, Equiv.symm_apply_apply, const_ihomObj₀Equiv_symm, uncurry_curry]

end Masullo.Complete.EInfinity.OperatorDescent.Arity
