module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Symmetric

/-!
# The arity projection has no nonidentity automorphisms

Paper: Complete I.3.5.3.1, pp. 102–103. A natural automorphism fixes the unique nonbasepoint of the singleton, so naturality with respect to all its images fixes every pointed set.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Arity

open CategoryTheory SSet TauCeti
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet.HomotopyCategory

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Only the identity is an invertible endomorphism of this object. -/
@[expose] def Fixed (x : C) : Prop :=
  ∀ f : x ⟶ x, IsIso f → f = 𝟙 x

theorem fixed_of_faithful (F : C ⥤ D) [F.Faithful] (x : C) (h : Fixed (F.obj x)) : Fixed x := by
  intro f hf
  exact F.map_injective ((h (F.map f) inferInstance).trans (F.map_id x).symm)

theorem fixed_of_iso {x y : C} (e : x ≅ y) (h : Fixed y) : Fixed x := by
  intro f hf
  have k := h (e.inv ≫ f ≫ e.hom) inferInstance
  rw [← cancel_mono e.hom, ← cancel_epi e.inv, k, Category.id_comp, e.inv_hom_id]

theorem one_fixed : Fixed (FinPointed.mk 1 : FinPointed.{u}) := by
  intro f hf
  refine FinPointed.hom_ext ?_
  intro i
  fin_cases i
  · exact f.map_zero
  · apply Fin.eq_one_of_ne_zero
    intro h
    have t := congrArg (fun g : (FinPointed.mk 1 : FinPointed.{u}) ⟶
      (FinPointed.mk 1 : FinPointed.{u}) => g.toFun 1) (IsIso.hom_inv_id f)
    change (inv f).toFun (f.toFun 1) = (1 : Fin 2) at t
    change f.toFun 1 = 0 at h
    erw [h, FinPointed.Hom.map_zero] at t
    exact (by decide : (0 : Fin 2) ≠ 1) t

/-- Point each nonbasepoint of the singleton at the prescribed element. -/
@[expose] def pick (m : FinPointed.{u}) (i : Fin (m.len + 1)) : (FinPointed.mk 1 : FinPointed.{u}) ⟶ m :=
  ⟨fun j => if j = 0 then 0 else i, if_pos rfl⟩

theorem fixed_projection (C : Type u) [SmallCategory C] :
    Fixed (CategoryTheory.Prod.snd C FinPointed.{u}) := by
  intro f hf
  refine NatTrans.ext (funext fun x => FinPointed.hom_ext fun i => ?_)
  have h := f.naturality (𝟙 x.1 ×ₘ pick x.2 i)
  change pick x.2 i ≫ f.app x = f.app (x.1,(FinPointed.mk 1 : FinPointed.{u})) ≫ pick x.2 i at h
  erw [one_fixed (f.app (x.1,(FinPointed.mk 1 : FinPointed.{u}))) inferInstance, Category.id_comp] at h
  exact congrArg (fun g : (FinPointed.mk 1 : FinPointed.{u}) ⟶ x.2 => g.toFun 1) h

end Masullo.Complete.EInfinity.OperatorDescent.Arity
