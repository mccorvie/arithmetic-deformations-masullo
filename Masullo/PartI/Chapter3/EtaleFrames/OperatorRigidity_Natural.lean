module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Transform

/-!
# Constancy on the fibres of a projection

A contraction in horizontal degree zero suffices to recover every component from one representative over each vertex.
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


theorem linked_constant {T : Type u} (g : C → T)
    (hg : ∀ ⦃x y : C⦄ (f : x ⟶ y), OverId P f → g x = g y)
    {L M : Strings P 0 ⥤ Strings P 0} (h : Linked L M) (s : Strings P 0) :
    g ((L.obj s).seq.obj 0) = g ((M.obj s).seq.obj 0) := by
  unfold Linked at h
  induction h with
  | rel x y a =>
    obtain ⟨a⟩ := a
    exact hg _ ((a.app s).over 0)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig

/-- Representative over each vertex chosen by the degree-zero contraction. -/
@[expose] def rep (a : Strings.Contraction P 0) (y : D) : C :=
  (a.lift (ComposableArrows.mk₀ y)).seq.obj 0

theorem rep_obj (a : Strings.Contraction P 0) (y : D) : P.obj (rep P a y) = y :=
  congrArg (fun s : ComposableArrows D 0 => s.obj 0) (a.section_eq (ComposableArrows.mk₀ y))

theorem constant_rep {T : Type u} (g : C → T)
    (hg : ∀ ⦃x y : C⦄ (f : x ⟶ y), OverId P f → g x = g y)
    (a : Strings.Contraction P 0) (x : C) : g x = g (rep P a (P.obj x)) := by
  have ht := linked_constant P g hg a.links ⟨ComposableArrows.mk₀ x⟩
  change g x = g ((a.lift (ComposableArrows.mk₀ x ⋙ P)).seq.obj 0) at ht
  rw [show (ComposableArrows.mk₀ x ⋙ P : ComposableArrows D 0) =
    ComposableArrows.mk₀ (P.obj x) from ComposableArrows.ext₀ rfl] at ht
  exact ht

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
