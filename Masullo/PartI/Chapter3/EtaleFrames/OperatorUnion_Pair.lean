module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Path

/-!
# Combining objects in one fibre

Jointly epimorphic inclusions determine the operation on arrows. Only pairs over an identical base arrow need to extend.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

/-- Two vertical arrows that jointly detect all arrows from their common target. -/
structure Pair (x y : C) where
  obj : C
  l : x ⟶ obj
  r : y ⟶ obj
  left : OverId P l
  right : OverId P r
  joint {z : C} (f g : obj ⟶ z) (hl : l ≫ f = l ≫ g) (hr : r ≫ f = r ≫ g) : f = g

/-- Pairs in each fibre with a common extension on arrows over the same base arrow. -/
structure Addition where
  pair {x y : C} (e : P.obj x = P.obj y) : Pair P x y
  lift {x y x' y' : C} (e : P.obj x = P.obj y) (e' : P.obj x' = P.obj y')
      (f : x ⟶ x') (g : y ⟶ y') (h : P.map f = eqToHom e ≫ P.map g ≫ eqToHom e'.symm) :
    ∃ a : (pair e).obj ⟶ (pair e').obj,
      (pair e).l ≫ a = f ≫ (pair e').l ∧ (pair e).r ≫ a = g ≫ (pair e').r

theorem over_cancel {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (hf : OverId P f) (h : OverId P (f ≫ g)) : OverId P g := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := h
  rw [P.map_comp,ha] at hb
  refine ⟨a.symm.trans b,?_⟩
  rw [← cancel_epi (eqToHom a),hb,eqToHom_trans]

theorem align {x y x' y' : C} (e : P.obj x = P.obj y) (e' : P.obj x' = P.obj y')
    {f : x ⟶ x'} {g : y ⟶ y'} (hf : OverId P f) (hg : OverId P g) :
    P.map f = eqToHom e ≫ P.map g ≫ eqToHom e'.symm := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  rw [ha,hb,eqToHom_trans,eqToHom_trans]

end Masullo.Complete.EInfinity.OperatorDescent.Union
