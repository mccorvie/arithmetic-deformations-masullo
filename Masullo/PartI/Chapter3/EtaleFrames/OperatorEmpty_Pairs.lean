module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Reach

/-!
# Jointly detecting pairs after adjoining an empty chart

Paper: Complete I.3.5.3.1, pp. 102–103. For two lists over an ordinary chart use their previous union.
Over the adjoined chart the identity pair suffices.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory WithTerminal
universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
local notation "W" => WithTerminal.map P

/-- A common marking in the nonempty part is still jointly detecting. -/
@[expose] def pair_incl {x y : C} (s : Pair P x y) : Pair (W) (of x) (of y) where
  obj := of s.obj
  l := incl.map s.l
  r := incl.map s.r
  left := (terminal_over P).mpr s.left
  right := (terminal_over P).mpr s.right
  joint {z} f g a b := by
    cases z with
    | of z => exact s.joint (z := z) f g a b
    | star => exact Subsingleton.elim _ _

/-- Both markings at the adjoined chart are the identity. -/
@[expose] def pair_star : Pair (W) .star .star where
  obj := .star
  l := 𝟙 _
  r := 𝟙 _
  left := overId_identity _ _
  right := overId_identity _ _
  joint _ _ a _ := by simpa only [Category.id_comp] using a

/-- The common marking for any pair in one fibre. -/
@[expose] def terminal_pair (a : Addition P) {x y : WithTerminal C}
    (e : (W).obj x = (W).obj y) : Pair (W) x y := by
  cases x <;> cases y
  · exact pair_incl P (a.pair (of.inj e))
  · contradiction
  · contradiction
  · exact pair_star P

end Masullo.Complete.EInfinity.OperatorDescent.Union
