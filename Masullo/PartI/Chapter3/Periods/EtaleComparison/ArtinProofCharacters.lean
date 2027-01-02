module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Notation.Pi.Basic

/-!
# Characters of the translation group

The coordinate pairings on a product of cyclic groups are independent
with values in the lifted coefficient group.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof

/-- Coordinate characters with values in the lifted cyclic group. -/
theorem characters (m n : ℕ) :
    Nonempty ((Fin n → ULift.{1} (ZMod m)) ↪ ((Fin n → ZMod m) →+ ULift.{1} (ZMod m))) := by
  let f (x : Fin n → ULift.{1} (ZMod m)) : (Fin n → ZMod m) →+ ULift.{1} (ZMod m) := {
    toFun a := ⟨∑ i, (x i).down * a i⟩
    map_zero' := by simp; rfl
    map_add' a b := by
      apply ULift.ext
      change ∑ i, (x i).down * (a i + b i) =
        (∑ i, (x i).down * a i) + (∑ i, (x i).down * b i)
      simp only [mul_add, Finset.sum_add_distrib] }
  have eval (x : Fin n → ULift.{1} (ZMod m)) (i : Fin n) :
      f x (fun j => if j = i then 1 else 0) = x i := by
    apply ULift.ext
    change ∑ j, (x j).down * (if j = i then 1 else 0) = _
    simp
  refine ⟨⟨f, ?_⟩⟩
  intro x y h
  funext i
  rw [← eval x i, h, eval]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
