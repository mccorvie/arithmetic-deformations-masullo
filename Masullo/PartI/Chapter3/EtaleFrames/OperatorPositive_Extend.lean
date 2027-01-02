module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Separation

/-!
# Extending two labelled operations

Take the disjoint union of two maps of tuples over the same pointed map, respecting both inclusions.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent

variable {m n : FinPointed.{1}}
variable {X X' : Fin m.len → Label} {Y Y' : Fin n.len → Label}

theorem extend (f : (ι Label m).obj X ⟶ (ι Label n).obj Y)
    (g : (ι Label m).obj X' ⟶ (ι Label n).obj Y') (h : f.base = g.base) :
    ∃ a : (ι Label m).obj (Label.pairs X X') ⟶ (ι Label n).obj (Label.pairs Y Y'),
      (ι Label m).map (Label.lside X X') ≫ a = f ≫ (ι Label n).map (Label.lside Y Y') ∧
      (ι Label m).map (Label.rside X X') ≫ a = g ≫ (ι Label n).map (Label.rside Y Y') := by
  obtain ⟨u,b⟩ := f
  obtain ⟨v,c⟩ := g
  change u = v at h
  subst v
  let a : Inputs u (Label.pairs X X') (Label.pairs Y Y') :=
    fun j => Label.combine X X' (u.fiber j) (b j) (c j)
  refine ⟨op u a, ?_, ?_⟩
  · change _ = op (X := X) (Y := Y) u b ≫ (ι Label n).map (Label.lside Y Y')
    rw [pre, post]
    exact congrArg (op (X := X) (Y := Label.pairs Y Y') u)
      (funext fun j => Label.combine_left X X' (u.fiber j) (b j) (c j))
  · change _ = op (X := X') (Y := Y') u c ≫ (ι Label n).map (Label.rside Y Y')
    rw [pre, post]
    exact congrArg (op (X := X') (Y := Label.pairs Y Y') u)
      (funext fun j => Label.combine_right X X' (u.fiber j) (b j) (c j))

end Masullo.Complete.EInfinity.OperatorLabels
