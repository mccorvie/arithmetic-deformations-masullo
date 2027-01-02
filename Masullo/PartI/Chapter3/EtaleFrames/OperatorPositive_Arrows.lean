module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_List
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_ParamContraction

/-!
# Operations on labels

We work over arities in the same universe as the tuples of complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent

variable {m n : FinPointed.{1}}
variable {X X' : Fin m.len → Label} {Y Y' : Fin n.len → Label}

/-- A family of mutually disjoint embeddings at each output. -/
@[expose, implicit_reducible] def Inputs (u : m ⟶ n) (X : Fin m.len → Label) (Y : Fin n.len → Label) :=
  ∀ j : Fin n.len, listTensor X (u.fiber j) ⟶ Y j

/-- Regard the family of embeddings as an operator. -/
@[expose] def op (u : m ⟶ n) (a : Inputs u X Y) :
    (ι Label m).obj X ⟶ (ι Label n).obj Y := ⟨u,a⟩

theorem op_injective (u : m ⟶ n) : Function.Injective (op (X := X) (Y := Y) u) := by
  intro a b h
  exact eq_of_heq (CategoryOfOperators.Hom.mk.inj h).2

end Masullo.Complete.EInfinity.OperatorLabels
