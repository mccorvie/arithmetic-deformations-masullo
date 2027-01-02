module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Basis

/-!
# Writing an operator at fixed arities

Read the component maps without changing the pointed map or imposing any flatness hypotheses.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {m n : FinPointed.{1}}

variable {X X' X'' : Fin m.len → CochainComplex (ModuleCat.{0} R) ℤ}
variable {Y Y' Y'' : Fin n.len → CochainComplex (ModuleCat.{0} R) ℤ}

/-- The component data of an operator over a prescribed pointed map. -/
@[expose, implicit_reducible] def Inputs (u : m ⟶ n) (X : Fin m.len → Ch) (Y : Fin n.len → Ch) :=
  ∀ j : Fin n.len, listTensor X (u.fiber j) ⟶ Y j

/-- The corresponding operator. -/
@[expose] def op (u : m ⟶ n) (a : Inputs R u X Y) :
    (ι Ch m).obj X ⟶ (ι Ch n).obj Y :=
  ⟨u,a⟩

theorem op_injective (u : m ⟶ n) : Function.Injective (op R (X := X) (Y := Y) u) := by
  intro a b h
  exact eq_of_heq (CategoryOfOperators.Hom.mk.inj h).2

end Masullo.Complete.EInfinity.OperatorTuples
