module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Fixed

/-!
# A map into an inert operator

Precomposing a componentwise quasi-isomorphism over an inert map with a vertical weak arrow preserves the property.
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

/-- Each map out of its ordered tensor is a quasi-isomorphism. -/
@[expose] def componentwise {A B : CategoryOfOperators.{1} Ch} (f : A ⟶ B) : Prop :=
  ∀ j, QuasiIso (f.app j)

theorem pre_tuple {u : m ⟶ n} (hu : FinPointed.inert u)
    (a : Inputs R u X' Y) (ha : ∀ j, QuasiIso (a j)) (f : X ⟶ X') (hf : ∀ i, QuasiIso (f i)) :
    componentwise R ((ι Ch m).map f ≫ op R u a) := by
  rw [pre]
  intro j
  have := inert_list R hu f hf j
  have := ha j
  change QuasiIso (listTensorMap f (u.fiber j) ≫ a j)
  infer_instance

end Masullo.Complete.EInfinity.OperatorTuples
