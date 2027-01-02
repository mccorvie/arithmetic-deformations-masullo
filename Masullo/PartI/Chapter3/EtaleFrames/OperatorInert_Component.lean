module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Singleton

/-!
# The effect of replacing the source tuple

Choose a description of the weak map in its fibre. Each new tensor component is again a quasi-isomorphism.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {X X' X'' Y Y' Y'' : CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}

theorem pre_inert (f : X ⟶ X') (hf : weak R f) (a : X' ⟶ Y)
    (hu : FinPointed.inert a.base) (ha : componentwise R a) :
    componentwise R (f ≫ a) := by
  cases hf with
  | @tuple m S T φ hφ =>
    obtain ⟨n,U⟩ := Y
    exact pre_tuple R (X := S) (X' := T) (Y := U) hu a.app ha φ hφ

theorem first_component (f : X ⟶ Y) (hf : componentwise R f) :
    componentwise R (first R f) := by
  intro j
  have := RelativeFlat.proj_quasi R (f.app j)
  apply (quasiIso_iff_comp_right (RelativeFlat.left R (f.app j))
    (RelativeFlat.proj R (f.app j))).mp
  rw [RelativeFlat.left_proj]
  exact hf j

end Masullo.Complete.EInfinity.OperatorTuples
