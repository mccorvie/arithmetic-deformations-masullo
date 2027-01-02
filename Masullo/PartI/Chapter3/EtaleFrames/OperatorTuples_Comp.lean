module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Weak

/-!
# Weak equivalences of tuples form a multiplicative class

Use the fibre category to compose maps componentwise.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

theorem weak_id (X : CategoryOfOperators.{1} Ch) : weak R (𝟙 X) := by
  obtain ⟨m,x⟩ := X
  change weak R (𝟙 ((ι Ch m).obj x))
  rw [← CategoryTheory.Functor.map_id]
  exact IsWeak.tuple _ (fun _ => by change QuasiIso (𝟙 _); infer_instance)

theorem weak_comp {X Y Z : CategoryOfOperators.{1} Ch} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : weak R f) (hg : weak R g) : weak R (f ≫ g) := by
  cases hf with
  | @tuple m X Y φ hφ =>
    cases hg with
    | @tuple _ _ Z ψ hψ =>
      rw [← CategoryTheory.Functor.map_comp]
      apply IsWeak.tuple
      intro i
      have := hφ i
      have := hψ i
      change QuasiIso (φ i ≫ ψ i)
      infer_instance

end Masullo.Complete.EInfinity.OperatorTuples
