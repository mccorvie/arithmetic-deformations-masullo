module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Shape

/-!
# Recovering the component condition

The inclusion of an ordinary fibre is faithful. After identifying the two arities a vertical arrow is in its image.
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

theorem vertical_tuple {X Y : Fin m.len → Ch}
    (f : (ι Ch m).obj X ⟶ (ι Ch m).obj Y) (h : OverId (project R) f) :
    ∃ φ : X ⟶ Y, (ι Ch m).map φ = f := by
  obtain ⟨e,he⟩ := h
  exact exists_ι_map_eq f he

theorem weak_tuple {X Y : Fin m.len → Ch} (φ : X ⟶ Y) :
    weak R ((ι Ch m).map φ) ↔ ∀ j, QuasiIso (φ j) := by
  refine ⟨fun h => ?_,fun h => IsWeak.tuple φ h⟩
  generalize he : (ι Ch m).map φ = f at h
  change IsWeak R f at h
  cases h with
  | tuple ψ hψ =>
    obtain rfl := (ι Ch m).map_injective he
    exact hψ

end Masullo.Complete.EInfinity.OperatorTuples
