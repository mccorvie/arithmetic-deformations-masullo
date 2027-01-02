module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Natural

/-!
# Uniqueness of the resolved map

Two presentations give the same family of input and output maps by faithfulness of the tuple inclusions.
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

theorem unique_graph
    {a : X ⟶ Y} {b : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {z : resolved R a ⟶ resolved R b} (h : Graph R a b f g z)
    {f' : X ⟶ X'} {g' : Y ⟶ Y'} {z' : resolved R a ⟶ resolved R b}
    (h' : Graph R a b f' g' z') (e : f = f') (d : g = g') : z = z' := by
  cases h with
  | @mk m n X X' Y Y' u a b φ ψ h =>
    cases h' with
    | mk _ _ _ φ' ψ' h' =>
      obtain rfl := (ι Ch m).map_injective e
      obtain rfl := (ι Ch n).map_injective d
      rfl

/-- The induced map for a vertical square. -/
@[expose] def lift
    (a : X ⟶ Y) (b : X' ⟶ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : OverId (project R) f) (hg : OverId (project R) g) (h : a ≫ g = f ≫ b) : resolved R a ⟶ resolved R b :=
  (exists_graph R a b f g hf hg h).choose

theorem lift_graph
    (a : X ⟶ Y) (b : X' ⟶ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : OverId (project R) f) (hg : OverId (project R) g) (h : a ≫ g = f ≫ b) :
    Graph R a b f g (lift R a b f g hf hg h) :=
  (exists_graph R a b f g hf hg h).choose_spec

theorem graph_over {a : X ⟶ Y} {b : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {z : resolved R a ⟶ resolved R b} (h : Graph R a b f g z) :
    OverId (project R) z := by
  cases h
  exact ⟨rfl,rfl⟩

end Masullo.Complete.EInfinity.OperatorTuples
