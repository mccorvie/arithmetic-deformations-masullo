module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Cancel

/-!
# The empty input tuple

A natural family of zero maps from the nullary tensors supplies a starting arrow into each vertically varying family.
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

/-- A K-flat tuple with no entries. -/
@[expose] def empty : CategoryOfOperators.{1} Ch :=
  ⟨⟨0⟩,fun j => Fin.elim0 j⟩

theorem flat_empty : flat R (empty R) :=
  fun j => Fin.elim0 j

/-- The input tensor at each output is sent to zero. -/
@[expose] def start (X : CategoryOfOperators.{1} Ch) : empty R ⟶ X :=
  ⟨⟨fun _ => 0,rfl⟩,fun _ => 0⟩

theorem start_tuple {X Y : Fin m.len → Ch} (φ : X ⟶ Y) :
    start R ((ι Ch m).obj X) ≫ (ι Ch m).map φ = start R ((ι Ch m).obj Y) := by
  refine CategoryOfOperators.hom_ext (Category.comp_id _) fun j => ?_
  dsimp only [ι]
  rw [comp_ofFamily_app]
  simp only [start,Limits.zero_comp,Limits.comp_zero]

theorem start_natural {X Y : CategoryOfOperators.{1} Ch} (f : X ⟶ Y)
    (h : OverId (project R) f) : start R X ≫ f = start R Y := by
  obtain ⟨m,X⟩ := X
  obtain ⟨n,Y⟩ := Y
  obtain ⟨e,he⟩ := h
  change m = n at e
  subst n
  obtain ⟨φ,rfl⟩ := exists_ι_map_eq (C := Ch) (n := m) (Y := X) (Y' := Y) f he
  exact start_tuple R φ

end Masullo.Complete.EInfinity.OperatorTuples
