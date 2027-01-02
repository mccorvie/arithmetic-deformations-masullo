module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Flat

/-!
# Operators on all complexes

Work over the same finite pointed sets as the K-flat operators.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

/-- The ordinary arity projection without the K-flat condition. -/
@[expose] def project : CategoryOfOperators.{1} Ch ⥤ FinPointed.{1} :=
  toFinPointed Ch

/-- The tuples of K-flat complexes. -/
@[expose] def flat : ObjectProperty (CategoryOfOperators.{1} Ch) :=
  fun x => ∀ j, (x.obj j).KFlat

/-- A map of tuples in one fibre is weak when each component is a quasi-isomorphism. -/
inductive IsWeak : {X Y : CategoryOfOperators.{1} Ch} → (X ⟶ Y) → Prop
  | tuple {m : FinPointed.{1}} {X Y : Fin m.len → Ch} (f : X ⟶ Y)
      (hf : ∀ j, QuasiIso (f j)) :
      @IsWeak ⟨m,X⟩ ⟨m,Y⟩ ((ι Ch m).map f)

/-- The class of weak arrows on the category of operators. -/
@[expose] def weak : MorphismProperty (CategoryOfOperators.{1} Ch) :=
  fun _ _ f => IsWeak R f

theorem over_weak {X Y : CategoryOfOperators.{1} Ch} {f : X ⟶ Y}
    (h : weak R f) : OverId (project R) f := by
  cases h with
  | tuple a ha => exact ⟨rfl,rfl⟩

end Masullo.Complete.EInfinity.OperatorTuples
