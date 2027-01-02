module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Family

/-!
# K-flat resolution steps for all cochain operators

This verifies the two inputs for lifting arbitrary arity strings with vertical maps of families. The empty fibre contributes the tensor unit.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

/-- The relative step criterion for tuples of unbounded complexes, including
operators with nullary or discarded inputs. -/
theorem steps {J : Type 1} [SmallCategory J] :
    Series.Steps (J := J) (project R) (flat R) (weak R) where
  start {A} hA := start_family R A hA
  step {L A} t hL gL hA := by
    let i : L ⟶ fixFamily R t hL hA :=
      { app := fun j => first R (t.app j)
        naturality := fun _ _ f => (graph_first R (family_graph R t hL hA f)).symm }
    let p : fixFamily R t hL hA ⟶ A :=
      { app := fun j => last R (t.app j)
        naturality := fun _ _ f => graph_last R (family_graph R t hL hA f) }
    exact ⟨fixFamily R t hL hA,i,p,
      fun _ _ f => graph_over R (family_graph R t hL hA f),
      fun j => resolved_flat R (t.app j) (gL j),
      fun j => last_weak R (t.app j),
      NatTrans.ext (funext fun j => first_last R (t.app j))⟩

end Masullo.Complete.EInfinity.OperatorTuples
