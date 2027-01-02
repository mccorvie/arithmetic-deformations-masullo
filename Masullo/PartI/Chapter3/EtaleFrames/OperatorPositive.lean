module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Lifts

/-!
# Positive finite sets give a contractible space of labels

Choose nonempty sets at every input and disjoint injections for each operator, allowing an independent parameter category.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent


theorem contractions (n : ℕ) :
    Nonempty (Strings.Contraction arity n) :=
  Union.contractions arity reach addition n

/-- Simultaneous choices of nonempty labels for a family of operator diagrams. -/
theorem contractions_param (T : Type 1) [SmallCategory T] (n : ℕ) :
    Nonempty (Strings.Contraction (Union.withParam arity T) n) :=
  Union.contractions_param arity T reach addition n

end Masullo.Complete.EInfinity.OperatorLabels
