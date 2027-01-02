module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Descent

/-!
# Inert maps after descent

An inert map lifts from the singleton tuple. Its chosen target may use arbitrary positive labels.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorRealization

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (A : ChainAlgebra R)

theorem inert {m n : FinPointed.{1}} (u : m ⟶ n) (hu : FinPointed.inert u) :
    ((nerve.edgeMk (𝟙 A ×ₘ u)).map (realize R)).IsCoCartesian (derivedArity R) := by
  let f := OperatorLabels.step (singles m) u
  have h := cocart_transfer (derivedArity R) (comparison_equiv R)
    (nerve.edgeMk (𝟙 A ×ₘ f)) (labelled_inert R A f hu)
  apply h.of_edge_eq
  exact congrArg (fun a => (realize R).app (.op ⦋1⦌) a)
    (nerveMap_app_mk₁ (forget R) (𝟙 A ×ₘ f))

end Masullo.Complete.EInfinity.OperatorRealization
