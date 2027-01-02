module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Inverts

/-!
# A family in the derived operator category

The labelled diagram is over Fin* and sends changes of positive labels to equivalences.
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

variable (R : CommRingCat.{0})

/-- The whole family before descending along the category of labels. -/
@[expose] def labelled : nerve (ChainAlgebra R × positive.FullSubcategory) ⟶ derivedOp R :=
  nerveMap (family R) ≫ localizeAll R

theorem labelled_over :
    labelled R ≫ derivedArity R = nerveMap (forget R) ≫ nerveMap (base R) := by
  rw [labelled, Category.assoc, localizeAll_over]
  exact congrArg nerveMap (family_over R)

theorem labelled_inverts : Strings.Inverts (forget R) (labelled R) := by
  intro x y f h
  apply (Edge.isEquivalence_iff_of_edge_eq (e' :=
    (nerve.edgeMk ((family R).map f)).map (localizeAll R)) ?_).mpr
  · exact localizeAll_inverts R _ (weak_vertical f h)
  · exact congrArg (fun a => (localizeAll R).app (.op ⦋1⦌) a)
      (nerveMap_app_mk₁ (family R) f)

theorem labelled_inert (A : ChainAlgebra R) {X Y : positive.FullSubcategory}
    (f : X ⟶ Y) (hf : FinPointed.inert f.hom.base) :
    ((nerve.edgeMk (𝟙 A ×ₘ f)).map (labelled R)).IsCoCartesian (derivedArity R) := by
  have h : ((nerve.edgeMk ((family R).map (𝟙 A ×ₘ f))).map
      (localizeAll R)).IsCoCartesian (derivedArity R) := by
    rw [family_fixed]
    exact localizeAll_inert R _ hf (send_inert A _ X.property hf)
  exact h.of_edge_eq (congrArg (fun a => (localizeAll R).app (.op ⦋1⦌) a)
    (nerveMap_app_mk₁ (family R) (𝟙 A ×ₘ f)).symm)

end Masullo.Complete.EInfinity.OperatorRealization
