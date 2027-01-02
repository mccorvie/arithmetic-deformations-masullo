module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Localized

/-!
# Descending the positive diagram

Descent along finite labels is relative to arity, including the comparison.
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

local notation "point(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "D" => ChainAlgebra R × (FinPointed : Type 1)
local notation "U" => ChainAlgebra R × positive.FullSubcategory

theorem descent :
    ∃ H : nerve D ⟶ derivedOp R, H ≫ derivedArity R = nerveMap (base R) ∧
      ∃ d : Edge point(labelled R) point(nerveMap (forget R) ≫ H),
        d.IsEquivalence ∧ ((ihom (nerve U)).map (derivedArity R)).app _ d.edge =
          (Edge.id point(nerveMap (forget R) ≫ nerveMap (base R))).edge :=
  Rigid.descend_over (forget R) (derivedArity R) (nerveMap (base R))
    (labelled R) (labelled_over R) (labelled_inverts R)
    (OperatorLabels.contractions_param (ChainAlgebra R))

/-- Coherent family of operators in the derived category. -/
def realize : nerve D ⟶ derivedOp R := (descent R).choose

theorem realize_over :
    realize R ≫ derivedArity R = nerveMap (base R) := (descent R).choose_spec.1

/-- Comparison with the diagrams of ordinary complexes at every positive label. -/
def comparison :
    Edge point(labelled R) point(nerveMap (forget R) ≫ realize R) :=
  (descent R).choose_spec.2.choose

theorem comparison_equiv : (comparison R).IsEquivalence :=
  (descent R).choose_spec.2.choose_spec.1

theorem comparison_vertical :
    ((ihom (nerve U)).map (derivedArity R)).app _ (comparison R).edge =
      (Edge.id point(nerveMap (forget R) ≫ nerveMap (base R))).edge :=
  (descent R).choose_spec.2.choose_spec.2

end Masullo.Complete.EInfinity.OperatorRealization
