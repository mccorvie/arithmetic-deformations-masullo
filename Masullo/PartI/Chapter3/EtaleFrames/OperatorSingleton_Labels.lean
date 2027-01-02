module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Evaluate
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Levels

/-!
# The underlying family over each arity

The relative comparison can be restricted to constant tuples of singleton labels.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet MonoidalClosed CartesianMonoidalCategory
open Series
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex one) : SSet)

theorem labels_vertical :
    Vertical (derivedArity R) (OperatorRealization.labelled R)
      (nerveMap (OperatorRealization.forget R) ≫ OperatorRealization.realize R) := by
  refine ⟨OperatorRealization.comparison R, OperatorRealization.comparison_equiv R, ?_⟩
  rw [Category.assoc, OperatorRealization.realize_over]
  exact OperatorRealization.comparison_vertical R

theorem labels_at (m : FinPointed.{1}) :
    Vertical (derivedArity R) (nerveMap (plain R m) ≫ localizeAll R)
      (nerveMap (fixed (ChainAlgebra R) m) ≫ OperatorRealization.realize R) := by
  have h := (labels_vertical R).pre (nerveMap (fixed (ChainAlgebra R) (singles m)))
  let k := fixed (ChainAlgebra R) (singles m)
  change Vertical (derivedArity R)
    (nerveMap (k ⋙ OperatorRealization.family R) ≫ localizeAll R)
    (nerveMap (k ⋙ OperatorRealization.forget R) ≫ OperatorRealization.realize R) at h
  rw [show k ⋙ OperatorRealization.family R = plain R m from at_labels R m,
    show k ⋙ OperatorRealization.forget R = _ from at_base R m] at h
  exact h

theorem labels_one :
    Vertical (derivedArity R) (nerveMap (plain R one) ≫ localizeAll R)
      (underlying R ≫ (fiber (derivedArity R) (FinPointed.vertex one)).ι) := by
  rw [underlying_over]
  exact labels_at R one

end Masullo.Complete.EInfinity.OperatorSingleton
