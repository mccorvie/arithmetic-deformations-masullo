module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Parameters

/-!
# The section at a prescribed arity

The uncurried family evaluates by fixing the finite pointed set.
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

/-- The forgotten diagram in the singleton fibre. -/
@[expose] def underlying : nerve (ChainAlgebra R) ⟶ One :=
  OperatorRealization.algebras R ≫
    CAlgEndpoint.forget R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2

theorem at_arity (m : FinPointed.{1}) :
    OperatorRealization.algebras R ≫ CAlgEndpoint.atArity (derivedArity R) m ≫
      (fiber (derivedArity R) m.vertex).ι =
      nerveMap (fixed (ChainAlgebra R) m) ≫ OperatorRealization.realize R := by
  erw [CAlgEndpoint.atArity_eval, ← Category.assoc, OperatorRealization.algebras_sections,
    ← Category.assoc, ← curry_uncurry (OperatorRealization.sections R ≫ _), curry_evalAt,
    ← ihomOver.homEquiv_apply_coe, OperatorRealization.family_sections, ← Category.assoc,
    fixed_nerve]

theorem underlying_over :
    underlying R ≫ (fiber (derivedArity R) (FinPointed.vertex one)).ι =
      nerveMap (fixed (ChainAlgebra R) one) ≫ OperatorRealization.realize R :=
  (Category.assoc _ _ _).trans (at_arity R one)

end Masullo.Complete.EInfinity.OperatorSingleton
