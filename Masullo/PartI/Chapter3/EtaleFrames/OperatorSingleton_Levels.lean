module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Parameters

/-!
# The diagram at singleton labels

On a tuple of singleton labels the diagram acts by the ordinary evaluation of the chain algebra.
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

/-- A constant finite tuple with a map on every entry. -/
@[expose] def diagonal (C : Type 1) [Category.{0} C] (m : FinPointed.{1}) :
    C ⥤ (Fin m.len → C) where
  obj x _ := x
  map f _ := f

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex one) : SSet)

/-- A tuple of copies of the ordinary evaluation, before localization. -/
@[expose] def plain (m : FinPointed.{1}) :
    ChainAlgebra R ⥤ CategoryOfOperators.{1} Ch :=
  ChainAlgebra.evaluation R ⋙ diagonal Ch m ⋙ ι Ch m

theorem at_labels (m : FinPointed.{1}) :
    fixed (ChainAlgebra R) (singles m) ⋙ OperatorRealization.family R = plain R m := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact OperatorRealization.family_parameter f (singles m)

theorem at_base (m : FinPointed.{1}) :
    fixed (ChainAlgebra R) (singles m) ⋙ OperatorRealization.forget R =
      fixed (ChainAlgebra R) m := rfl

end Masullo.Complete.EInfinity.OperatorSingleton
