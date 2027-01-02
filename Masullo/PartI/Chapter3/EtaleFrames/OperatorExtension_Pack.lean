module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Pack
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Steps

/-!
# Passing to K-flat operators

Turn a family of K-flat complexes into an operator tuple in the K-flat subcategory and retain the base arity.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

open OperatorRestriction SSet
open scoped Simplicial
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- The restriction functor with target the actual input to the operator localization. -/
@[expose] def toFlatOp : (flat R).FullSubcategory ⥤ KFlatOp R :=
  packFunctor (flatCochains R)

theorem toFlatOp_over : toFlatOp R ⋙ arity R = (flat R).ι ⋙ project R := rfl

/-- The functor to be extended from tuples of K-flats to all complexes. -/
@[expose] def localizeFlat : nerve (flat R).FullSubcategory ⟶ derivedOp R :=
  nerveMap (toFlatOp R) ≫ localizeOp R

theorem localizeFlat_over :
    localizeFlat R ≫ derivedArity R = nerveMap ((flat R).ι ⋙ project R) := by
  rw [localizeFlat,Category.assoc,localizeOp_over]
  exact congrArg nerveMap (toFlatOp_over R)

end Masullo.Complete.EInfinity.OperatorTuples
