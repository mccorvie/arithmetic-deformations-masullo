module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Main

/-!
# The extended operator diagram

Choose the extension once, together with its vertical comparison on the whole resolution category.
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

open Series

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

/-- Send operators between arbitrary complexes to the derived operator category. -/
def localizeAll : nerve (CategoryOfOperators.{1} Ch) ⟶ derivedOp R :=
  (extension_exists R).choose

theorem localizeAll_over :
    localizeAll R ≫ derivedArity R = nerveMap (project R) :=
  (extension_exists R).choose_spec.1

/-- The diagram on resolved sources compares to the diagram on their targets. -/
def comparison :
    Edge point(nerveMap (goodSource (flat R) (weak R)) ≫ localizeFlat R)
      point(nerveMap (projection (flat R) (weak R)) ≫ localizeAll R) :=
  (extension_exists R).choose_spec.2.choose

theorem comparison_equiv : (comparison R).IsEquivalence :=
  (extension_exists R).choose_spec.2.choose_spec.1

theorem comparison_vertical :
    ((ihom (nerve (Choice (flat R) (weak R)))).map (derivedArity R)).app _
        (comparison R).edge =
      (Edge.id point(nerveMap (projection (flat R) (weak R)) ≫ nerveMap (project R))).edge :=
  (extension_exists R).choose_spec.2.choose_spec.2

end Masullo.Complete.EInfinity.OperatorTuples
