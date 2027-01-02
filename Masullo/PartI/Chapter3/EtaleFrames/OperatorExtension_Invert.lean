module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Mark

/-!
# Inverting the weak maps between good tuples

Use the localization of the full operator nerve to invert the vertical weak arrows on K-flat inputs.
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

theorem localizeFlat_inverts :
    Series.Inverts (flat R) (weak R) (localizeFlat R) := by
  intro X Y f hf
  let e := (nerve.edgeMk ((toFlatOp R).map f)).edge
  apply (Edge.isEquivalence_iff_of_edge_eq
    (e' := (Edge.mk' e).map (localizeOp R)) ?_).mpr
  · exact (localizeOp_isLocalization R).isEquivalence_map e (marked R f hf)
  · exact congrArg (fun a => (localizeOp R).app (.op ⦋1⦌) a)
      (nerveMap_app_mk₁ (toFlatOp R) f)

end Masullo.Complete.EInfinity.OperatorTuples
