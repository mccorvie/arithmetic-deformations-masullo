module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Invert
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgCategoricalFibration

/-!
# Coherent localization of operators on all unbounded complexes

The comparison with K-flat localization holds on the whole category of resolutions and is vertical in the base of pointed arities.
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

/-- Extension along the inclusion of the good objects, with a specified coherent
comparison for every tuple of resolutions. -/
theorem extension_exists :
    ∃ H : nerve (CategoryOfOperators.{1} Ch) ⟶ derivedOp R,
      H ≫ derivedArity R = nerveMap (project R) ∧
      ∃ d : Edge point(nerveMap (goodSource (flat R) (weak R)) ≫ localizeFlat R)
          point(nerveMap (projection (flat R) (weak R)) ≫ H),
        d.IsEquivalence ∧
          ((ihom (nerve (Choice (flat R) (weak R)))).map (derivedArity R)).app _ d.edge =
            (Edge.id point(nerveMap (projection (flat R) (weak R)) ≫ nerveMap (project R))).edge :=
  Series.extend (project R) (flat R) (weak R) (weak_laws R)
    (fun _ => steps R) (derivedArity R) (localizeFlat R) (localizeFlat_over R)
    (localizeFlat_inverts R)

end Masullo.Complete.EInfinity.OperatorTuples
