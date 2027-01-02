module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Push

/-!
# CoCartesian transport along a resolution square

It suffices that the map between the chosen resolutions be a componentwise quasi-isomorphism out of its tensor fibres.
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

theorem push_right {x y : Choice (flat R) (weak R)} (f : x ⟶ y)
    (h : ∀ j, QuasiIso (f.left.app j)) :
    ((nerve.edgeMk f.right).map (localizeAll R)).IsCoCartesian (derivedArity R) := by
  have hl : ((nerve.edgeMk f).map
      (nerveMap (goodSource (flat R) (weak R)) ≫ localizeFlat R)).IsCoCartesian
        (derivedArity R) := by
    refine (push_good R ((goodSource (flat R) (weak R)).map f) h).of_edge_eq ?_
    exact congrArg (fun a => (localizeFlat R).app (.op ⦋1⦌) a)
      (nerveMap_app_mk₁ (goodSource (flat R) (weak R)) f).symm
  refine (cocart_transfer (derivedArity R) (comparison_equiv R)
    (nerve.edgeMk f) hl).of_edge_eq ?_
  exact congrArg (fun a => (localizeAll R).app (.op ⦋1⦌) a)
    (nerveMap_app_mk₁ (projection (flat R) (weak R)) f)

end Masullo.Complete.EInfinity.OperatorTuples
