module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_NaturalIso
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Edges

/-!
# Inversion on the two diagrams over resolutions

The comparison is a natural equivalence. Thus the same resolution squares give invertible edges in the two diagrams.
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

theorem invert_right {x y : Choice (flat R) (weak R)} (f : x ⟶ y)
    (hf : weak R f.left) : ((nerve.edgeMk f.right).map (localizeAll R)).IsEquivalence := by
  have he : ((nerve.edgeMk f).map
      (nerveMap (goodSource (flat R) (weak R)) ≫ localizeFlat R)).IsEquivalence := by
    apply (Edge.isEquivalence_iff_of_edge_eq (e' :=
      (nerve.edgeMk ((goodSource (flat R) (weak R)).map f)).map (localizeFlat R)) ?_).mpr
    · exact localizeFlat_inverts R _ hf
    · exact congrArg (fun a => (localizeFlat R).app (.op ⦋1⦌) a)
        (nerveMap_app_mk₁ (goodSource (flat R) (weak R)) f)
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := (nerve.edgeMk f).map
    (nerveMap (projection (flat R) (weak R)) ≫ localizeAll R)) ?_).mpr
  · exact invert_transfer (comparison_equiv R) (nerve.edgeMk f) he
  · exact congrArg (fun a => (localizeAll R).app (.op ⦋1⦌) a)
      (nerveMap_app_mk₁ (projection (flat R) (weak R)) f).symm

end Masullo.Complete.EInfinity.OperatorTuples
