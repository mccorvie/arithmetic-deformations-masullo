module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Left

/-!
# Recognizing the lifted operator

The comparison between a tensor in the full subcategory and its underlying tensor is an isomorphism at every fibre.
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

theorem pack_app {X Y : (flat R).FullSubcategory} (f : X ⟶ Y)
    (j : Fin Y.obj.base.len) :
    (((toFlatOp R).map f).app j).hom =
      (forgetTensor (pack (flatCochains R) X).obj (f.hom.base.fiber j)).hom ≫ f.hom.app j :=
  rfl

theorem pre_iso {X Y Z : Ch} (e : X ≅ Y) (f : Y ⟶ Z) (h : QuasiIso f) :
    QuasiIso (e.hom ≫ f) :=
  (quasiIso_iff_comp_left e.hom f).mpr h

theorem push_good {X Y : (flat R).FullSubcategory} (f : X ⟶ Y)
    (hf : ∀ j, QuasiIso (f.hom.app j)) :
    ((nerve.edgeMk f).map (localizeFlat R)).IsCoCartesian (derivedArity R) := by
  have hs : ∀ j, QuasiIso (((toFlatOp R).map f).app j).hom := by
    intro j
    erw [pack_app R f j]
    exact pre_iso R _ (f.hom.app j) (hf j)
  refine (push_flat R ((toFlatOp R).map f) hs).of_edge_eq ?_
  exact congrArg (fun a => (localizeOp R).app (.op ⦋1⦌) a)
    (nerveMap_app_mk₁ (toFlatOp R) f).symm

end Masullo.Complete.EInfinity.OperatorTuples
