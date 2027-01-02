module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Weak
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Transfer
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization

/-!
# CoCartesian images between flat tuples

An operator of K-flats for which every tensor component is a quasi-isomorphism is a tensor pushforward followed by a vertical weak equivalence.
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

theorem push_factor {X Y : CategoryOfOperators.{1} Flat} (f : X ⟶ Y) :
    X.toPushforward f.base ≫ (ι Flat Y.base).map f.app = f := by
  refine CategoryOfOperators.hom_ext (Category.comp_id f.base) fun j => ?_
  dsimp only [ι]
  erw [comp_ofFamily_app]
  rw [toPushforward_app,Category.id_comp]

theorem tuple_equiv {m : FinPointed.{1}} {X Y : Fin m.len → Flat} (f : X ⟶ Y)
    (h : ∀ j, QuasiIso (f j).hom) :
    ((nerve.edgeMk ((ι Flat m).map f)).map (localizeOp R)).IsEquivalence := by
  let e := (nerve.edgeMk ((ι Flat m).map f)).edge
  exact (Edge.isEquivalence_iff_of_edge_eq
    (e := (nerve.edgeMk ((ι Flat m).map f)).map (localizeOp R))
    (e' := (Edge.mk' e).map (localizeOp R)) rfl).mpr
      ((localizeOp_isLocalization R).isEquivalence_map e ⟨m,X,Y,f,h,rfl⟩)

theorem push_flat {X Y : CategoryOfOperators.{1} Flat} (f : X ⟶ Y)
    (hf : ∀ j, QuasiIso (f.app j).hom) :
    ((nerve.edgeMk f).map (localizeOp R)).IsCoCartesian (derivedArity R) := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff _ _ _).mpr (push_factor R f)
  exact SectionLimit.isCoCartesian_of_compStruct (c.map (localizeOp R))
    ((TotalLoc.endpoint R).1.tensor X Y.base f.base)
    (SectionLimit.isCoCartesian_of_isEquivalence (derivedArity R) _
      (tuple_equiv R (m := Y.base) (X := (X.pushforward f.base).obj) (Y := Y.obj) f.app hf))

end Masullo.Complete.EInfinity.OperatorTuples
