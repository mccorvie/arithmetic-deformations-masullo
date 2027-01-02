module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Pack

/-!
# Vertical markings on the good tuples

Restriction at a fixed arity sends each tuplewise quasi-isomorphism to a marked operator edge.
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

theorem marked_map {X Y : CategoryOfOperators.{1} Ch} (f : X ⟶ Y)
    (hf : weak R f) (hx : flat R X) (hy : flat R Y) :
    (nerve.edgeMk ((toFlatOp R).map
      (ObjectProperty.homMk f : (⟨X,hx⟩ : (flat R).FullSubcategory) ⟶ ⟨Y,hy⟩))).edge ∈
        operatorMarking R := by
  cases hf with
  | @tuple m U V a ha =>
    let S : Fin m.len → Flat := fun j => ⟨U j,hx j⟩
    let T : Fin m.len → Flat := fun j => ⟨V j,hy j⟩
    let b : S ⟶ T := fun j => ObjectProperty.homMk (a j)
    refine ⟨m,S,T,b,fun j => ha j,?_⟩
    exact congrArg (fun g => (nerve.edgeMk g).edge)
      (restrict_family (A := S) (B := T) a).symm

theorem marked {X Y : (flat R).FullSubcategory} (f : X ⟶ Y)
    (hf : weak R ((flat R).ι.map f)) :
    (nerve.edgeMk ((toFlatOp R).map f)).edge ∈ operatorMarking R :=
  marked_map R f.hom hf X.property Y.property

end Masullo.Complete.EInfinity.OperatorTuples
