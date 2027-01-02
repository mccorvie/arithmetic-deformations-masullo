module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Choice

/-!
# Lifting an individual operator

At the source choose the resolution of the nullary zero operation. Resolve the target relative to this choice.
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

variable {X Y : CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}

/-- An initial choice of resolution of a tuple. -/
@[expose] def initialChoice (X : CategoryOfOperators.{1} Ch) : Choice (flat R) (weak R) :=
  ⟨resolved R (start R X),X,last R (start R X),
    resolved_flat R _ (flat_empty R),last_weak R _⟩

/-- Resolve the target of an operator with prescribed resolution at the source. -/
@[expose] def nextChoice (x : Choice (flat R) (weak R)) (f : x.target ⟶ Y) :
    Choice (flat R) (weak R) :=
  ⟨resolved R (x.arrow ≫ f),Y,last R (x.arrow ≫ f),
    resolved_flat R _ x.good,last_weak R _⟩

/-- The square of resolutions lying over the given operator. -/
@[expose] def choiceMap (x : Choice (flat R) (weak R)) (f : x.target ⟶ Y) :
    x ⟶ nextChoice R x f :=
  ⟨first R (x.arrow ≫ f),f,first_last R (x.arrow ≫ f)⟩

theorem choiceMap_weak (x : Choice (flat R) (weak R)) (f : x.target ⟶ Y)
    (h : weak R f) : weak R (choiceMap R x f).left :=
  (weak_laws R).cancel (nextChoice R x f).weak
    ((choiceMap R x f).comm.symm ▸ (weak_laws R).comp x.weak h)

end Masullo.Complete.EInfinity.OperatorTuples
