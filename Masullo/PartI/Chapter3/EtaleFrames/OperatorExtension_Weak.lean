module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Actions

/-!
# Vertical equivalences without flatness hypotheses

The extended functor inverts componentwise quasi-isomorphisms of arbitrary tuples of unbounded complexes.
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

theorem localizeAll_inverts (f : X ⟶ Y) (h : weak R f) :
    ((nerve.edgeMk f).map (localizeAll R)).IsEquivalence :=
  invert_right R (choiceMap R (initialChoice R X) f)
    (choiceMap_weak R (initialChoice R X) f h)

theorem localizeAll_tuple {m : FinPointed.{1}} {U V : Fin m.len → Ch}
    (f : U ⟶ V) (h : ∀ j, QuasiIso (f j)) :
    ((nerve.edgeMk ((ι Ch m).map f)).map (localizeAll R)).IsEquivalence :=
  localizeAll_inverts R _ (IsWeak.tuple f h)

end Masullo.Complete.EInfinity.OperatorTuples
