module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Component

/-!
# The coCartesian condition after resolution

No flatness is needed for projection operators with quasi-isomorphic components.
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

theorem choiceMap_inert (x : Choice (flat R) (weak R)) (a : x.target ⟶ Y)
    (hu : FinPointed.inert a.base) (ha : componentwise R a) :
    componentwise R (choiceMap R x a).left :=
  first_component R _ (pre_inert R x.arrow x.weak a hu ha)

theorem localizeAll_inert (a : X ⟶ Y) (hu : FinPointed.inert a.base)
    (ha : ∀ j, QuasiIso (a.app j)) :
    ((nerve.edgeMk a).map (localizeAll R)).IsCoCartesian (derivedArity R) :=
  push_right R (choiceMap R (initialChoice R X) a)
    (choiceMap_inert R (initialChoice R X) a hu ha)

end Masullo.Complete.EInfinity.OperatorTuples
