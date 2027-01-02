module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Levels

/-!
# A functorial choice over each algebra

Apply the same K-flat replacement as in the established singleton localization.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet MonoidalClosed CartesianMonoidalCategory
open Series
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex one) : SSet)

/-- Resolved copies of the evaluation, as unbundled operators. -/
@[expose] def resolved (m : FinPointed.{1}) :
    ChainAlgebra R ⥤ CategoryOfOperators.{1} Ch :=
  ChainAlgebra.evaluation R ⋙ flatReplacement R ⋙ (flatCochains R).ι ⋙
    diagonal Ch m ⋙ ι Ch m

/-- The augmentation simultaneously on all the entries. -/
@[expose] def augment (m : FinPointed.{1}) : resolved R m ⟶ plain R m where
  app A := (ι Ch m).map
    ((diagonal Ch m).map ((flatAugmentation R).app ((ChainAlgebra.evaluation R).obj A)))
  naturality A B f := by
    let h := congrArg (fun a => (ι Ch m).map ((diagonal Ch m).map a))
      ((flatAugmentation R).naturality ((ChainAlgebra.evaluation R).map f))
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
    exact h

/-- The diagram lifts to the same category of choices used in constructing
the localization on all complexes. -/
@[expose] def choices (m : FinPointed.{1}) :
    ChainAlgebra R ⥤ Choice (flat R) (weak R) where
  obj A := {
    source := (resolved R m).obj A
    target := (plain R m).obj A
    arrow := (augment R m).app A
    good := fun _ => ((flatReplacement R).obj ((ChainAlgebra.evaluation R).obj A)).property
    weak := IsWeak.tuple _ (fun _ => flatAugmentation_quasiIso R _) }
  map f := ⟨(resolved R m).map f,(plain R m).map f,(augment R m).naturality f⟩
  map_id A := Choice.Hom.ext ((resolved R m).map_id A) ((plain R m).map_id A)
  map_comp f g := Choice.Hom.ext ((resolved R m).map_comp f g) ((plain R m).map_comp f g)

end Masullo.Complete.EInfinity.OperatorSingleton
