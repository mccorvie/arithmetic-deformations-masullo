module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Choice

/-!
# The two projections of the resolution diagram

The K-flat operator diagram really is the constant tuple of the chosen resolution.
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

/-- The resolved tuple regarded in the full category of K-flat complexes. -/
@[expose] def bundles (m : FinPointed.{1}) : ChainAlgebra R ⥤ (Fin m.len → Flat) :=
  ChainAlgebra.evaluation R ⋙ flatReplacement R ⋙ diagonal Flat m

theorem choices_target (m : FinPointed.{1}) :
    choices R m ⋙ projection (flat R) (weak R) = plain R m := rfl

theorem choices_source (m : FinPointed.{1}) :
    choices R m ⋙ goodSource (flat R) (weak R) ⋙ toFlatOp R =
      bundles R m ⋙ ι Flat m := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact OperatorRestriction.restrict_family (P := flatCochains R)
    (A := (bundles R m).obj X) (B := (bundles R m).obj Y)
    (fun i => ((bundles R m).map f i).hom)

theorem choices_localized (m : FinPointed.{1}) :
    nerveMap (choices R m) ≫ nerveMap (goodSource (flat R) (weak R)) ≫ localizeFlat R =
      lower (bundles R m) ≫ onTuples R m ≫ (fiber (derivedArity R) m.vertex).ι := by
  change nerveMap (choices R m ⋙ goodSource (flat R) (weak R) ⋙ toFlatOp R) ≫ localizeOp R = _
  rw [choices_source]
  erw [onTuples, Category.assoc, fiber.map_ι, ← Category.assoc, ← Category.assoc]
  congr 1
  ext n x
  exact (nerveFiberIso_hom_app_coe Flat m n (x ⋙ bundles R m)).symm

end Masullo.Complete.EInfinity.OperatorSingleton
