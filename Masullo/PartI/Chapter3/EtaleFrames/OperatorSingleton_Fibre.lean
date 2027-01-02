module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Resolution
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Labels

/-!
# The arity fibre over a tuple of singleton labels

Compare both the chosen K-flat diagram and the descended diagram with a common diagram in the strict fibre.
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

theorem resolution_vertical :
    Vertical (derivedArity R)
      (nerveMap (goodSource (flat R) (weak R)) ≫ localizeFlat R)
      (nerveMap (projection (flat R) (weak R)) ≫ localizeAll R) := by
  refine ⟨OperatorTuples.comparison R, OperatorTuples.comparison_equiv R, ?_⟩
  rw [Category.assoc, localizeAll_over]
  exact OperatorTuples.comparison_vertical R

theorem resolved_at (m : FinPointed.{1}) :
    Vertical (derivedArity R)
      (lower (bundles R m) ≫ onTuples R m ≫ (fiber (derivedArity R) m.vertex).ι)
      (nerveMap (plain R m) ≫ localizeAll R) := by
  rw [← choices_localized]
  exact (resolution_vertical R).pre (nerveMap (choices R m))

/-- The ordinary tuples localized without choosing a replacement again. -/
def localized (m : FinPointed.{1}) : nerve (ChainAlgebra R) ⟶ fiber (derivedArity R) m.vertex :=
  fiber.lift (nerveMap (plain R m) ≫ localizeAll R) (derivedArity R) m.vertex (by
    rw [Category.assoc, localizeAll_over]
    have hf : plain R m ⋙ project R = (Functor.const (ChainAlgebra R)).obj m := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro x y f
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    change nerveMap (plain R m ⋙ project R) = SSet.const (nerveEquiv.symm m)
    rw [hf]
    simpa only [nerve.objEquiv_symm_eq] using TauCeti.nerveMap_const (ChainAlgebra R) FinPointed m)

theorem localized_ι (m : FinPointed.{1}) :
    localized R m ≫ (fiber (derivedArity R) m.vertex).ι =
      nerveMap (plain R m) ≫ localizeAll R := by
  unfold localized
  exact fiber.lift_ι _ _ _ _

end Masullo.Complete.EInfinity.OperatorSingleton
