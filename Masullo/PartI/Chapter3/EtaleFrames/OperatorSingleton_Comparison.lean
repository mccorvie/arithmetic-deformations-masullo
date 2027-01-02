module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Fibre

/-!
# Coherent identification of the underlying diagram

The two comparisons are equivalences in the singleton fibre itself.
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

local notation "point(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

theorem on_singleton :
    lower (bundles R one) ≫ onTuples R one =
      lower (ChainAlgebra.evaluation R) ≫ CAlgEndpoint.toSingleton R := by
  have h : nerveMap (diagonal Flat one) ≫ (nerveFiberIso Flat one).hom =
      (nerveFiberOneIso Flat).inv := by
    rw [← cancel_mono (nerveFiberOneIso Flat).hom, Iso.inv_hom_id, nerveFiberOneIso_hom,
      Category.assoc, nerveFiberIso_hom_eval]
    rfl
  change (lower (ChainAlgebra.evaluation R) ≫ nerveMap (flatReplacement R) ≫
      nerveMap (diagonal Flat one)) ≫ _ = _
  erw [onTuples, Category.assoc, Category.assoc, ← Category.assoc (nerveMap (diagonal Flat one)), h]
  rfl

theorem resolved_equiv :
    ∃ e : Edge point(lower (ChainAlgebra.evaluation R) ≫ CAlgEndpoint.toSingleton R)
      point(localized R one), e.IsEquivalence := by
  rw [← on_singleton]
  apply restrict_equiv
  rw [Category.assoc, localized_ι]
  exact resolved_at R one

theorem underlying_equiv :
    ∃ e : Edge point(localized R one) point(underlying R), e.IsEquivalence := by
  apply restrict_equiv
  rw [localized_ι]
  exact labels_one R

end Masullo.Complete.EInfinity.OperatorSingleton
