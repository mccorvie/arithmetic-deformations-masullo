module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Base

/-!
# Nerve maps with unequal morphism universes

Chain algebra maps have a component at every finite set. The underlying complexes have small homs.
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

section
variable {C D E : Type 1} [SmallCategory C] [Category.{0} D] [SmallCategory E]

/-- Ordinary nerve map when only the target category has small homs. -/
@[expose] def lower (F : C ⥤ D) : nerve C ⟶ nerve D where
  app _ := ↾fun x => x ⋙ F
  naturality _ _ _ := rfl

theorem lower_vertex (F : C ⥤ D) (x : C) :
    (lower F).app (.op ⦋0⦌) (nerveEquiv.symm x) = nerveEquiv.symm (F.obj x) :=
  ComposableArrows.ext₀ rfl

theorem lower_edge (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    (lower F).app (.op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (F.map f) :=
  (ComposableArrows.mk₁_hom (ComposableArrows.mk₁ f ⋙ F)).symm

/-- Include the subdiagram with prescribed second coordinate. -/
@[expose] def fixed (C : Type 1) [SmallCategory C] (z : E) : C ⥤ C × E where
  obj x := (x,z)
  map f := f ×ₘ 𝟙 z
  map_comp f g := CategoryTheory.Prod.hom_ext rfl (Category.id_comp (𝟙 z)).symm

theorem fixed_nerve (z : E) :
    lift (SSet.const (nerveEquiv.symm z)) (𝟙 (nerve C)) ≫ OperatorRealization.pair =
      nerveMap (fixed C z) := by
  ext n x
  rfl

end

end Masullo.Complete.EInfinity.OperatorSingleton
