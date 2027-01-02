module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrict_Choice

/-!
# Realizing a constant positive family

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Compute the full arity diagram after precomposition by the label projection. Its comparison with the localized operators is natural in the algebra and the positive labels.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorConstant

open CategoryTheory MonoidalCategory Masullo.ADII.Higher
open OperatorLabels InjectionBar SSet OperatorDescent OperatorDescent.Series
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms
variable {R : CommRingCat.{0}}

open TauCeti CategoryOfOperators OperatorLevels OperatorTuples OperatorRestriction DiscreteResolution
open scoped CategoryTheory.Prod
attribute [local instance high] resolutionFlatBraided

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

open OperatorRealization
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] originalBraiding

variable {S : Type 1} [SmallCategory S]
variable (G : S ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

local notation "Alg" => (inertSections (derivedArity R) : SSet)
local notation "P" => Union.withParam OperatorLabels.arity S

/-- Realize strict algebras by the positive constant construction. -/
@[expose] def positiveMap : nerve S ⟶ Alg :=
  nerveMap (G ⋙ constant R) ≫ OperatorRealization.algebras R

theorem positive_diagram :
    Arity.diagram (derivedArity R) (positiveMap G) =
    nerveMap ((G ⋙ constant R).prod (𝟭 FinPointed.{1})) ≫ OperatorRealization.realize R := by
  erw [Arity.diagram, Arity.run, positiveMap, Category.assoc, algebras_sections,
    ihomOver.homEquiv_comp_coe, family_sections]
  rfl

theorem positive_labelled :
    nerveMap P ≫ Arity.diagram (derivedArity R) (positiveMap G) =
      nerveMap (substitute G) ≫ nerveMap (OperatorRealization.forget R) ≫
        OperatorRealization.realize R := by
  rw [positive_diagram]
  rfl

theorem positive_comparison :
    Equivalent (derivedOp R) (nerveMap (operation G) ≫ localizeAll R)
      (nerveMap P ≫ Arity.diagram (derivedArity R) (positiveMap G)) := by
  rw [positive_labelled]
  obtain ⟨e,he,_⟩ := (OperatorSingleton.labels_vertical R).pre (nerveMap (substitute G))
  exact ⟨e,he⟩

end Masullo.Complete.EInfinity.OperatorConstant
