module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrict_Positive

/-!
# Localizing the actual K-flat family

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The existing strict-algebra realization is evaluated before and after localization on the arity diagrams of positive labels.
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

/-- Realize the given family by direct localization of the K-flat operators. -/
@[expose] def flatMap (hG : ∀ s, flatCochains R (G.obj s).X) : nerve S ⟶ Alg :=
  OperatorSingleton.lower (flatLift G hG) ≫
    strictToCAlg R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2

theorem flat_diagram (hG : ∀ s, flatCochains R (G.obj s).X) :
    nerveMap P ≫ Arity.diagram (derivedArity R) (flatMap G hG) =
      nerveMap (direct G hG ⋙ strictOperators Flat) ≫ localizeOp R := by
  erw [Arity.diagram, Arity.run, flatMap, Category.assoc _ (strictToCAlg R _ _),
    ihomOver.homEquiv_comp_coe, strictToCAlg_operators]
  rfl

theorem flat_labelled (hG : ∀ s, flatCochains R (G.obj s).X) :
    nerveMap P ≫ Arity.diagram (derivedArity R) (flatMap G hG) =
      nerveMap (identityChoice G hG) ≫ nerveMap (goodSource (flat R) (weak R)) ≫
        localizeFlat R := by
  rw [flat_diagram, ← recovery]
  rfl

theorem flat_comparison (hG : ∀ s, flatCochains R (G.obj s).X) :
    Equivalent (derivedOp R) (nerveMap P ≫ Arity.diagram (derivedArity R) (flatMap G hG))
      (nerveMap (operation G) ≫ localizeAll R) := by
  rw [flat_labelled]
  obtain ⟨e,he,_⟩ := (OperatorSingleton.resolution_vertical R).pre
    (nerveMap (identityChoice G hG))
  exact ⟨e,he⟩

end Masullo.Complete.EInfinity.OperatorConstant
