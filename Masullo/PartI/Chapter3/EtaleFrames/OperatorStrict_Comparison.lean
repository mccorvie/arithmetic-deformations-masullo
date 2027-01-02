module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrict_Flat

/-!
# Comparison with the strict algebra realization

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. A family of K-flat commutative algebras has naturally equivalent realizations using the strict construction and using positive constant diagrams.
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

/-- Paper: Complete I.1.6.4.3, p. 46. A natural equivalence on the full family
of actual commutative algebra objects in the derived symmetric monoidal category. -/
theorem equivalent (hG : ∀ s, flatCochains R (G.obj s).X) :
    Equivalent Alg (flatMap G hG) (positiveMap G) := by
  apply Arity.detect (derivedArity R) P (OperatorLabels.contractions_param S)
  exact (flat_comparison G hG).trans (positive_comparison G)

theorem equivalent_pre {X Y K : SSet.{1}} {f g : K ⟶ X}
    (h : Equivalent X f g) (u : Y ⟶ K) :
    Equivalent X (u ≫ f) (u ≫ g) := by
  obtain ⟨e,he⟩ := h
  exact ⟨(e.map ((MonoidalClosed.pre u).app X)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm u f) (pre_app_app_ihomObj₀Equiv_symm u g),
    (Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _)⟩

end Masullo.Complete.EInfinity.OperatorConstant
