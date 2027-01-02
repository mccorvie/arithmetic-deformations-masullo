module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization

/-!
# Realization in commutative derived algebras

Each simplex of positive algebra maps acts by a coherent family over the entire operator nerve.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorRealization

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (R : CommRingCat.{0})

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. A simplicial functor from the positive
commutative ℐ-chain algebras to commutative algebras in the derived ∞-category. -/
def algebras : nerve (ChainAlgebra R) ⟶ (TotalLoc.derivedAlgebras R).obj :=
  Subcomplex.lift (sections R) (by
    apply (range_le_fullEnhancedSubcategory_iff _ _).mpr
    intro s
    obtain ⟨A,rfl⟩ := nerveEquiv.symm.surjective s
    exact fun _ _ e h => sections_inert R A e h)

theorem algebras_sections :
    algebras R ≫ (inertSections (derivedArity R)).ι = sections R := by
  unfold algebras
  exact Subcomplex.lift_ι _ _

end Masullo.Complete.EInfinity.OperatorRealization
