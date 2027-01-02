module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SpecifiedFibre

/-!
# The two specified edges of the arity-one comparison
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton.Explicit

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

private theorem tuple_witness :
    Witness (derivedArity R)
      (nerveMap (goodSource (flat R) (weak R)) ≫ localizeFlat R)
      (nerveMap (projection (flat R) (weak R)) ≫ localizeAll R)
      (OperatorTuples.comparison R).edge := by
  refine ⟨OperatorTuples.comparison R, rfl, OperatorTuples.comparison_equiv R, ?_⟩
  rw [Category.assoc, localizeAll_over]
  exact OperatorTuples.comparison_vertical R

private theorem label_witness :
    Witness (derivedArity R) (OperatorRealization.labelled R)
      (nerveMap (OperatorRealization.forget R) ≫ OperatorRealization.realize R)
      (OperatorRealization.comparison R).edge := by
  refine ⟨OperatorRealization.comparison R, rfl, OperatorRealization.comparison_equiv R, ?_⟩
  rw [Category.assoc, OperatorRealization.realize_over]
  exact OperatorRealization.comparison_vertical R

/-- K-flat resolution using precisely the comparison on the chosen tuples. -/
theorem resolve :
    ∃ e : Edge point(lower (ChainAlgebra.evaluation R) ≫ CAlgEndpoint.toSingleton R)
      point(localized R one), e.IsEquivalence ∧
        ((ihom (nerve (ChainAlgebra R))).map (fiber (derivedArity R)
        (FinPointed.vertex one)).ι).app _ e.edge =
        ((MonoidalClosed.pre (nerveMap (choices R one))).app (derivedOp R)).app _
          (OperatorTuples.comparison R).edge := by
  apply restrict_witness
  rw [← on_singleton, Category.assoc, localized_ι, ← choices_localized]
  exact (tuple_witness R).pre (nerveMap (choices R one))

/-- The realization equivalence evaluated at the singleton labels. -/
theorem realize :
    ∃ e : Edge point(localized R one) point(underlying R), e.IsEquivalence ∧
      ((ihom (nerve (ChainAlgebra R))).map (fiber (derivedArity R)
        (FinPointed.vertex one)).ι).app _ e.edge =
        ((MonoidalClosed.pre (nerveMap (fixed (ChainAlgebra R) (singles one)))).app
          (derivedOp R)).app _ (OperatorRealization.comparison R).edge := by
  apply restrict_witness
  rw [localized_ι, underlying_over]
  let k := fixed (ChainAlgebra R) (singles one)
  have h := (label_witness R).pre (nerveMap k)
  change Witness (derivedArity R)
    (nerveMap (k ⋙ OperatorRealization.family R) ≫ localizeAll R)
    (nerveMap (k ⋙ OperatorRealization.forget R) ≫ OperatorRealization.realize R) _ at h
  rw [show k ⋙ OperatorRealization.family R = plain R one from at_labels R one,
    show k ⋙ OperatorRealization.forget R = _ from at_base R one] at h
  exact h

end Masullo.Complete.EInfinity.OperatorSingleton.Explicit
