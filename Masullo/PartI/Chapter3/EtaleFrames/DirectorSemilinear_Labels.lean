module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Descent

/-!
# Scalar extension and finite labels

The realization of a chain algebra is specified by its comparison with
the diagram at all positive labels. Here the comparison is pulled back
over a parameter category.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher OperatorDescent OperatorLabels OperatorTuples
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "L" => positive.FullSubcategory
local notation "B" => (FinPointed : Type 1)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]

variable (F : J ⥤ ChainAlgebra R)

/-- Operators with labels, before localizing. -/
@[expose] def paramFamily : J × L ⥤ CategoryOfOperators.{1} (Ch R) :=
  F.prod (𝟭 L) ⋙ OperatorRealization.family R

/-- The diagram of realized operators. -/
@[expose] def paramRealize : nerve (J × B) ⟶ derivedOp R :=
  nerveMap (F.prod (𝟭 B)) ≫ OperatorRealization.realize R

/-- The specified comparison of the whole family with its realization. -/
@[expose] def labelEdge (R : CommRingCat.{0}) :
    OverIdentity (derivedArity R) (OperatorRealization.labelled R)
      (nerveMap (OperatorRealization.forget R) ≫ OperatorRealization.realize R) := by
  refine ⟨OperatorRealization.comparison R, ?_⟩
  rw [OperatorRealization.comparison_vertical, Rigid.post_vertex,
    OperatorRealization.labelled_over]

local notation "pr" => Union.withParam OperatorLabels.arity J

/-- Pullback of the label comparison to a parameterized family. -/
@[expose] def paramEdge :
    OverIdentity (derivedArity R) (nerveMap (paramFamily F) ≫ localizeAll R)
      (nerveMap (pr) ≫ paramRealize F) :=
  (labelEdge R).pull (nerveMap (F.prod (𝟭 L)))

theorem paramEdge_equiv : (paramEdge F).val.IsEquivalence := by
  have he : (labelEdge R).val.IsEquivalence := OperatorRealization.comparison_equiv R
  exact (Edge.isEquivalence_ofEq_iff
    (pre_app_app_ihomObj₀Equiv_symm (nerveMap (F.prod (𝟭 L))) (OperatorRealization.labelled R))
    (pre_app_app_ihomObj₀Equiv_symm (nerveMap (F.prod (𝟭 L)))
      (nerveMap (OperatorRealization.forget R) ≫ OperatorRealization.realize R))).mpr
    (he.map _)

variable (φ : R →+* S)

/-- The same comparison after extension of scalars. -/
@[expose] def paramExtended :
    OverIdentity (derivedArity S)
      (nerveMap (paramFamily F) ≫ localizeAll R ≫ (descent φ).map)
      (nerveMap (pr) ≫ paramRealize F ≫ (descent φ).map) :=
  (paramEdge F).push (descent φ).map (descent φ).over

theorem paramExtended_iso : IsIso (homMk (paramExtended F φ).val) := by
  apply (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mp
  exact (Edge.isEquivalence_ofEq_iff
    (Rigid.post_vertex (descent φ).map (nerveMap (paramFamily F) ≫ localizeAll R))
    (Rigid.post_vertex (descent φ).map (nerveMap (pr) ≫ paramRealize F))).mpr
    ((paramEdge_equiv F).map _)

end Masullo.Complete.EInfinity.AlgebraScalar
