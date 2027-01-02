module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ProjectedSquare

/-!
# The positive algebra resolution over the singleton
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher Holim.OrdinalResolution
open scoped Simplicial CategoryTheory.Prod

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk (pt(f))
variable {K X Y Z : SSet.{1}}

open OperatorLabels OperatorLevels OperatorTuples OperatorDescent OperatorSingleton
open CAlgEndpoint Arity
attribute [local instance] CochainComplex.symmetricCategory modAdditive
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]
variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}

local notation "pr" => Union.withParam OperatorLabels.arity J
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "s₁" C:max => nerveMap (fixed C (singles one))
local notation "inOne" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))
local notation "U" T:max => TotalLoc.underlying T

open Series

local notation "choices₁" W:max => nerveMap (W ⋙ choices _ one)
local notation "ev" T:max => ChainAlgebra.evaluation T
local notation "res" T:max => goodSource (OperatorTuples.flat T) (weak T)
local notation "proj" T:max => Series.projection (OperatorTuples.flat T) (weak T)

variable (F)

/-- The K-flat replacement part of the singleton identification. -/
@[expose] def resolveMap :
    H(nerveMap F ≫ lower (ev R) ≫ toSingleton R) ⟶ H(nerveMap F ≫ localized R one) :=
  preArrow (nerveMap F) (homMk (Explicit.resolve R).choose)

theorem resolveMap_project :
    Matches (postArrow (inOne R) (resolveMap F))
      (preArrow (choices₁ F) (homMk (resolutionEdge R).val)) := by
  have := TotalLoc.quasicategory_singleton R
  rw [resolveMap, post_pre]
  have e := Matches.post_pre_edge (inOne R) (nerveMap (choices R one))
    (Explicit.resolve R).choose (resolutionEdge R).val (Explicit.resolve R).choose_spec.2
  refine (e.pull (nerveMap F)).trans ?_
  rw [pre_pre]
  exact Matches.change_pre rfl _

theorem resolveMap_extend (φ : R →+* S) :
    Matches (postArrow (inOne S) (postArrow (modules φ) (resolveMap F)))
      (preArrow (choices₁ F) (homMk (startEdge φ).val)) := by
  refine (extend_project (R := R) (S := S) φ (resolveMap F)).trans ?_
  refine ((resolveMap_project F).push (descent φ).map).trans ?_
  rw [post_pre]
  exact (Matches.post (descent φ).map (resolutionEdge R).val (startEdge φ).val rfl).pull _

end Masullo.Complete.EInfinity.AlgebraScalar
