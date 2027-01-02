module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_LabelRestriction
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Naturality

/-!
# Image of the specified label comparison in the total operator category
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

local notation "L" => positive.FullSubcategory

variable (F)

/-- Label comparison at the singleton, as an actual arrow of diagrams in
the fibre. -/
@[expose] def labelMap :
    H(nerveMap F ≫ localized R one) ⟶ H(nerveMap F ≫ underlying R) :=
  preArrow (nerveMap F) (homMk (Explicit.realize R).choose)

theorem labelMap_project :
    Matches (postArrow (inOne R) (labelMap F))
      (preArrow (s₁ J) (homMk (paramEdge F).val)) := by
  have := TotalLoc.quasicategory_singleton R
  rw [labelMap, post_pre]
  have e := Matches.post_pre_edge (inOne R) (s₁ (ChainAlgebra R))
    (Explicit.realize R).choose (OperatorRealization.comparison R) (Explicit.realize R).choose_spec.2
  refine (e.pull (nerveMap F)).trans ?_
  have b : preArrow (nerveMap (F.prod (𝟭 L))) (homMk (OperatorRealization.comparison R)) =
      homMk (paramEdge F).val := by
    apply preArrow_edge
    rfl
  refine Matches.trans ?_ ((Matches.of_eq b).pull (s₁ J))
  rw [pre_pre, pre_pre]
  exact Matches.change_pre rfl _

end Masullo.Complete.EInfinity.AlgebraScalar
