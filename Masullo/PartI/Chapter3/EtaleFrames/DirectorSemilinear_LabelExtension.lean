module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SingletonLabels

/-!
# Reading the source comparison after scalar extension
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

theorem modules_project (φ : R →+* S) :
    modules φ ≫ inOne S = inOne R ≫ (descent φ).map := by
  rw [modules, fiber.map_ι]

/-- Project a comparison after extending the diagram in the fibre. -/
theorem extend_project (φ : R →+* S)
    {a b : K ⟶ (fiber (derivedArity R) (FinPointed.vertex one) : SSet)}
    (f : H(a) ⟶ H(b)) :
    Matches (postArrow (inOne S) (postArrow (modules φ) f))
      (postArrow (descent φ).map (postArrow (inOne R) f)) := by
  have := TotalLoc.quasicategory_singleton R
  rw [post_post, post_post]
  exact Matches.change_post (modules_project φ) _

/-- The comparison on singleton labels over the old base projects to the
given transformation on operators, after extension. -/
theorem labelMap_extend (φ : R →+* S) (F : J ⥤ ChainAlgebra R) :
    Matches (postArrow (inOne S) (postArrow (modules φ) (labelMap F)))
      (preArrow (s₁ J) (homMk (paramExtended F φ).val)) := by
  refine (extend_project (R := R) (S := S) φ (labelMap F)).trans ?_
  refine ((labelMap_project F).push (descent φ).map).trans ?_
  rw [post_pre]
  exact (Matches.post (descent φ).map (paramEdge F).val (paramExtended F φ).val rfl).pull _

end Masullo.Complete.EInfinity.AlgebraScalar
