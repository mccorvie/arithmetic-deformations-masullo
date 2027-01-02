module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryCancel
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryArrow

/-!
# The two interior comparisons in the category of operators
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

local notation "Repl" T:max => flatReplacement T
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "row" T:max W:max => (W ⋙ ev T ⋙ Repl T)

namespace SemilinearFamily

variable (u : SemilinearFamily φ F G)

/-- The map in the total operator category, with the common label
comparison removed. The last factor is the given linear map. -/
theorem unary_middle :
    ∃ z : H(choices₁ F ≫ nerveMap (proj R) ≫ nerveMap (ordinaryOperators φ) ≫ localizeAll S) ⟶
        H((nerveMap G ≫ localized S one) ≫ inOne S),
      Matches (postArrow (inOne S) (u.onUnary ≫ resolveMap G))
        ((preArrow (choices₁ F)
          (preArrow (nerveMap (res R) ≫ nerveMap (goodOperators φ)) (homMk (flatEdge S).val) ≫
            homMk (ordinaryAugmentEdge φ).val)) ≫ z) ∧
      Matches z (preArrow (s₁ J) (homMk u.ordinary.val)) := by
  have hl := postArrow_iso (inOne S) _ (moduleStep_iso φ F)
  have hr := postArrow_iso (inOne S) _ (labelMap_iso G)
  obtain ⟨m, h, s⟩ := u.resolution_factors
  erw [← u.unary_relation, resolved_square, preArrow_comp,
    ← Category.assoc u.onUnary, postArrow_comp (inOne S) (moduleStep φ F) ((u.onUnary ≫ resolveMap G) ≫ labelMap G),
    postArrow_comp (inOne S) (u.onUnary ≫ resolveMap G) (labelMap G)] at h
  exact Matches.middle (moduleStep_project φ F) (labelMap_project G) h s

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
