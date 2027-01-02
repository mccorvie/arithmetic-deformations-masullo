module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowWhisker
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Mate

/-!
# The diagram square on the singleton labels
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

namespace SemilinearFamily
variable (u : SemilinearFamily φ F G)
attribute [local instance] paramExtended_iso

/-- Before restricting to an arity, the label comparison cancels the
inverse introduced in descending the transformation. -/
theorem operator_square :
    homMk (paramExtended F φ).val ≫ preArrow (nerveMap (pr)) (homMk u.operators.val) =
      preArrow (nerveMap (paramFamily F)) (homMk (ordinaryComparison φ).val) ≫
        homMk u.ordinary.val ≫ homMk (paramEdge G).val := by
  rw [preArrow_edge _ u.operators.val (u.operators.pull (nerveMap (pr))).val rfl,
    operators_formula, IsIso.hom_inv_id_assoc]
  rw [preArrow_edge _ (ordinaryComparison φ).val
    ((ordinaryComparison φ).pull (nerveMap (paramFamily F))).val rfl]

theorem singleton_square :
    preArrow (s₁ J) (homMk (paramExtended F φ).val) ≫
        preArrow (s₁ J) (preArrow (nerveMap (pr)) (homMk u.operators.val)) =
      preArrow (s₁ J) (preArrow (nerveMap (paramFamily F)) (homMk (ordinaryComparison φ).val)) ≫
        preArrow (s₁ J) (homMk u.ordinary.val) ≫ preArrow (s₁ J) (homMk (paramEdge G).val) := by
  rw [← preArrow_comp, operator_square, preArrow_comp, preArrow_comp]

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
