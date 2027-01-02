module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_LabelSquare
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Restriction

/-!
# Read the ordinary algebra transformation at arity one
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

theorem label_one :
    SemilinearFamily.atLabel J one = s₁ J ≫ nerveMap (pr) := by
  rw [SemilinearFamily.atLabel, fixed_nerve]
  rfl

namespace SemilinearFamily

variable (u : SemilinearFamily φ F G)

/-- Reading the algebra edge in the total category gives precisely the
restriction of the descended operator transformation to singleton labels. -/
theorem read_at_one :
    Matches (postArrow (U S ≫ inOne S) (homMk u.algebra))
      (preArrow (s₁ J) (preArrow (nerveMap (pr)) (homMk u.operators.val))) := by
  refine (Matches.post_pre_edge (U S ≫ inOne S) (atLabel J one)
    u.algebra u.operators.val (u.algebra_at one)).trans ?_
  rw [pre_pre]
  exact Matches.change_pre label_one _

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
