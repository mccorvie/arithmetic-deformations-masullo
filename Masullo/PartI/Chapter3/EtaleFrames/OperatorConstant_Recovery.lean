module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Functor

/-!
# Recovery on unary and binary operations

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The multiplicative structure on the resulting chain algebra has the original unit and product as actual chain maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorConstant

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar SSet
open scoped Mixed TensorProduct MonObj Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

theorem recover_unit : unitChain (obj A) = η[A.X] := by
  refine (Element.Generates.unit R).ext ?_
  intro u
  erw [unitChain_one]
  rfl

theorem recover_product (I J : FintypeCat.{0}) :
    mulChain (obj A) I J = μ[A.X] := by
  refine ((OperatorLevels.generate (obj A) I).pair (OperatorLevels.generate (obj A) J)).ext ?_
  rintro ⟨x,y⟩
  rw [mulChain_pair]
  rfl

end Masullo.Complete.EInfinity.OperatorConstant
