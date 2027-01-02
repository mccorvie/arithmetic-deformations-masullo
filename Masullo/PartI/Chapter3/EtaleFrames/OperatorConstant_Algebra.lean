module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Differential
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Units
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Symmetry

/-!
# The constant positive chain algebra

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The whole strict algebra, including the unit and all multiplications, determines a positive commutative injection algebra.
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

/-- An algebra object with every level equal to the given complex. -/
@[expose] def obj : ChainAlgebra R where
  level _ := A.X
  rename _ := 𝟙 _
  rename_id _ := rfl
  rename_comp _ _ := (Category.id_comp _).symm
  positive _ _ := inferInstance
  unit := one A
  mul _ _ := mul A
  laws := {
    unit_closed := one_closed A
    natural := fun _ _ _ _ _ _ => rfl
    left_unit := fun _ => left A
    right_unit := fun _ => right A
    assoc := fun _ _ _ => assoc A
    comm := fun _ _ => comm A
    leibniz := fun _ _ => leibniz A }

end Masullo.Complete.EInfinity.OperatorConstant
