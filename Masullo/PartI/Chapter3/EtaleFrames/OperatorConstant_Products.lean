module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Recovery
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint

/-!
# Recovery of all iterated products

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The operation carried by an arbitrary fibre of a pointed map is the original multiplication in the algebra. The empty fibre supplies the unit.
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

open TauCeti OperatorLevels

variable (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

theorem product {I : Type} (X : I → Label) (l : List I) :
    OperatorLax.collect (levels (obj A)) X l = strictProduct A l := by
  induction l with
  | nil =>
    erw [OperatorLax.collect_nil, strictProduct_nil]
    exact recover_unit A
  | cons i l ih =>
    erw [OperatorLax.collect_cons, strictProduct_cons]
    change (𝟙 A.X ⊗ₘ OperatorLax.collect (levels (obj A)) X l) ≫
      mulChain (obj A) (X i).val (listTensor X l).val = _
    erw [recover_product, ih, id_tensorHom]
    rfl

end Masullo.Complete.EInfinity.OperatorConstant
