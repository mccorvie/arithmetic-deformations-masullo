module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Products
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization

/-!
# Iterated products inside the K-flat subcategory

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Packing a multiplication in the full subcategory changes the list tensor by its canonical comparison.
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

open TauCeti CategoryOfOperators OperatorLevels OperatorTuples OperatorRestriction DiscreteResolution
open scoped CategoryTheory.Prod
attribute [local instance high] resolutionFlatBraided

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

variable (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

theorem pack_product {I : Type} (l : List I) (hA : flatCochains R A.X) :
    (strictProduct (flatObject A hA) l).hom =
      (forgetTensor (fun _ : I => (flatObject A hA).X) l).hom ≫ strictProduct A l := by
  induction l with
  | nil =>
    erw [strictProduct_nil, strictProduct_nil, forgetTensor_nil, Category.id_comp]
    rfl
  | cons i l ih =>
    erw [strictProduct_cons, strictProduct_cons, forgetTensor_cons]
    change A.X ◁ (strictProduct (flatObject A hA) l).hom ≫ μ[A.X] = _
    erw [ih, whiskerLeft_comp, Category.assoc]

end Masullo.Complete.EInfinity.OperatorConstant
