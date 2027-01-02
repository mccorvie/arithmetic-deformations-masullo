module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Product

/-!
# The differential of the homogeneous product

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Transport the two terms of the tensor differential to the common output degree.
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

theorem component (p q n : ℤ) (e : p+q = n) :
    ιTensorObj A.X A.X p q n e ≫ (μ[A.X]).f n =
      ModuleCat.ofHom (TensorProduct.lift (mul A p q)) ≫ (A.X.XIsoOfEq e).hom := by
  subst n
  exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

theorem leibniz (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    A.X.d (p+q) (p+q+1) (mul A p q x y) =
      (A.X.XIsoOfEq (show p+1+q = p+q+1 by omega)).hom
        (mul A (p+1) q (A.X.d p (p+1) x) y) +
      (if Even p then (1:ℤ) else -1) •
        (A.X.XIsoOfEq (show p+(q+1) = p+q+1 by omega)).hom
          (mul A p (q+1) x (A.X.d q (q+1) y)) := by
  have h := congrArg (fun f => ιTensorObj A.X A.X p q _ rfl ≫ f) ((μ[A.X]).comm (p+q) (p+q+1))
  rw [ιTensorObj_tensor_d_assoc, Preadditive.add_comp, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, component, component, parity] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (x ⊗ₜ[R] y)

end Masullo.Complete.EInfinity.OperatorConstant
