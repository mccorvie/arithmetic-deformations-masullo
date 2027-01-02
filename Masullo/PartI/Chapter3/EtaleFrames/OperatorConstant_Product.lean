module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLevels

/-!
# Products in a strict algebra of complexes

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The multiplication in the chain tensor product gives bilinear operations on homogeneous elements.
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

/-- The element of degree zero specified by the unit map. -/
@[expose] def one : A.X.X 0 := (η[A.X]).f 0 (1 : R)

/-- Multiplication of homogeneous elements of the two indicated degrees. -/
@[expose] def mul (p q : ℤ) :
    A.X.X p →ₗ[R] A.X.X q →ₗ[R] A.X.X (p+q) :=
  TensorProduct.curry (ιTensorObj A.X A.X p q _ rfl ≫ (μ[A.X]).f (p+q)).hom

theorem unit_element :
    (Element.one R).map η[A.X] = ⟨0, one A⟩ := rfl

theorem pair (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    ((Element.mk p x).pair (Element.mk q y)).map μ[A.X] =
      ⟨p+q,mul A p q x y⟩ := rfl

theorem one_closed : A.X.d 0 1 (one A) = 0 := by
  have h := (η[A.X]).comm 0 1
  have hz : (𝟙_ Ch).d 0 1 = 0 := by
    rfl
  rw [hz, Limits.zero_comp] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)

theorem parity (d : ℤ) :
    (d.negOnePow : ℤ) = if Even d then 1 else -1 := by
  split
  · next h => rw [Int.negOnePow_even _ h]; rfl
  · next h => rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h)]; rfl

end Masullo.Complete.EInfinity.OperatorConstant
