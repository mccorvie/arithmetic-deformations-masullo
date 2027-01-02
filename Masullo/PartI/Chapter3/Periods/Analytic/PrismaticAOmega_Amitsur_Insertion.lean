module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit insertion and the first tensor slot

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Use n tensor factors in augmented degree n, including zero factors at the augmentation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

/-- Insert the unit at position i. -/
@[expose] def insertUnit (n : ℕ) (i : Fin (n+1)) :
    (PowT) n →ₗ[R] (PowT) (n+1) :=
  lift (((tprod R : (Fin (n+1) → S) →ₘₗ[R] (PowT) (n+1)).curryMid i) 1)

theorem insertUnit_pure (n : ℕ) (i : Fin (n+1)) (m : Fin n → S) :
    insertUnit R S n i (tprod R m) = tprod R (i.insertNth (1 : S) m) :=
  lift.tprod _

variable {R S}

/-- Apply an R-linear functional on the first tensor factor. -/
@[expose] def contract (f : S →ₗ[R] R) (n : ℕ) :
    (PowT) (n+1) →ₗ[R] (PowT) n :=
  lift (LinearMap.uncurryLeft (M := fun _ : Fin (n+1) => S)
    (f.smulRight (tprod R : (Fin n → S) →ₘₗ[R] (PowT) n)))

theorem contract_pure (f : S →ₗ[R] R) (n : ℕ) (m : Fin (n+1) → S) :
    contract f n (tprod R m) = f (m 0) • tprod R (Fin.tail m) :=
  lift.tprod _

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
