module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Differential

/-!
# Extracting the first tensor factor

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Retain the first slot as an external tensor factor. No functionals or finite presentations are needed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct TensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

@[expose] def extractMultilinear (n : ℕ) :
    S →ₗ[R] (Fin n → S) →ₘₗ[R] S ⊗[R] ((PowT) n) where
  toFun s := (TensorProduct.mk R S ((PowT) n) s).compMultilinearMap (tprod R)
  map_add' s t := by
    ext m
    exact add_tmul s t (tprod R m)
  map_smul' r s := by
    ext m
    exact (TensorProduct.smul_tmul' r s (tprod R m)).symm

/-- The contracting operation after extension of scalars. -/
@[expose] def extract (n : ℕ) : (PowT) (n+1) →ₗ[R] S ⊗[R] ((PowT) n) :=
  PiTensorProduct.lift (LinearMap.uncurryLeft (M := fun _ : Fin (n+1) => S)
    (extractMultilinear R S n))

theorem extract_pure (n : ℕ) (m : Fin (n+1) → S) :
    extract R S n (tprod R m) = m 0 ⊗ₜ[R] tprod R (Fin.tail m) :=
  PiTensorProduct.lift.tprod _

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
