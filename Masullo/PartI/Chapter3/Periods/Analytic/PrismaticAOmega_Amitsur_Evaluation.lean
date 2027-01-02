module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Differential

/-!
# Evaluating a tensor on the projections

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. At each intersection multiply the sections pulled back along all the projections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

variable {R S} {T : Type w} [CommRing T]

/-- Evaluation by ring homomorphisms agreeing on the base. -/
@[expose] def evaluate {n : ℕ} (a : R →+* T) (b : Fin n → S →+* T)
    (h : ∀ i r, b i (algebraMap R S r) = a r) : (PowT) n →+ T :=
  letI := a.toAlgebra
  let g : Fin n → S →ₗ[R] T := fun i => (AlgHom.mk' (b i) (by
    intro r s
    rw [Algebra.smul_def, map_mul, h, Algebra.smul_def]
    rfl) : S →ₐ[R] T).toLinearMap
  (lift ((MultilinearMap.mkPiAlgebra R (Fin n) T).compLinearMap g :
    (Fin n → S) →ₘₗ[R] T)).toAddMonoidHom

theorem evaluate_pure {n : ℕ} (a : R →+* T) (b : Fin n → S →+* T)
    (h : ∀ i r, b i (algebraMap R S r) = a r) (m : Fin n → S) :
    evaluate a b h (tprod R m) = ∏ i, b i (m i) := by
  let := a.toAlgebra
  unfold evaluate
  rw [LinearMap.toAddMonoidHom_coe, lift.tprod]
  rfl

theorem evaluate_scalar {n : ℕ} (a : R →+* T) (b : Fin n → S →+* T)
    (h : ∀ i r, b i (algebraMap R S r) = a r) (x : (PowT) n) (r : R) :
    evaluate a b h (r • x) = a r * evaluate a b h x := by
  let := a.toAlgebra
  unfold evaluate
  rw [LinearMap.toAddMonoidHom_coe, map_smul, Algebra.smul_def]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
