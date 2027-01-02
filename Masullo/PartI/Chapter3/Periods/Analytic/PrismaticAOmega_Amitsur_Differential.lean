module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Contraction

/-!
# Almost contraction of the augmented Amitsur complex

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. The homotopy multiplies by f(1) and works also for degree zero cocycles of the unaugmented complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

/-- Alternating insertion on the n-fold tensor product. -/
@[expose] def boundary (n : ℕ) : (PowT) n →ₗ[R] (PowT) (n+1) :=
  ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) • insertUnit R S n i

theorem boundary_apply (n : ℕ) (x : (PowT) n) :
    boundary R S n x = ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) • insertUnit R S n i x := by
  simp only [boundary, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

variable {R S}

theorem contract_boundary (f : S →ₗ[R] R) (n : ℕ) (x : (PowT) (n+1)) :
    contract f (n+1) (boundary R S (n+1) x) =
      f 1 • x - boundary R S n (contract f n x) := by
  rw [boundary_apply, Fin.sum_univ_succ, map_add, map_sum, boundary_apply, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul, contract_front]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_neg, map_zsmul, contract_other]

/-- Degree n of the Čech complex corresponds to n+1 slots.
For n = 0 the preimage is in the empty tensor product. -/
theorem scaled_exact (f : S →ₗ[R] R) (n : ℕ) (x : (PowT) (n+1))
    (h : boundary R S (n+1) x = 0) :
    ∃ y : (PowT) n, boundary R S n y = f 1 • x := by
  have he := contract_boundary f n x
  rw [h, map_zero] at he
  exact ⟨contract f n x,(sub_eq_zero.mp he.symm).symm⟩

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
