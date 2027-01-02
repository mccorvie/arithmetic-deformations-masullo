module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Cofaces

/-!
# Splitting after extension of scalars

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. The scaled exactness problem becomes a question about detection of a single quotient class.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct TensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

theorem external_boundary (n : ℕ) (x : S ⊗[R] ((PowT) n)) :
    (boundary R S n).lTensor S x =
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) • (insertUnit R S n i).lTensor S x := by
  let e : (((PowT) n) →ₗ[R] (PowT) (n+1)) →ₗ[R] S ⊗[R] ((PowT) (n+1)) :=
    (LinearMap.applyₗ x).comp (LinearMap.lTensorHom S)
  change e (boundary R S n) = _
  rw [boundary, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

theorem extract_boundary (n : ℕ) (x : (PowT) (n+1)) :
    extract R S (n+1) (boundary R S (n+1) x) =
      1 ⊗ₜ[R] x - (boundary R S n).lTensor S (extract R S n x) := by
  rw [boundary_apply, Fin.sum_univ_succ, map_add, map_sum, external_boundary, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul, extract_front]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_neg, map_zsmul, extract_other]

theorem unit_tmul_boundary (n : ℕ) (x : (PowT) (n+1)) (h : boundary R S (n+1) x = 0) :
    1 ⊗ₜ[R] x = (boundary R S n).lTensor S (extract R S n x) := by
  have he := extract_boundary R S n x
  rw [h, map_zero] at he
  exact sub_eq_zero.mp he.symm

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
