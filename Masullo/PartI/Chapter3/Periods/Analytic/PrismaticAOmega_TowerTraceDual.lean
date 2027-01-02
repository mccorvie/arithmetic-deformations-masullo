module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffine
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Closure
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Finite
public import Mathlib.RingTheory.Unramified.Finite
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Descent
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Localization.Integer

/-!
# Trace duality for integral models of finite étale covers

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10, pp. 36–37,
and SchPS, Theorem 7.9(iii), p. 42. We contract the diagonal on the generic
fibre and clear denominators in its two factors separately.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open TensorProduct Algebra.FormallyUnramified KummerTorus
open scoped nonZeroDivisors

section Diagonal

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  [Module.Finite R B] [Algebra.Etale R B]

/-- Multiplication by the diagonal factors through multiplication of the two factors. -/
private theorem mul_diagonal (z : B ⊗[R] B) :
    z * elem R B = (Algebra.TensorProduct.lmul' R z) • elem R B := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    have h (c d : B) : (c ⊗ₜ[R] d) = (c ⊗ₜ[R] (1 : B)) * (1 ⊗ₜ[R] d) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h a b, mul_assoc, one_tmul_mul_elem, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]

/-- The rank-one formula computes the trace as the value of multiplication
on the diagonal. Here `lmul''` is the left B-linear version of `lmul'`. -/
private theorem trace_diagonal (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B] :
    finiteTrace B (B ⊗[R] B) (elem R B) = 1 := by
  rw [finiteTrace_formula (elem R B) (n := 1) (fun _ ↦ elem R B)
    (fun _ ↦ (Algebra.TensorProduct.lmul'' R).toLinearMap)]
  · rw [Fin.sum_univ_one]
    exact lmul_elem
  · intro z
    rw [Fin.sum_univ_one, mul_comm]
    exact (mul_diagonal z).symm

private theorem trace_tmul (x y : B) :
    finiteTrace B (B ⊗[R] B) (x ⊗ₜ[R] y) = x * algebraMap R B (finiteTrace R B y) := by
  have h : (x ⊗ₜ[R] y) = x • (1 ⊗ₜ[R] y : B ⊗[R] B) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul, finiteTrace_change (AlgEquiv.refl : B ⊗[R] B ≃ₐ[B] B ⊗[R] B)]
  rfl

/-- Any expression for the diagonal gives a dual system for the finite étale trace. -/
theorem finiteTrace_contract {n : ℕ} (x y : Fin n → B)
    (h : elem R B = ∑ i, x i ⊗ₜ[R] y i) (w : B) :
    ∑ i, x i * algebraMap R B (finiteTrace R B (y i * w)) = w := by
  have hw : elem R B * (1 ⊗ₜ[R] w) = w • elem R B := by
    rw [mul_comm, one_tmul_mul_elem, Algebra.smul_def]
    rfl
  have ht := congrArg (finiteTrace B (B ⊗[R] B)) hw
  rw [map_smul, trace_diagonal, smul_eq_mul, mul_one, h, Finset.sum_mul, map_sum] at ht
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, trace_tmul] using ht

end Diagonal

section Denominators

variable {S B : Type} [CommRing S] [CommRing B] [Algebra S B]

private theorem clear_family (p : ℕ) [IsLocalization.Away (p : S) B]
    {n : ℕ} (x : Fin n → B) :
    ∃ (k : ℕ) (u : Fin n → S), ∀ i, algebraMap S B (u i) = (p : B) ^ k * x i := by
  obtain ⟨⟨_, k, rfl⟩, h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : S)) x
  have hx (i : Fin n) : ∃ s : S, algebraMap S B s = (p : B) ^ k * x i := by
    obtain ⟨s, hs⟩ := h i
    exact ⟨s, hs.trans (by rw [Algebra.smul_def, map_pow, map_natCast])⟩
  choose u hu using hx
  exact ⟨k, u, hu⟩

end Denominators

section IntegralModel

variable (p : ℕ) [Fact p.Prime] {A S : Type} [CommRing A] [CommRing S]

local notation "R" => GenericRing p A
local notation "B" => GenericRing p S

/-- A trace on the integral model agreeing with the generic finite étale trace
gives a finite trace dual system up to a single power of p. We retain the base
regularity and linearity hypotheses of the tower, although the calculation only
uses regularity on the source of the trace and the generic trace identity. -/
theorem trace_dual_lattice (_hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (f : A →+* S) (t : S →+ A) (_ht : ∀ a b, t (f a * b) = a * t b) :
    letI := (localMap p R B f).toAlgebra
    ∀ [Module.Finite R B] [Algebra.Etale R B],
      (∀ z : S, algebraMap A R (t z) = finiteTrace R B (algebraMap S B z)) →
      ∃ N n : ℕ, ∃ u v : Fin n → S, ∀ z : S,
        ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z := by
  let := (localMap p R B f).toAlgebra
  intro fin et htrace
  obtain ⟨n, x, y, h⟩ := TensorProduct.exists_sum_tmul_eq (elem R B)
  obtain ⟨k, u, hu⟩ := clear_family (S := S) p x
  obtain ⟨l, v, hv⟩ := clear_family (S := S) p y
  refine ⟨k + l, n, u, v, fun z ↦ away_injective B hS ?_⟩
  have hf (a : A) : algebraMap S B (f a) = algebraMap R B (algebraMap A R a) :=
    (localMap_apply p R B f a).symm
  rw [map_sum, map_mul, map_pow, map_natCast]
  refine Eq.trans ?_ (congrArg ((p : B) ^ (k + l) * ·)
    (finiteTrace_contract x y h (algebraMap S B z)))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Move the second denominator through both additive maps as a natural scalar.
  rw [map_mul, hf, htrace, map_mul, hu, hv, mul_assoc ((p : B) ^ l),
    ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, Nat.cast_pow,
    pow_add, mul_comm _ (_ * x i), mul_mul_mul_comm]

/-- Integrality of every element of the model can be checked after embedding
the model into its generic fibre, keeping the same integral base ring. -/
theorem isIntegral_of_generic (hS : (p : S) ∈ S⁰) (f : A →+* S)
    (h : ∀ z : S, ((algebraMap S B).comp f).IsIntegralElem (algebraMap S B z)) :
    f.IsIntegral :=
  fun z ↦ Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot.integral_of_map
    f (algebraMap S B) (away_injective B hS) (h z)

end IntegralModel

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
