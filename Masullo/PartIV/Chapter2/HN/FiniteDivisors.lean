module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Ideal.Height

/-!
# Eventual denominator avoidance

The subobject setup starts on p. 416 of the 2026-12-13 Complete edition. The denominator
argument in the proof of Lemma IV.2.3.2.1 appears on p. 417.
-/

public section

namespace Masullo.PartIV.Shtukas.HN

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- Paper: Complete Lemma IV.2.3.2.1 (eventual denominator avoidance), p. 416.
A nonzero element belongs to only finitely many members of an injective sequence of
height-one prime ideals in a Noetherian domain. -/
theorem finite_mem_height_one_primes (P : ℕ → Ideal R) (hprime : ∀ j, (P j).IsPrime)
    (hheight : ∀ j, (P j).height = 1) (hinj : Function.Injective P) {f : R} (hf : f ≠ 0) :
    Set.Finite {j : ℕ | f ∈ P j} := by
  have hfmin : ∀ q ∈ minimalPrimes R, f ∉ q := by
    intro q hq
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hq
    subst q
    simpa only [Ideal.mem_bot] using hf
  have hfinite := Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {f})
  refine (hfinite.preimage hinj.injOn).subset ?_
  intro j hj
  have : (P j).IsPrime := hprime j
  exact Ideal.mem_minimalPrimes_span_singleton_of_height_eq_oneTC hfmin hj (hheight j)

/-- Paper: Complete Lemma IV.2.3.2.1 (eventual denominator avoidance), p. 416.
An injective sequence of height-one prime ideals in a Noetherian domain eventually avoids
any given nonzero denominator. -/
theorem exists_forall_ge_notMem_height_one_primes (P : ℕ → Ideal R)
    (hprime : ∀ j, (P j).IsPrime) (hheight : ∀ j, (P j).height = 1)
    (hinj : Function.Injective P) {f : R} (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ j ≥ N, f ∉ P j := by
  obtain ⟨n, hn⟩ := (finite_mem_height_one_primes P hprime hheight hinj hf).bddAbove
  exact ⟨n + 1, fun j hj hfj ↦ (Nat.not_lt_of_ge (hn hfj)) hj⟩

/-- Paper: Complete Lemma IV.2.3.2.1 (eventual denominator avoidance), p. 416.
A single bound ensures that an injective sequence of height-one prime ideals in a
Noetherian domain avoids every member of a finite set of nonzero denominators. -/
theorem exists_forall_ge_notMem_height_one_primes_finset (P : ℕ → Ideal R)
    (hprime : ∀ j, (P j).IsPrime) (hheight : ∀ j, (P j).height = 1)
    (hinj : Function.Injective P) (S : Finset R) (hS : ∀ f ∈ S, f ≠ 0) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ f ∈ S, f ∉ P j := by
  have hprod : (∏ f ∈ S, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  obtain ⟨N, hN⟩ := exists_forall_ge_notMem_height_one_primes P hprime hheight hinj hprod
  refine ⟨N, fun j hj f hf hfP ↦ hN j hj ?_⟩
  exact ((hprime j).prod_mem_iff_exists_mem S).mpr ⟨f, hf, hfP⟩

/-- Paper: Complete Lemma IV.2.3.2.1 (eventual denominator avoidance), p. 416.
A single bound ensures avoidance of all nonzero denominators indexed by a finite type. -/
theorem exists_forall_ge_notMem_height_one_primes_family (P : ℕ → Ideal R)
    (hprime : ∀ j, (P j).IsPrime) (hheight : ∀ j, (P j).height = 1)
    (hinj : Function.Injective P) {ι : Sort*} [Finite ι] (f : ι → R) (hf : ∀ i, f i ≠ 0) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ i, f i ∉ P j := by
  have hfinite := Set.finite_range f
  have hS : ∀ x ∈ hfinite.toFinset, x ≠ 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := hfinite.mem_toFinset.mp hx
    exact hf i
  obtain ⟨N, hN⟩ := exists_forall_ge_notMem_height_one_primes_finset
    P hprime hheight hinj hfinite.toFinset hS
  exact ⟨N, fun j hj i ↦ hN j hj (f i) (hfinite.mem_toFinset.mpr (Set.mem_range_self i))⟩

/-- Paper: Complete Lemma IV.2.3.2.1 (eventual denominator avoidance), p. 416.
For all sufficiently large indices, the corresponding prime element in a pairwise
nonassociated sequence divides none of a finite set of nonzero denominators. -/
theorem exists_forall_ge_not_dvd_prime_finset (d : ℕ → R) (hprime : ∀ j, Prime (d j))
    (hdistinct : Pairwise fun i j ↦ ¬ Associated (d i) (d j))
    (S : Finset R) (hS : ∀ f ∈ S, f ≠ 0) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ f ∈ S, ¬ d j ∣ f := by
  have hP (j : ℕ) : (Ideal.span {d j}).IsPrime :=
    (Ideal.span_singleton_prime (hprime j).ne_zero).mpr (hprime j)
  have hheight (j : ℕ) : (Ideal.span {d j}).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr (hprime j).ne_zero) (hprime j).not_isUnit
  have hinj : Function.Injective (fun j ↦ Ideal.span {d j}) := by
    intro i j hij
    by_contra hne
    exact hdistinct hne (Ideal.span_singleton_eq_span_singleton.mp hij)
  obtain ⟨N, hN⟩ := exists_forall_ge_notMem_height_one_primes_finset
    (fun j ↦ Ideal.span {d j}) hP hheight hinj S hS
  exact ⟨N, fun j hj f hf hdiv ↦ hN j hj f hf (Ideal.mem_span_singleton.mpr hdiv)⟩

end Masullo.PartIV.Shtukas.HN
