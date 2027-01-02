module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import Mathlib.Tactic.Ring

/-!
# Finite approximation by roots in an integral perfectoid ring

Paper: Complete I.3.5.3.1, pp. 102–103. These auxiliary results implement
§2 of the direct Frobenius argument. The depth is chosen before the ring,
the generators and their roots. Only the regularity of p is required for
cancellation, even when the generators are zero divisors.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [CommRing T] [IsIntegralPerfectoid p T]
  {π : T} {ι : Type} [Fintype ι]

section Divisibility

private theorem root_dvd (hπ : π ^ p = p) {z : T} (hz : (p : T) ∣ z ^ p) : π ∣ z := by
  have : IsAdicComplete (span {π} ^ p) T := by
    rw [span_singleton_pow, hπ]
    infer_instance
  have : IsAdicComplete (span {π}) T := .of_pow hp.out.ne_zero
  exact (frobeniusModPow_injective_iff hπ.dvd).mp
    (IsIntegralPerfectoid.frobeniusModPow_injective hπ.dvd) z (hπ.dvd.trans hz)

private theorem root_pow_dvd (hr : (p : T) ∈ T⁰) (hπ : π ^ p = p)
    {n : ℕ} {z : T} (hz : (p : T) ^ n ∣ z ^ p) : π ^ n ∣ z := by
  induction n generalizing z with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ'] at hz ⊢
    obtain ⟨y, rfl⟩ := root_dvd hπ ((dvd_mul_right _ _).trans hz)
    rw [mul_pow, hπ] at hz
    exact mul_dvd_mul_left π (ih ((dvd_cancel_left_mem_nonZeroDivisors hr).mp hz))

/-- Each extraction at precision j uses p * j divisions by π. -/
theorem pow_dvd_of_pow_dvd_pow (hr : (p : T) ∈ T⁰) (hπ : π ^ p = p)
    {j k : ℕ} {z : T} (hz : (p : T) ^ (j * p ^ k) ∣ z ^ (p ^ k)) :
    (p : T) ^ j ∣ z := by
  induction k with
  | zero => simpa only [pow_zero, mul_one, pow_one] using hz
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc, pow_mul z] at hz
    have h := root_pow_dvd hr hπ hz
    rw [Nat.mul_comm, pow_mul, hπ] at h
    exact ih h

/-- Nilpotents are divisible by every power of p, hence vanish by separatedness. -/
theorem isReduced (hr : (p : T) ∈ T⁰) (hπ : π ^ p = p) : IsReduced T := by
  refine ⟨fun z ⟨k, hk⟩ ↦ IsHausdorff.eq_zero_of_forall_pow_dvd (p : T) fun j ↦ ?_⟩
  apply pow_dvd_of_pow_dvd_pow hr hπ (k := k)
  rw [pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hk]
  exact dvd_zero _

end Divisibility

section Correction

/-- Lift a linear combination through Frobenius, keeping the error in p times
the ideal of roots. The binomial identity also works for p = 2. -/
private theorem lift_sum (d r : ι → T) (hd : ∀ i, r i ^ p = d i) (c : ι → T) :
    ∃ v : ι → T, ∃ u ∈ span (Set.range r),
      (∑ i, v i * r i) ^ p = (∑ i, c i * d i) + (p : T) * u := by
  classical
  choose v hv using fun i ↦ IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p) (c i)
  refine ⟨v, ?_⟩
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Ideal.zero_mem _, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow hp.out.ne_zero, mul_zero, add_zero]
  | @insert i s hi ih =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨w, hw⟩ := hv i
    let I := span (Set.range r)
    let x := v i * r i
    let y := ∑ j ∈ s, v j * r j
    have hr : r i ∈ I := subset_span (Set.mem_range_self i)
    have hx : x ∈ I := I.mul_mem_left _ hr
    have hdI : d i ∈ I := hd i ▸ I.pow_mem_of_mem hr p hp.out.pos
    obtain ⟨t, ht⟩ := exists_add_pow_prime_eq hp.out x y
    refine ⟨u - w * d i + x * y * t, I.add_mem (I.sub_mem hu (I.mul_mem_left _ hdI))
      (I.mul_mem_right _ (I.mul_mem_right _ hx)), ?_⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ht, he]
    rw [show x ^ p = (c i - (p : T) * w) * d i by
      rw [← hw, sub_sub_cancel, ← hd i, ← mul_pow]]
    ring

private theorem correction_eq {x b a u w : T} {L : ℕ}
    (hb : a + (p : T) ^ (L + 1) * w = b ^ p) (hx : x ^ p = a + (p : T) * u) :
    ∃ t : T, (b - x) ^ p = (p : T) * ((p : T) ^ L * w - (u + x * t)) := by
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq hp.out x (b - x)
  rw [add_sub_cancel, hx, ← hb, pow_succ] at ht
  refine ⟨(b - x) * t, ?_⟩
  calc
    _ = (x ^ p + (b - x) ^ p + (p : T) * x * (b - x) * t) -
        x ^ p - (p : T) * x * (b - x) * t := by ring
    _ = _ := by rw [hx, ← ht]; ring

/-- One correction using p-th roots of the generators. Starting with
precision L + 1 leaves precision L on the p-th power of the residual. -/
theorem approximation_step (hr : (p : T) ∈ T⁰) (hπ : π ^ p = p)
    {d r : ι → T} (hd : ∀ i, r i ^ p = d i) {L : ℕ} {b : T}
    (hb : b ^ p ∈ span (Set.range d) ⊔ span {(p : T) ^ (L + 1)}) :
    ∃ (v : ι → T) (z : T), b = (∑ i, v i * r i) + π * z ∧
      z ^ p ∈ span (Set.range r) ⊔ span {(p : T) ^ L} := by
  obtain ⟨a, ha, e, he, hb⟩ := Submodule.mem_sup.mp hb
  obtain ⟨w, rfl⟩ := mem_span_singleton.mp he
  obtain ⟨c, rfl⟩ := mem_span_range_iff_exists_fun.mp ha
  obtain ⟨v, u, hu, hx⟩ := lift_sum d r hd c
  let x := ∑ i, v i * r i
  have hmem : x ∈ span (Set.range r) := mem_span_range_iff_exists_fun.mpr ⟨v, rfl⟩
  obtain ⟨t, ht⟩ := correction_eq hb hx
  obtain ⟨z, hz⟩ := root_dvd hπ ⟨_, ht⟩
  refine ⟨v, z, ?_, ?_⟩
  · rw [← hz, add_sub_cancel]
  rw [hz, mul_pow, hπ, mul_cancel_left_mem_nonZeroDivisors hr] at ht
  rw [ht]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right (mem_span_singleton.mpr (dvd_mul_right _ _)))
    (Ideal.mem_sup_left (Ideal.add_mem _ hu (Ideal.mul_mem_right _ _ hmem)))

end Correction

section Iteration

private theorem span_le_of_roots {s d : ι → T} {n : ℕ} (hn : 0 < n)
    (hs : ∀ i, s i ^ n = d i) : span (Set.range d) ≤ span (Set.range s) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [← hs i]
  exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) n hn

/-- After n corrections the residual is multiplied by π^n. At the first
step the required roots are obtained by powering the given deep roots. -/
private theorem iterate_step (hr : (p : T) ∈ T⁰) (hπ : π ^ p = p)
    {n : ℕ} {d s : ι → T} (hs : ∀ i, s i ^ (p ^ n) = d i) {b : T}
    (hb : b ^ p ∈ span (Set.range d) ⊔ span {(p : T) ^ n}) :
    b ∈ span (Set.range s) ⊔ span {π ^ n} := by
  induction n generalizing d b with
  | zero =>
    apply Ideal.mem_sup_right
    rw [mem_span_singleton, pow_zero]
    exact one_dvd _
  | succ n ih =>
    let r := fun i ↦ s i ^ (p ^ n)
    have hd (i : ι) : r i ^ p = d i := by
      rw [← hs i, pow_succ, pow_mul]
    obtain ⟨v, z, h, hz⟩ := approximation_step hr hπ hd hb
    have hle : span (Set.range r) ≤ span (Set.range s) :=
      span_le_of_roots (pow_pos hp.out.pos n) (fun _ ↦ rfl)
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp (ih (fun _ ↦ rfl) hz)
    rw [h, ← he, mul_add, ← add_assoc, pow_succ']
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.add_mem _
      (hle (mem_span_range_iff_exists_fun.mpr ⟨v, rfl⟩)) (Ideal.mul_mem_left _ π hu)))
      (Ideal.mem_sup_right ?_)
    exact mem_span_singleton.mpr (mul_dvd_mul_left _ (mem_span_singleton.mp hw))

private theorem depth_succ (p ℓ N : ℕ) :
    (∑ j ∈ Finset.range (ℓ + 1), p ^ (j + 1) * N) =
      (∑ j ∈ Finset.range ℓ, p ^ (j + 1) * (p * N)) + p * N := by
  rw [Finset.sum_range_succ', Nat.zero_add, pow_one]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ p (j + 1), Nat.mul_assoc]

/-- A uniform depth for ℓ extractions at final precision N is
N times the sum of p through p^ℓ. Each generator needs only one root. -/
theorem approximate_pow (hr : (p : T) ∈ T⁰) (hπ : π ^ p = p)
    {ℓ N : ℕ} {a : T} {d s : ι → T} (ha : a ^ (p ^ ℓ) ∈ span (Set.range d))
    (hs : ∀ i, s i ^ (p ^ (∑ j ∈ Finset.range ℓ, p ^ (j + 1) * N)) = d i) :
    a ∈ span (Set.range s) ⊔ span {(p : T) ^ N} := by
  induction ℓ generalizing a N s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, pow_one] at ha hs
    rw [funext hs]
    exact Ideal.mem_sup_left ha
  | succ ℓ ih =>
    let r := fun i ↦ s i ^ (p ^ (p * N))
    rw [pow_succ', pow_mul] at ha
    have hb : a ^ p ∈ span (Set.range r) ⊔ span {(p : T) ^ (p * N)} := by
      apply ih ha
      intro i
      rw [← hs i, depth_succ, Nat.add_comm _ (p * N), pow_add, pow_mul]
    have h := iterate_step hr hπ (n := p * N) (s := s) (fun _ ↦ rfl) hb
    rwa [pow_mul π, hπ] at h

end Iteration

/-- For arbitrary radical membership the same depth works in every ring
and for every choice of generators and roots. Any greater depth works too. -/
theorem exists_approximation_depth (p K N : ℕ) [hp : Fact p.Prime] :
    ∃ m : ℕ, ∀ {T : Type} [CommRing T] [IsIntegralPerfectoid p T]
      {ι : Type} [Fintype ι] {π a : T} {d s : ι → T} {n : ℕ},
      (p : T) ∈ T⁰ → π ^ p = p → a ^ K ∈ span (Set.range d) →
      m ≤ n → (∀ i, s i ^ (p ^ n) = d i) →
      a ∈ span (Set.range s) ⊔ span {(p : T) ^ N} := by
  let m := ∑ j ∈ Finset.range K, p ^ (j + 1) * N
  refine ⟨m, ?_⟩
  intro T _ _ ι _ π a d s n hr hπ ha hn hs
  let r := fun i ↦ s i ^ (p ^ (n - m))
  have hd (i : ι) : r i ^ (p ^ m) = d i := by
    rw [← hs i, ← pow_mul, ← pow_add, Nat.sub_add_cancel hn]
  have hle : span (Set.range r) ≤ span (Set.range s) :=
    span_le_of_roots (pow_pos hp.out.pos (n - m)) (fun _ ↦ rfl)
  have h : a ^ (p ^ K) ∈ span (Set.range d) :=
    Ideal.mem_of_dvd _ (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le) ha
  exact (sup_le_sup_right hle _) (approximate_pow hr hπ h hd)

section Partition

/-- A root of p lies in the Jacobson radical by completeness for its own
adic topology. Thus the error p w can be absorbed even for zero divisors. -/
private theorem absorb_error {x : T} (hx : x ^ (4 * p + 2) = p)
    {I : Ideal T} (h : x ∈ I ⊔ span {(p : T) ^ 1}) : x ∈ I := by
  have : IsAdicComplete (span {x} ^ (4 * p + 2)) T := by
    rw [span_singleton_pow, hx]
    infer_instance
  have : IsAdicComplete (span {x}) T := .of_pow (n := 4 * p + 2) (by omega)
  have hj := IsAdicComplete.le_jacobson (span {x}) (mem_span_singleton_self x)
  rw [pow_one] at h
  obtain ⟨y, hy, e, he, hxy⟩ := Submodule.mem_sup.mp h
  obtain ⟨w, rfl⟩ := mem_span_singleton.mp he
  have hu : IsUnit (1 - x ^ (4 * p + 1) * w) := by
    simpa only [mul_neg, ← mul_assoc, ← pow_succ', add_comm, sub_eq_add_neg] using
      (Ring.mem_jacobson_iff.mp hj (-(x ^ (4 * p) * w)))
  apply (I.mul_unit_mem_iff_mem hu).mp
  rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ', hx, sub_eq_iff_eq_add.mpr hxy.symm]
  exact hy

/-- Partition a fixed (4p + 2)-nd root of p by L-th powers. Reserve
one level for the p-th roots of the partition generators and L more
levels so their L-th powers divide the approximate generators. -/
theorem exists_partition_depth (p K L : ℕ) [hp : Fact p.Prime] :
    ∃ m : ℕ, ∀ {T : Type} [CommRing T] [IsIntegralPerfectoid p T]
      {ι : Type} [Fintype ι] {π x : T} {d s : ι → T} {n : ℕ},
      (p : T) ∈ T⁰ → π ^ p = p → x ^ (4 * p + 2) = p → x ^ K ∈ span (Set.range d) →
      m ≤ n → (∀ i, s i ^ (p ^ n) = d i) →
      ∃ h α : ι → T, (∀ i, s i ^ p = h i) ∧ (∀ i, h i ^ (p ^ (n - 1)) = d i) ∧
        x = ∑ i, α i * h i ^ L := by
  obtain ⟨m, hm⟩ := exists_approximation_depth p K 1
  refine ⟨m + L + 1, ?_⟩
  intro T _ _ ι _ π x d s n hr hπ hx ha hn hs
  let h := fun i ↦ s i ^ p
  have hd (i : ι) : h i ^ (p ^ (n - 1)) = d i := by
    rw [← hs i, ← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  let r := fun i ↦ h i ^ (p ^ L)
  have he (i : ι) : r i ^ (p ^ (n - 1 - L)) = d i := by
    rw [← hd i, ← pow_mul, ← pow_add, Nat.add_sub_of_le (by omega : L ≤ n - 1)]
  have hmemb : x ∈ span (Set.range r) := absorb_error hx (hm hr hπ ha (by omega) he)
  have hle : span (Set.range r) ≤ span (Set.range (fun i ↦ h i ^ L)) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_of_dvd _ (pow_dvd_pow (h i) (Nat.lt_pow_self hp.out.one_lt).le)
      (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨α, hα⟩ := mem_span_range_iff_exists_fun.mp (hle hmemb)
  exact ⟨h, α, fun _ ↦ rfl, hd, hα.symm⟩

end Partition

end Masullo.Foundations.PrismaticSite.AOmega.Andre
