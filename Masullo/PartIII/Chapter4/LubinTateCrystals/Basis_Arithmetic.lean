module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes

/-! Single-place factorials for Complete, Lemma III.4.3.2.1, pp. 327–328.

The exponents are floors of quotients by powers of the residue cardinality.
Splitting off one highest digit preserves addition of these exponents. At a power
of the residue cardinality, the two recurrences for the denominator compute the
numerator after applying divided Frobenius. -/

public section
noncomputable section

namespace Masullo.ADIII.LTCrystals.DividedLine

open NumberField IsDedekindDomain MvPolynomial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F))

local notation "S" => PowerSeries (𝓞 H)
local notation "P" => MvPolynomial (Fin 2) S
local notation "π" => c.pi v
local notation "ϖ" => (PowerSeries.C π : S)
local notation "Q" => v.asIdeal.absNorm
local notation "φ" => M.globalFrobenius v
local notation "d" => M.divisionFactor v
local notation "Ψ" => polyFrobenius M v (Fin 2)
local notation "W" => qFactorialVal Q

theorem q_gt : 1 < Q := NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem pi_ne (c : CoherentGenerators g) : c.pi v ≠ 0 := by
  intro h
  have he := c.generates v
  rw [h, Ideal.span_singleton_zero] at he
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot he.symm

theorem factor_assoc (j : ℕ) : Associated (d (j+1)).constantCoeff π := by
  rw [← Ideal.span_singleton_eq_span_singleton, c.generates, M.divisionFactor_constantCoeff]
  let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (c.pi v)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (c.generates v)

theorem shift (j : ℕ) : φ (d (j+1)) = d (j+2) := by
  simp only [IntegralModel.divisionFactor, pow_succ' (M.globalFrobenius v) j]
  rfl

theorem frob_C (a : S) : Ψ (C a) = C (φ a) := by
  rw [polyFrobenius, eval₂Hom_C, RingHom.comp_apply]

theorem frob_X (i : Fin 2) : Ψ (X i) = X i ^ Q := by
  rw [polyFrobenius, eval₂Hom_X']

theorem frob_h : φ PowerSeries.X = PowerSeries.X * d 1 := by
  rw [M.globalFrobenius_X, ← M.X_mul_firstDivisionFactor]
  rfl

theorem frob_dvd (p : P) : C ϖ ∣ Ψ p - p ^ Q := by
  have h := polyFrobenius_frobenius M v (Fin 2) p
  rw [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H), ← Ideal.map_map, ← c.generates,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  exact h

theorem frob_sub (a : S) : ϖ ∣ φ a - a ^ Q := by
  have h := map_dvd (eval (fun _ : Fin 2 ↦ (0 : S))) (frob_dvd M v (C a))
  rwa [frob_C, map_sub, map_pow, eval_C, eval_C, eval_C] at h

theorem first_decomp : ∃ u : S, d 1 = PowerSeries.X ^ (Q-1) + ϖ * u ∧ u.constantCoeff = 1 := by
  have hq := q_gt v
  obtain ⟨a, ha⟩ := frob_sub M v PowerSeries.X
  rw [frob_h, show (PowerSeries.X : S) ^ Q = PowerSeries.X * PowerSeries.X ^ (Q-1) by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at ha
  have hz := congrArg PowerSeries.constantCoeff ha
  simp only [map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero,
    PowerSeries.constantCoeff_C] at hz
  obtain ⟨u, rfl⟩ := PowerSeries.X_dvd_iff.mpr
    ((mul_eq_zero.mp hz.symm).resolve_left (pi_ne v c))
  rw [← mul_sub, mul_left_comm] at ha
  have he := sub_eq_iff_eq_add'.mp (PowerSeries.X_mul_cancel ha)
  refine ⟨u, he, ?_⟩
  have hu := congrArg PowerSeries.constantCoeff he
  rw [show d 1 = M.firstDivisionFactor v by rfl, M.firstDivisionFactor_constantCoeff,
    map_add, map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega : Q-1 ≠ 0), zero_add] at hu
  exact mul_left_cancel₀ (pi_ne v c) (hu.symm.trans (mul_one _).symm)

/-- Paper: Complete Lemma III.4.3.2.1, p. 327. The single-place factor of the series factorial. -/
@[expose] def denom (n : ℕ) : S := ∏ j ∈ Finset.Icc 1 n, d j ^ (n / Q ^ j)

local notation "B" => denom M v

theorem denom_assoc (n : ℕ) : Associated (B n).constantCoeff (π ^ W n) := by
  rw [denom, map_prod, qFactorialVal, ← Finset.prod_pow_eq_pow_sum]
  apply Associated.prod
  intro j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  rw [map_pow]
  exact (factor_assoc M v i).pow_pow

private theorem vanishing {n j : ℕ} (hj : n < j) : n / Q ^ j = 0 :=
  Nat.div_eq_of_lt (hj.trans (Nat.lt_pow_self (q_gt v)))

theorem denom_extend {n m : ℕ} (hm : n ≤ m) :
    B n = ∏ j ∈ Finset.Icc 1 m, d j ^ (n / Q ^ j) := by
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hm) ?_
  intro j hj hn
  rw [vanishing v (lt_of_not_ge fun h ↦ hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩)),
    pow_zero]

theorem val_extend {n m : ℕ} (hm : n ≤ m) :
    W n = ∑ j ∈ Finset.Icc 1 m, n / Q ^ j := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) ?_
  intro j hj hn
  exact vanishing v (lt_of_not_ge fun h ↦ hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩))

theorem factor_dvd (j n : ℕ) : d (j+1) ^ (n / Q ^ (j+1)) ∣ B n := by
  rw [denom_extend M v (le_max_left n (j+1))]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, le_max_right _ _⟩)

theorem split_denom {a r : ℕ} (h : Q ^ a + r < Q ^ (a+1)) :
    B (Q ^ a + r) = B (Q ^ a) * B r ∧ W (Q ^ a + r) = W (Q ^ a) + W r := by
  have he (j : ℕ) : (Q ^ a + r) / Q ^ j = Q ^ a / Q ^ j + r / Q ^ j := by
    by_cases hj : j ≤ a
    · exact Nat.add_div_of_dvd_right (pow_dvd_pow _ hj)
    have hl := h.trans_le (Nat.pow_le_pow_right (by have := q_gt v; omega) (show a+1 ≤ j by omega))
    rw [Nat.div_eq_of_lt hl, Nat.div_eq_of_lt (show Q ^ a < Q ^ j by omega),
      Nat.div_eq_of_lt (show r < Q ^ j by omega), zero_add]
  constructor
  · rw [denom_extend M v (Nat.le_add_right (Q^a) r), denom_extend M v (Nat.le_add_left r (Q^a)),
      denom, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [he, pow_add]
  · rw [val_extend v (Nat.le_add_right (Q^a) r), val_extend v (Nat.le_add_left r (Q^a)),
      qFactorialVal, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ he j

theorem small {n : ℕ} (hn : n < Q) : B n = 1 ∧ W n = 0 := by
  have he (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : n / Q ^ j = 0 :=
    Nat.div_eq_of_lt (hn.trans_le (le_self_pow₀ (by omega) (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)))
  exact ⟨Finset.prod_eq_one fun j hj ↦ by rw [he j hj, pow_zero], Finset.sum_eq_zero he⟩

/-- Separating the first division factor gives the Frobenius recurrence. -/
theorem step (n : ℕ) :
    B (Q*n) = d 1 ^ n * φ (B n) ∧ W (Q*n) = n + W n := by
  have hq := q_gt v
  have hn : n ≤ Q*n := Nat.le_mul_of_pos_left n (by omega)
  have h1 : Q * n / Q ^ 1 = n := by rw [pow_one, Nat.mul_div_cancel_left _ (by omega)]
  have he (j : ℕ) : Q*n / Q ^ (j+1) = n / Q ^ j := by
    rw [pow_succ', Nat.mul_div_mul_left _ _ (by omega)]
  constructor
  · rw [denom_extend M v (Nat.le_succ (Q*n)), denom_extend M v hn, map_prod,
      ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < Q*n+1+1),
      ← Finset.prod_Ico_add' _ 1 (Q*n+1) 1, h1]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Ico.mp hj).1)
    rw [he, map_pow, shift]
  · rw [val_extend v (Nat.le_succ (Q*n)), val_extend v hn,
      ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < Q*n+1+1),
      ← Finset.sum_Ico_add' _ 1 (Q*n+1) 1, h1]
    exact congrArg (n + ·) (Finset.sum_congr rfl fun j _ ↦ he j)

/-- At a power of Q, the last division factor accounts for the carry. -/
theorem power_step (a : ℕ) :
    B (Q*Q^a) = d (a+1) * B (Q^a) ^ Q ∧ W (Q*Q^a) = 1 + W (Q^a) * Q := by
  induction a with
  | zero =>
    have h := small M v (q_gt v)
    rw [pow_zero, (step M v 1).1, (step M v 1).2, h.1, h.2, map_one, pow_one,
      one_pow, zero_mul]
    exact ⟨rfl, rfl⟩
  | succ a ih =>
    constructor
    · rw [(step M v (Q^(a+1))).1, pow_succ' Q a, ih.1, map_mul, shift, map_pow,
        ← ih.1, (step M v (Q^a)).1, mul_pow, ← pow_mul, mul_comm (Q^a) Q, mul_left_comm]
    · rw [(step M v (Q^(a+1))).2, pow_succ' Q a, (step M v (Q^a)).2, add_mul, mul_comm (Q^a) Q]
      have he := (step M v (Q^a)).2.symm.trans ih.2
      omega

include M in
theorem val_lt {n : ℕ} (hn : 0 < n) : W n < n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hq := q_gt v
    by_cases h : n < Q
    · rw [(small M v h).2]
      exact hn
    have hh := (step M v (n/Q)).2
    have he : W n = W (Q*(n/Q)) := by
      rw [val_extend v (Nat.mul_div_le n Q), qFactorialVal]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
      rw [pow_succ', Nat.mul_div_mul_left _ _ (by omega), Nat.div_div_eq_div_mul]
    rw [he, hh]
    have hlt := ih (n/Q) (Nat.div_lt_self hn hq) (Nat.div_pos (by omega) (by omega))
    have hle := (Nat.mul_le_mul_right (n/Q) hq).trans (Nat.mul_div_le n Q)
    omega

/-- A uniform lower bound from the highest nonzero digit in (III.4.3.2.4). -/
@[expose] def depth (n : ℕ) : ℕ := if n < Q then n else Q - 1 + Nat.log Q n

private theorem depth_mul {n : ℕ} (hn : n ≠ 0) : depth v (Q*n) = Q + Nat.log Q n := by
  have hq := q_gt v
  rw [depth, ite_eq_right (not_lt_of_ge (Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero hn))),
    mul_comm, Nat.log_mul_base hq hn]
  omega

theorem depth_limit (n r : ℕ) (h : r ^ r + r ≤ n) : r ≤ depth v n := by
  rw [depth]
  split
  · omega
  · have hq := q_gt v
    by_cases hr : Q ≤ r
    · have := Nat.le_log_of_pow_le hq ((Nat.pow_le_pow_left hr r).trans
        (show r ^ r ≤ n by omega))
      omega
    omega

theorem depth_increment {k n : ℕ} (hk : 0 < k) (hle : k ≤ n) :
    depth v (Q*n) ≤ depth v (Q*k) + (n-k) := by
  have hq := q_gt v
  rw [depth_mul v (by omega : n ≠ 0), depth_mul v hk.ne']
  induction n, hle using Nat.le_induction with
  | base => omega
  | succ n h ih =>
    have hx := Nat.log_mono_right (b := Q) (show n+1 ≤ n*Q from
      (by have := Nat.mul_le_mul_left n hq; omega))
    rw [Nat.log_mul_base hq (by omega : n ≠ 0)] at hx
    omega

theorem depth_power (a : ℕ) : depth v (Q^(a+1)) = Q+a := by
  have hq := q_gt v
  rw [pow_succ', depth_mul v (pow_ne_zero _ (by omega)), Nat.log_pow hq]

theorem depth_power_le (a : ℕ) : Q + a ≤ Q^(a+1) := by
  have hq := q_gt v
  induction a with
  | zero => rw [add_zero, pow_one]
  | succ a ih =>
    have h := Nat.mul_le_mul_left (Q^(a+1)) hq
    rw [pow_succ Q (a+1)]
    omega

end Masullo.ADIII.LTCrystals.DividedLine
