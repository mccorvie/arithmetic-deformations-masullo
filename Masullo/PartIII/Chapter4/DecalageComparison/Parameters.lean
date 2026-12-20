module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes

/-! Complete §III.4.5, pp. 344–355. The integers attached to a place of ramification index `e`
and residue degree `f` over `p`: `u_j`, `c`, `J`, `s`, `N` and `Δ_v`
((III.4.5.2) local indices, (III.4.5.3) parameters, (III.4.5.5) graded parameters). -/

public section

noncomputable section

namespace Masullo.ADIII

/-- Paper: Complete §III.4.5.2.1, p. 345. The order `u_j = w_Q(p^j)` of `c_{p^j}`, `Q = p^f`. -/
def placeU (p f j : ℕ) : ℕ := qFactorialVal (p ^ f) (p ^ j)

/-- Characterizing equation for `placeU`. -/
theorem placeU_def (p f j : ℕ) : placeU p f j = qFactorialVal (p ^ f) (p ^ j) := by rfl

/-- Paper: Complete §III.4.5.2.2, p. 345. The exponent `c`, equal to `e - 1` for `f = 1` and to
`e` for `f > 1`. It bounds the torsion of the discarded summand. -/
def placeC (e f : ℕ) : ℕ := if f = 1 then e - 1 else e

/-- Characterizing equation for `placeC`. -/
theorem placeC_def (e f : ℕ) : placeC e f = if f = 1 then e - 1 else e := by rfl

/-- Paper: Complete §III.4.5.2.2, p. 345. The first index `J` with `(p - 1) u_J ≥ c`. -/
def placeJ (p e f : ℕ) : ℕ := sInf {j | placeC e f ≤ (p - 1) * placeU p f j}

/-- Characterizing equation for `placeJ`. -/
theorem placeJ_def (p e f : ℕ) :
    placeJ p e f = sInf {j | placeC e f ≤ (p - 1) * placeU p f j} := by rfl

/-- Paper: Complete §III.4.5.2.2, p. 345. The exponent `s = u_J`. -/
def placeS (p e f : ℕ) : ℕ := placeU p f (placeJ p e f)

/-- Characterizing equation for `placeS`. -/
theorem placeS_def (p e f : ℕ) : placeS p e f = placeU p f (placeJ p e f) := by rfl

/-- Paper: Complete §III.4.5.3.1, p. 348. The exponent `N = max(c, s)`. -/
def placeN (p e f : ℕ) : ℕ := max (placeC e f) (placeS p e f)

/-- Characterizing equation for `placeN`. -/
theorem placeN_def (p e f : ℕ) : placeN p e f = max (placeC e f) (placeS p e f) := by rfl

/-- Paper: Complete §III.4.5.5.2, p. 354. The difference `Δ_v = e J - s`. The subtraction is
that of integers by `placeS_le`. -/
def placeDelta (p e f : ℕ) : ℕ := e * placeJ p e f - placeS p e f

/-- Characterizing equation for `placeDelta`. -/
theorem placeDelta_def (p e f : ℕ) : placeDelta p e f = e * placeJ p e f - placeS p e f := by rfl

/-- The order `u_0` vanishes. -/
theorem placeU_zero {p f : ℕ} (hp : p.Prime) (hf : 0 < f) : placeU p f 0 = 0 := by
  have h : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp.one_lt
  simp only [placeU, qFactorialVal, pow_zero, Finset.Icc_self, Finset.sum_singleton, pow_one,
    Nat.div_eq_of_lt h]

section DcSwpParamHelpers

private theorem dcSwp_qFactorialVal_sum_through {Q n N : ℕ} (hQ : 1 < Q) (hn : n ≤ N) :
    qFactorialVal Q n = ∑ j ∈ Finset.Icc 1 N, n / Q ^ j := by
  rw [qFactorialVal]
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hn)
  intro j hj hjn
  have hnj : n < j := by
    rw [Finset.mem_Icc] at hj hjn
    omega
  exact Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self hQ))

private theorem dcSwp_qFactorialVal_mono {Q m n : ℕ} (h : m ≤ n) :
    qFactorialVal Q m ≤ qFactorialVal Q n := by
  unfold qFactorialVal
  calc ∑ j ∈ Finset.Icc 1 m, m / Q ^ j ≤ ∑ j ∈ Finset.Icc 1 m, n / Q ^ j :=
        Finset.sum_le_sum fun j _ => Nat.div_le_div_right h
    _ ≤ ∑ j ∈ Finset.Icc 1 n, n / Q ^ j :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

private theorem dcSwp_placeU_succ {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (j : ℕ) :
    qFactorialVal (p ^ f) (p ^ (j + 1)) =
      p * qFactorialVal (p ^ f) (p ^ j) + if f ∣ j + 1 then 1 else 0 := by
  have hQ : 1 < p ^ f := one_lt_pow₀ hp.one_lt hf.ne'
  have hle : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos j.le_succ
  rw [dcSwp_qFactorialVal_sum_through hQ (le_refl (p ^ (j + 1))),
    dcSwp_qFactorialVal_sum_through hQ hle, Finset.mul_sum]
  have hdiv (k : ℕ) : p ^ (j + 1) / (p ^ f) ^ k =
      p * (p ^ j / (p ^ f) ^ k) + if f * k = j + 1 then 1 else 0 := by
    rw [← pow_mul]
    by_cases h : f * k ≤ j
    · rw [ite_eq_right (by omega), add_zero, pow_succ',
        Nat.mul_div_assoc p (pow_dvd_pow p h)]
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : j < f * k)),
        mul_zero, zero_add]
      split_ifs with he
      · rw [he, Nat.div_self (pow_pos hp.pos _)]
      · exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))
  simp only [hdiv, Finset.sum_add_distrib]
  congr 1
  by_cases hd : f ∣ j + 1
  · obtain ⟨k, hk⟩ := hd
    have hkpos : 1 ≤ k := by
      by_contra! h
      have h0 : k = 0 := by omega
      rw [h0, mul_zero] at hk
      omega
    have hkle : k ≤ p ^ (j + 1) :=
      (Nat.le_mul_of_pos_left k hf).trans (hk ▸ (Nat.lt_pow_self hp.one_lt).le)
    rw [Finset.sum_eq_single k, ite_eq_left hk.symm, ite_eq_left ⟨k, hk⟩]
    · intro q _ hq
      exact ite_eq_right (fun he ↦ hq (Nat.eq_of_mul_eq_mul_left hf (he.trans hk)))
    · exact fun h ↦ (h (Finset.mem_Icc.mpr ⟨hkpos, hkle⟩)).elim
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun he ↦ hd ⟨k, he.symm⟩)

end DcSwpParamHelpers

/-- Paper: Complete §III.4.5.2.1, p. 345. The recursion `u_{j+1} = p u_j + 1_{f ∣ j+1}`. -/
theorem placeU_succ {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (j : ℕ) :
    placeU p f (j + 1) = p * placeU p f j + if f ∣ j + 1 then 1 else 0 :=
  dcSwp_placeU_succ hp hf j

section DcSwpParamHelpers2

private theorem dcSwp_placeC_le (e f : ℕ) : placeC e f ≤ e := by
  unfold placeC; split_ifs <;> omega

private theorem dcSwp_mul_split (p u : ℕ) (hp : 1 ≤ p) : p * u = (p - 1) * u + u := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

private theorem dcSwp_ite_le (f j : ℕ) : (if f ∣ j + 1 then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

private theorem dcSwp_u_mono {p f : ℕ} (hp : p.Prime) (hf : 0 < f) : Monotone (placeU p f) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [placeU_succ hp hf]
  exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hp.pos)

private theorem dcSwp_exists_u {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (c : ℕ) :
    ∃ j, c ≤ (p - 1) * placeU p f j := by
  refine ⟨f + c, ?_⟩
  have hQ : 0 < p ^ f := pow_pos hp.pos f
  have h1 : p ^ (f + c) / p ^ f ≤ placeU p f (f + c) := by
    unfold placeU qFactorialVal
    have := Finset.single_le_sum (f := fun j => p ^ (f + c) / (p ^ f) ^ j)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_refl 1, Nat.one_le_pow _ _ hp.pos⟩ :
        1 ∈ Finset.Icc 1 (p ^ (f + c)))
    simpa only [pow_one] using this
  rw [pow_add, Nat.mul_div_cancel_left _ hQ] at h1
  have h2 : c < p ^ c := Nat.lt_pow_self hp.one_lt
  have h3 : 0 < p - 1 := by have := hp.two_le; omega
  calc c ≤ p ^ c := h2.le
    _ ≤ placeU p f (f + c) := h1
    _ ≤ (p - 1) * placeU p f (f + c) := Nat.le_mul_of_pos_left _ h3

private theorem dcSwp_lt_J {p e f i : ℕ} (h : i < placeJ p e f) :
    (p - 1) * placeU p f i < placeC e f :=
  not_le.mp (Nat.notMem_of_lt_sInf h)

private theorem dcSwp_placeJ_eq {p e f j : ℕ} (h : placeC e f ≤ (p - 1) * placeU p f j)
    (hmin : ∀ i < j, (p - 1) * placeU p f i < placeC e f) : placeJ p e f = j := by
  refine le_antisymm (Nat.sInf_le h) ?_
  by_contra hlt
  have hlt' : placeJ p e f < j := not_le.mp hlt
  have hmem : placeJ p e f ∈ {j | placeC e f ≤ (p - 1) * placeU p f j} := Nat.sInf_mem ⟨j, h⟩
  exact absurd hmem (not_le.mpr (hmin _ hlt'))

end DcSwpParamHelpers2

/-- The set defining `J` is nonempty, so that `J` is a genuine minimum. -/
theorem placeJ_spec {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (e : ℕ) :
    placeC e f ≤ (p - 1) * placeU p f (placeJ p e f) :=
  Nat.sInf_mem (s := {j | placeC e f ≤ (p - 1) * placeU p f j}) (dcSwp_exists_u hp hf _)

section DcSwpParamHelpers3

private theorem dcSwp_step_le {p e f i : ℕ} (hp : p.Prime) (hf : 0 < f) (h : i < placeJ p e f) :
    placeU p f (i + 1) ≤ placeU p f i + e := by
  have h1 := dcSwp_lt_J h
  have h2 := dcSwp_placeC_le e f
  have h3 := dcSwp_mul_split p (placeU p f i) hp.one_lt.le
  have h4 := dcSwp_ite_le f i
  rw [placeU_succ hp hf, h3]
  generalize (p - 1) * placeU p f i = a at *
  omega

private theorem dcSwp_step_ge {p e f i : ℕ} (hp : p.Prime) (he : 0 < e) (hf : 0 < f)
    (h : placeJ p e f ≤ i) : placeU p f i + e ≤ placeU p f (i + 1) := by
  have h1 : placeC e f ≤ (p - 1) * placeU p f i :=
    (placeJ_spec hp hf e).trans (Nat.mul_le_mul_left _ (dcSwp_u_mono hp hf h))
  have h3 := dcSwp_mul_split p (placeU p f i) hp.one_lt.le
  rw [placeU_succ hp hf, h3]
  generalize (p - 1) * placeU p f i = a at *
  unfold placeC at h1
  by_cases hf1 : f = 1
  · subst hf1
    simp only [↓reduceIte] at h1
    rw [ite_eq_left_iff.mpr (fun h => absurd (one_dvd _) h)]
    omega
  · rw [if_neg hf1] at h1
    have := dcSwp_ite_le f i
    omega

private theorem dcSwp_tele_le {p e f : ℕ} (hp : p.Prime) (hf : 0 < f) (i : ℕ) :
    ∀ d, i + d ≤ placeJ p e f → placeU p f (i + d) ≤ placeU p f i + e * d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := dcSwp_step_le (e := e) hp hf (show i + d < placeJ p e f by omega)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    omega

private theorem dcSwp_tele_ge {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hf : 0 < f) :
    ∀ d, placeU p f (placeJ p e f) + e * d ≤ placeU p f (placeJ p e f + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 := dcSwp_step_ge hp he hf (Nat.le_add_right (placeJ p e f) d)
    rw [Nat.mul_succ, show placeJ p e f + (d + 1) = placeJ p e f + d + 1 from rfl]
    omega

end DcSwpParamHelpers3

/-- Paper: Complete §III.4.5.5.2, p. 354. The bound `s ≤ e J`, so that `Δ_v ≥ 0`. -/
theorem placeS_le {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hf : 0 < f) :
    placeS p e f ≤ e * placeJ p e f := by
  have := dcSwp_tele_le (e := e) hp hf 0 (placeJ p e f) (by omega)
  rw [zero_add, placeU_zero hp hf, zero_add] at this
  exact this

/-- Paper: Complete §III.4.5.5.2, p. 354. If `e f > 1` then `Δ_v > 0`. -/
theorem placeDelta_pos {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hf : 0 < f) (h : 1 < e * f) :
    0 < placeDelta p e f := by
  unfold placeDelta
  have hJ : placeJ p e f ≠ 0 := by
    intro h0
    have h1 := placeJ_spec hp hf e
    rw [h0, placeU_zero hp hf, mul_zero] at h1
    unfold placeC at h1
    by_cases hf1 : f = 1
    · subst hf1; simp only [↓reduceIte] at h1; omega
    · rw [if_neg hf1] at h1; omega
  obtain ⟨J', hJ'⟩ : ∃ J', placeJ p e f = J' + 1 := ⟨placeJ p e f - 1, by omega⟩
  have hs : placeS p e f < e * placeJ p e f := by
    rw [placeS, hJ']
    by_cases hf1 : f = 1
    · subst hf1
      have h1 := dcSwp_lt_J (p := p) (e := e) (f := 1) (i := J') (by omega)
      have h3 := dcSwp_mul_split p (placeU p 1 J') hp.one_lt.le
      have h4 := dcSwp_tele_le (e := e) hp hf 0 J' (by omega)
      rw [zero_add, placeU_zero hp hf, zero_add] at h4
      rw [placeU_succ hp hf, h3, Nat.mul_succ]
      unfold placeC at h1
      simp only [↓reduceIte] at h1
      rw [ite_eq_left_iff.mpr (fun h => absurd (one_dvd _) h)]
      generalize (p - 1) * placeU p 1 J' = a at *
      omega
    · have h4 := dcSwp_tele_le (e := e) hp hf 1 J' (by omega)
      have hu1 : placeU p f 1 = 0 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, placeU_succ hp hf, placeU_zero hp hf, mul_zero,
          zero_add, if_neg]
        intro hd
        exact hf1 (Nat.dvd_one.mp (by simpa using hd))
      rw [hu1, zero_add, add_comm 1 J'] at h4
      rw [Nat.mul_succ]
      have : 0 < e := he
      omega
  omega


/-- Paper: Complete §III.4.5.3.1, p. 351. The inequality `N ≤ s + e` used for the second
comparison of Theorem III.4.5.3.1. -/
theorem placeN_le (p e f : ℕ) : placeN p e f ≤ placeS p e f + e := by
  rw [placeN, placeC]
  split_ifs <;> omega

/-- Paper: Complete §III.4.5.3.2, p. 351. First row of the table: local degree one. -/
theorem placeParameters_one_one {p : ℕ} (hp : p.Prime) :
    (placeJ p 1 1, placeS p 1 1, placeN p 1 1, placeDelta p 1 1) = (0, 0, 0, 0) := by
  have hJ : placeJ p 1 1 = 0 :=
    dcSwp_placeJ_eq (by simp [placeC]) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hS : placeS p 1 1 = 0 := by rw [placeS, hJ, placeU_zero hp one_pos]
  have hN : placeN p 1 1 = 0 := by rw [placeN, hS]; simp [placeC]
  have hD : placeDelta p 1 1 = 0 := by rw [placeDelta, hJ, hS]
  rw [hJ, hS, hN, hD]

/-- Paper: Complete Example III.4.5.5.3, p. 355 (parameters), and the second row of the table on
p. 351. For `e = 1` and `f > 1` we have `J = f`, `s = N = 1` and `Δ_v = f - 1`. -/
theorem placeParameters_unramified {p f : ℕ} (hp : p.Prime) (hf : 1 < f) :
    (placeJ p 1 f, placeS p 1 f, placeN p 1 f, placeDelta p 1 f) = (f, 1, 1, f - 1) := by
  have hf0 : 0 < f := by omega
  have hc : placeC 1 f = 1 := by simp [placeC]; omega
  have hp2 := hp.two_le
  have hlt : ∀ j < f, placeU p f j = 0 := by
    intro j
    induction j with
    | zero => intro _; exact placeU_zero hp hf0
    | succ j ih =>
      intro hj
      rw [placeU_succ hp hf0, ih (by omega), mul_zero, zero_add, if_neg]
      intro hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have huf : placeU p f f = 1 := by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [placeU_succ hp hf0, hlt g (by omega), mul_zero, zero_add, ite_eq_left_iff.mpr
      (fun h => absurd (dvd_refl _) h)]
  have hJ : placeJ p 1 f = f := by
    refine dcSwp_placeJ_eq ?_ ?_
    · rw [hc, huf]; omega
    · intro i hi
      rw [hc, hlt i hi]; omega
  have hS : placeS p 1 f = 1 := by rw [placeS, hJ, huf]
  have hN : placeN p 1 f = 1 := by rw [placeN, hS, hc]; rfl
  have hD : placeDelta p 1 f = f - 1 := by rw [placeDelta, hJ, hS, one_mul]
  rw [hJ, hS, hN, hD]

/-- Paper: Complete Example III.4.5.5.4, p. 355 (parameters), and the third row of the table on
p. 351. For `e = 2` and `f = 1` we have `J = s = N = Δ_v = 1`, also if `p = 2`. -/
theorem placeParameters_quadratic {p : ℕ} (hp : p.Prime) :
    (placeJ p 2 1, placeS p 2 1, placeN p 2 1, placeDelta p 2 1) = (1, 1, 1, 1) := by
  have hp2 := hp.two_le
  have hc : placeC 2 1 = 1 := by simp [placeC]
  have hu1 : placeU p 1 1 = 1 := by
    have h := placeU_succ hp (one_pos : 0 < 1) 0
    rw [placeU_zero hp one_pos] at h
    simpa using h
  have hJ : placeJ p 2 1 = 1 := by
    refine dcSwp_placeJ_eq ?_ ?_
    · rw [hc, hu1]; omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      rw [hc, placeU_zero hp one_pos]; omega
  have hS : placeS p 2 1 = 1 := by rw [placeS, hJ, hu1]
  have hN : placeN p 2 1 = 1 := by rw [placeN, hS, hc]; rfl
  have hD : placeDelta p 2 1 = 1 := by rw [placeDelta, hJ, hS]
  rw [hJ, hS, hN, hD]

/-- Paper: Complete §III.4.5.3.2, p. 351. Fourth row of the table: `f = 1` and `3 ≤ e ≤ p`. -/
theorem placeParameters_small_ramification {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) (hep : e ≤ p) :
    (placeJ p e 1, placeS p e 1, placeN p e 1) = (1, 1, e - 1) := by
  have hp2 := hp.two_le
  have hc : placeC e 1 = e - 1 := by simp [placeC]
  have hu1 : placeU p 1 1 = 1 := by
    have h := placeU_succ hp (one_pos : 0 < 1) 0
    rw [placeU_zero hp one_pos] at h
    simpa using h
  have hJ : placeJ p e 1 = 1 := by
    refine dcSwp_placeJ_eq ?_ ?_
    · rw [hc, hu1]; omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      rw [hc, placeU_zero hp one_pos]; omega
  have hS : placeS p e 1 = 1 := by rw [placeS, hJ, hu1]
  have hN : placeN p e 1 = e - 1 := by rw [placeN, hS, hc]; omega
  rw [hJ, hS, hN]

/-! ### The minimal order `a_t` in polynomial weight `p^t` (Proposition III.4.5.5.2) -/

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.8), p. 355. The minimal order
`a_t = min_{1 ≤ k ≤ p^t} (e·v_p(C(p^t, k)) + w_Q(k))` of the coefficients of the boundary
`Δ_{p^t} = (x + Z)^{p^t} - x^{p^t}` in the normalized basis of the divided diagonal in
polynomial weight `p^t`; the integral one-cocycles in that weight are generated by
`Δ_{p^t} / ϖ^{a_t}`. -/
def placeA (p e f t : ℕ) : ℕ :=
  sInf {n | ∃ k, 1 ≤ k ∧ k ≤ p ^ t ∧
    n = e * (Nat.choose (p ^ t) k).factorization p + qFactorialVal (p ^ f) k}

/-- Characterizing equation for `placeA`. -/
theorem placeA_def (p e f t : ℕ) :
    placeA p e f t =
      sInf {n | ∃ k, 1 ≤ k ∧ k ≤ p ^ t ∧
        n = e * (Nat.choose (p ^ t) k).factorization p + qFactorialVal (p ^ f) k} := by rfl

/-- Paper: Complete Proposition III.4.5.5.2, p. 355. For `1 ≤ k ≤ p^t` one has
`v_p(C(p^t, k)) = t - v_p(k)`, since `C(p^t - 1, k - 1)` is a `p`-adic unit (expand
`(1 + T)^{p^t - 1}` modulo `p`). -/
theorem factorization_choose_pow {p : ℕ} (hp : p.Prime) {t k : ℕ} (hk : 1 ≤ k)
    (hkt : k ≤ p ^ t) :
    (Nat.choose (p ^ t) k).factorization p = t - k.factorization p :=
  Nat.factorization_choose_prime_pow hp hkt (by omega)

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.8), p. 355. Among the `k` with
`v_p(k) = j` the least value of `w_Q(k)` is attained at `k = p^j`, so that
`a_t = min_{0 ≤ j ≤ t} (e (t - j) + u_j)`. -/
theorem placeA_eq_inf_u {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hf : 0 < f) (t : ℕ) :
    placeA p e f t = sInf {n | ∃ j ≤ t, n = e * (t - j) + placeU p f j} := by
  have hne2 : {n | ∃ j ≤ t, n = e * (t - j) + placeU p f j}.Nonempty :=
    ⟨_, 0, Nat.zero_le _, rfl⟩
  have hne1 : {n | ∃ k, 1 ≤ k ∧ k ≤ p ^ t ∧
      n = e * (Nat.choose (p ^ t) k).factorization p + qFactorialVal (p ^ f) k}.Nonempty :=
    ⟨_, 1, le_refl 1, Nat.one_le_pow _ _ hp.pos, rfl⟩
  rw [placeA]
  apply le_antisymm
  · obtain ⟨j, hj, hn⟩ := Nat.sInf_mem hne2
    rw [hn]
    refine Nat.sInf_le ⟨p ^ j, Nat.one_le_pow _ _ hp.pos, Nat.pow_le_pow_right hp.pos hj, ?_⟩
    rw [factorization_choose_pow hp (Nat.one_le_pow _ _ hp.pos)
      (Nat.pow_le_pow_right hp.pos hj), Nat.Prime.factorization_pow hp]
    simp only [Finsupp.single_eq_same, placeU]
  · obtain ⟨k, hk1, hkt, hn⟩ := Nat.sInf_mem hne1
    have hk0 : k ≠ 0 := by omega
    have hsum := Nat.factorization_choose_prime_pow_add_factorization hp hkt hk0
    have hdvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
    have hle : p ^ (k.factorization p) ≤ k := Nat.le_of_dvd (by omega) hdvd
    refine le_trans (Nat.sInf_le ⟨k.factorization p, by omega, rfl⟩) ?_
    rw [hn, factorization_choose_pow hp hk1 hkt]
    have := dcSwp_qFactorialVal_mono (Q := p ^ f) hle
    unfold placeU
    omega

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.9), p. 355. Since `u_{j+1} - u_j` is at
most `e` for `j < J` and at least `e` for `j ≥ J`, the minimum is attained at `j = J`:
`a_t = e(t - J) + s = e t - Δ_v` for every `t ≥ J`. This is the first length of
(III.4.5.5.6): the first cohomology of the completed ramified crystalline diagonal in polynomial
weight `p^t` is `V/ϖ^{e t - Δ_v}`, against `V/ϖ^{e t}` for the ordinary de Rham complex. -/
theorem placeA_eq {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hf : 0 < f) {t : ℕ}
    (ht : placeJ p e f ≤ t) :
    placeA p e f t = e * t - placeDelta p e f := by
  rw [placeA_eq_inf_u hp he hf]
  have hs := placeS_le hp he hf
  have hmul : e * t = e * (t - placeJ p e f) + e * placeJ p e f := by
    rw [← mul_add]; congr 1; omega
  have hmin : sInf {n | ∃ j ≤ t, n = e * (t - j) + placeU p f j} =
      e * (t - placeJ p e f) + placeS p e f := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨placeJ p e f, ht, rfl⟩
    · obtain ⟨j, hj, hn⟩ := Nat.sInf_mem
        (s := {n | ∃ j ≤ t, n = e * (t - j) + placeU p f j}) ⟨_, 0, Nat.zero_le _, rfl⟩
      rw [hn]
      rcases le_total j (placeJ p e f) with hjJ | hJj
      · have h1 := dcSwp_tele_le (e := e) hp hf j (placeJ p e f - j) (by omega)
        rw [show j + (placeJ p e f - j) = placeJ p e f by omega] at h1
        have h2 : e * (t - j) = e * (t - placeJ p e f) + e * (placeJ p e f - j) := by
          rw [← mul_add]; congr 1; omega
        rw [placeS, h2]
        omega
      · have h1 := dcSwp_tele_ge hp he hf (j - placeJ p e f)
        rw [show placeJ p e f + (j - placeJ p e f) = j by omega] at h1
        have h2 : e * (t - placeJ p e f) = e * (t - j) + e * (j - placeJ p e f) := by
          rw [← mul_add]; congr 1; omega
        rw [placeS, h2]
        omega
  rw [hmin, placeDelta]
  omega

/-- Paper: Complete §III.4.5.5.3, last paragraph, p. 355. On a cyclic cohomology group of length
`a` the décalage by `ϖ^b` leaves length `max(a - b, 0)` (Lemma 6.4 of Bhatt--Morrow--Scholze), so
with the exponents `N` and `N + Δ_v` of Theorem III.4.5.5.1 the two lengths `a_t = e t - Δ_v` and
`e t` of (III.4.5.5.6) both become `max(e t - Δ_v - N, 0)`. For large `t` the two lengths before
décalage still differ by `Δ_v`, which is why no fixed exponent can serve on both sides. -/
theorem placeA_sub_placeN {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hf : 0 < f) {t : ℕ}
    (ht : placeJ p e f ≤ t) :
    placeA p e f t - placeN p e f = e * t - (placeN p e f + placeDelta p e f) := by
  rw [placeA_eq hp he hf ht]
  omega

/-! ### The induced map on `H¹` in weight `p^t` (Proposition III.4.5.5.2) -/

section WeightComparison

variable {V : Type} [CommRing V]

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.6), p. 355. The induced
`H¹` map of weight `p^t`: a `V`-linear map `ε : U → W` between two modules is the map
`V/ϖ^a → V/ϖ^{a+d}` given, in suitable generators (isomorphisms `i`, `j`), by multiplication by
`u ϖ^d` with `u ∈ Vˣ`. For Proposition III.4.5.5.2 `U` is the weight-`p^t` part of `H¹` of the
completed ramified diagonal, `W` that of the de Rham complex, `ε` the restriction of the completed
`ε`, `a = a_t` (`placeA`) and `d = Δ_v`, so that the target exponent is `a + d = e t`.

Explicitly, in quotient coordinates: for all `x : U` and `r : V` with `i x = [r]`,
`j (ε x) = [u ϖ^d r]`. A statement about the lengths alone (`placeA_eq`) is unchanged if `ε` were
zero; this predicate is not. -/
def weightComparison {U W : Type} [AddCommGroup U] [Module V U] [AddCommGroup W] [Module V W]
    (ϖ : V) (a d : ℕ) (ε : U →ₗ[V] W) : Prop :=
  ∃ (i : U ≃ₗ[V] (V ⧸ Ideal.span {ϖ ^ a})) (j : W ≃ₗ[V] (V ⧸ Ideal.span {ϖ ^ (a + d)}))
    (u : Vˣ), ∀ (x : U) (r : V), i x = Ideal.Quotient.mk _ r →
      j (ε x) = Ideal.Quotient.mk _ ((u : V) * ϖ ^ d * r)

/-- Characterizing equation for `weightComparison`. -/
theorem weightComparison_def {U W : Type} [AddCommGroup U] [Module V U] [AddCommGroup W]
    [Module V W] (ϖ : V) (a d : ℕ) (ε : U →ₗ[V] W) :
    weightComparison ϖ a d ε ↔
      ∃ (i : U ≃ₗ[V] (V ⧸ Ideal.span {ϖ ^ a})) (j : W ≃ₗ[V] (V ⧸ Ideal.span {ϖ ^ (a + d)}))
        (u : Vˣ), ∀ (x : U) (r : V), i x = Ideal.Quotient.mk _ r →
          j (ε x) = Ideal.Quotient.mk _ ((u : V) * ϖ ^ d * r) := by
  rfl

/-- The model map `V/ϖ^a → V/ϖ^{a+d}`, `[r] ↦ [ϖ^d r]`. -/
@[expose] def weightModelMap (ϖ : V) (a d : ℕ) :
    (V ⧸ Ideal.span {ϖ ^ a}) →ₗ[V] (V ⧸ Ideal.span {ϖ ^ (a + d)}) :=
  Submodule.mapQ _ _ (LinearMap.lsmul V V (ϖ ^ d)) (by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, Ideal.mem_span_singleton] at *
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, by ring⟩)

/-- Characterizing equation for `weightModelMap`. -/
theorem weightModelMap_mk (ϖ : V) (a d : ℕ) (r : V) :
    weightModelMap ϖ a d (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (ϖ ^ d * r) := by
  rfl

/-- `weightComparison` is satisfiable, and by a nonzero map: the model map
`[r] ↦ [ϖ^d r]` satisfies it (with `u = 1`). -/
theorem weightComparison_model (ϖ : V) (a d : ℕ) :
    weightComparison ϖ a d (weightModelMap ϖ a d) := by
  refine ⟨LinearEquiv.refl V _, LinearEquiv.refl V _, 1, fun x r hx => ?_⟩
  subst hx
  simp only [LinearEquiv.refl_apply, Units.val_one, one_mul]
  exact weightModelMap_mk ϖ a d r

end WeightComparison

/-! #### The normalized line calculation of Proposition III.4.5.5.2 -/

section LineWeight

variable {V : Type} [CommRing V]

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.7)–(III.4.5.5.9), p. 355, using
(III.4.5.4.4)–(III.4.5.4.5), pp. 352–353. The first cohomology in polynomial weight `n = p^t` of the
affine line, computed in the normalized basis with the denominators cleared: in degree one the basis
is `x^{n-k} Z^k / ϖ^{w_Q(k)}`, `1 ≤ k ≤ n`, the boundary of `x^n` is
`Δ_n = ∑_k C(n,k) ϖ^{w_Q(k)} · (x^{n-k} Z^k/ϖ^{w_Q(k)})` (`δ`), a coefficient family `z` is a
**normalized cycle** when it satisfies the cocycle equation `u(x_0,x_2) = u(x_0,x_1) + u(x_1,x_2)`
in these coordinates (`cyc`), and the integral cycles form the free module generated by `z`, with
`ϖ^{a_t} z = Δ_n` (`a_t = placeA`), whose coefficient of `Z` is `u ϖ^{Δ_v}` (`placeDelta`) for a unit
`u`, `a_t + Δ_v = e t`, and `(n) = (ϖ^{a_t + Δ_v})` (`n = p^t` has `ϖ`-valuation `e t`). -/
def lineWeight (π : V) (p e f t : ℕ) : Prop :=
  let n := p ^ t
  let w := qFactorialVal (p ^ f)
  let a := placeA p e f t
  let d := placeDelta p e f
  let δ : ℕ → V := fun k ↦ if 1 ≤ k ∧ k ≤ n then (n.choose k : V) * π ^ (w k) else 0
  let cyc := fun z : ℕ → V ↦
    (∀ k, ¬ (1 ≤ k ∧ k ≤ n) → z k = 0) ∧
    ∀ i j, 0 < i → 0 < j → i + j ≤ n →
      z j * ((n - j).choose i : V) * π ^ (w (i + j)) =
      z (i + j) * ((i + j).choose i : V) * π ^ (w j)
  ∃ (z : ℕ → V) (u : Vˣ), π ^ a • z = δ ∧
    (∀ y, cyc y ↔ ∃! r : V, r • z = y) ∧
    z 1 = (u : V) * π ^ d ∧ a + d = e * t ∧
    Ideal.span {(n : V)} = Ideal.span {π ^ (a + d)}

/-- Characterizing equation for `lineWeight`. -/
theorem lineWeight_def (π : V) (p e f t : ℕ) :
    lineWeight π p e f t ↔
      ∃ (z : ℕ → V) (u : Vˣ),
        π ^ placeA p e f t • z =
          (fun k ↦ if 1 ≤ k ∧ k ≤ p ^ t then ((p ^ t).choose k : V) * π ^ (qFactorialVal (p ^ f) k)
            else 0) ∧
        (∀ y : ℕ → V,
          ((∀ k, ¬ (1 ≤ k ∧ k ≤ p ^ t) → y k = 0) ∧
            ∀ i j, 0 < i → 0 < j → i + j ≤ p ^ t →
              y j * (((p ^ t) - j).choose i : V) * π ^ (qFactorialVal (p ^ f) (i + j)) =
              y (i + j) * ((i + j).choose i : V) * π ^ (qFactorialVal (p ^ f) j)) ↔
            ∃! r : V, r • z = y) ∧
        z 1 = (u : V) * π ^ placeDelta p e f ∧ placeA p e f t + placeDelta p e f = e * t ∧
        Ideal.span {((p ^ t : ℕ) : V)} = Ideal.span {π ^ (placeA p e f t + placeDelta p e f)} := by
  rfl

/-- Joint non-vacuity and non-triviality witness for the weight comparison: the model map
`[r] ↦ [ϖ^d r]` from `V/ϖ^a` to `V/ϖ^{a+d}` (`ϖ = 2`, `a = d = 1` over `ℤ`) satisfies
`weightComparison` and is **nonzero**: the generator `1 ∈ ℤ/2` goes to `2 ∈ ℤ/4`, which is not zero. -/
theorem weightWitness :
    weightComparison (2 : ℤ) 1 1 (weightModelMap 2 1 1) ∧
      weightModelMap (2 : ℤ) 1 1 ≠ 0 := by
  refine ⟨weightComparison_model _ _ _, fun h => ?_⟩
  have h' := LinearMap.congr_fun h (Ideal.Quotient.mk _ 1)
  rw [weightModelMap_mk, LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at h'
  norm_num at h'

/-- Paper: Complete Example III.4.5.5.3, p. 355. The arithmetic of `lineWeight` at weight `9` with
the parameters of an inert prime `3` (`p = 3`, `e = 1`, `f = 2`, `t = 2`), stated over `ℤ` with
`π = 3`; the joint witness at an actual place is `inertLineWitness`. The two lengths
are `a_t = 1` and `a_t + Δ_v = 2`, the generator `z` has `z 1 = 3 ≠ 0`. -/
theorem lineWeight_inert_weight_nine :
    lineWeight (3 : ℤ) 3 1 2 2 ∧ placeA 3 1 2 2 = 1 ∧ placeDelta 3 1 2 = 1 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hP := placeParameters_unramified hp (f := 2) (by norm_num)
  simp only [Prod.mk.injEq] at hP
  obtain ⟨hJ, hS, hN, hD⟩ := hP
  have hD' : placeDelta 3 1 2 = 1 := by rw [hD]
  have hA : placeA 3 1 2 2 = 1 := by
    rw [placeA_eq hp one_pos two_pos (t := 2) (by rw [hJ]), hD']
    norm_num
  refine ⟨?_, hA, hD'⟩
  rw [lineWeight_def, hA, hD']
  have hz : ∀ k, ¬ (1 ≤ k ∧ k ≤ 9) →
      ([0,3,12,28,42,42,28,12,3,1] : List ℤ).getD k 0 = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; rfl
    · rw [List.getD_eq_default]; simp; omega
  refine ⟨fun k => ([0,3,12,28,42,42,28,12,3,1] : List ℤ).getD k 0, 1, ?_, ?_, ?_, ?_, ?_⟩
  · funext k
    by_cases hk : k ≤ 9
    · interval_cases k <;> decide
    · have h1 : ¬ (1 ≤ k ∧ k ≤ 3 ^ 2) := by omega
      simp only [h1, ite_false, Pi.smul_apply, smul_eq_mul]
      have : ([0,3,12,28,42,42,28,12,3,1] : List ℤ).getD k 0 = 0 := by
        rw [List.getD_eq_default]; simp; omega
      rw [this, mul_zero]
  · intro y
    constructor
    · rintro ⟨hsupp, hcyc⟩
      have h2 := hcyc 1 1 (by norm_num) (by norm_num) (by norm_num)
      have h3 := hcyc 2 1 (by norm_num) (by norm_num) (by norm_num)
      have h4 := hcyc 3 1 (by norm_num) (by norm_num) (by norm_num)
      have h5 := hcyc 4 1 (by norm_num) (by norm_num) (by norm_num)
      have h6 := hcyc 5 1 (by norm_num) (by norm_num) (by norm_num)
      have h7 := hcyc 6 1 (by norm_num) (by norm_num) (by norm_num)
      have h8 := hcyc 7 1 (by norm_num) (by norm_num) (by norm_num)
      have h9 := hcyc 8 1 (by norm_num) (by norm_num) (by norm_num)
      norm_num [qFactorialVal, Finset.sum_Icc_succ_top, Nat.choose] at h2 h3 h4 h5 h6 h7 h8 h9
      refine ⟨y 9, ?_, ?_⟩
      · funext k
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hk : 1 ≤ k ∧ k ≤ 9
        · obtain ⟨hk1, hk2⟩ := hk
          interval_cases k <;> simp <;> omega
        · rw [hz k hk, mul_zero]
          exact (hsupp k (by simpa using hk)).symm
      · intro r hr
        have := congrFun hr 9
        simp at this
        omega
    · rintro ⟨r, hr, -⟩
      subst hr
      refine ⟨fun k hk => ?_, fun i j hi hj hij => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [hz k (by simpa using hk), mul_zero]
      · have hij' : i + j ≤ 9 := by simpa using hij
        simp only [Pi.smul_apply, smul_eq_mul]
        have hi9 : i ≤ 8 := by omega
        have hj9 : j ≤ 8 := by omega
        interval_cases i <;> interval_cases j <;> first | omega | (norm_num [qFactorialVal, Finset.sum_Icc_succ_top, Nat.choose] <;> ring)
  · simp
  · rfl
  · norm_num

end LineWeight

end Masullo.ADIII
