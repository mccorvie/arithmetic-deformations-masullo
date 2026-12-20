module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.Defs
public import Masullo.Foundations.Algebra.RegularSeq
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Flat.TorsionFree

/-! Complete, Part II, Chapter 1.

Theorem II.1.4.3.2, pp. 150–151. The uniform jet-clearing bound on the Adams algebra over a
base that need not be `I`-complete: the integer `c_r` of (II.1.4.3.4) clears the denominators of
`τ_r(F)` at every presentation, and `(2r-2)!` does so when `φ_p(I)A = I J_p` at every prime.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v w
variable {A : Type u} [CommRing A] {G : Prism A}

section Arithmetic

private theorem p28ii143_integral_of_local_multiples {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : L)
    (hx : ∀ p : Nat.Primes, ∃ u : ℕ, ¬ p.val ∣ u ∧ u • x ∈ Set.range f) :
    x ∈ Set.range f := by
  let I : Ideal ℤ := f.range.toAddSubgroup.toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ L x)
  let d := Submodule.IsPrincipal.generator I
  have hd : Ideal.span {d} = I := Ideal.span_singleton_generator I
  have hu : d.natAbs = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨u, hu, hux⟩ := hx ⟨p, hp⟩
    have hI : (u : ℤ) ∈ I := by
      change (u : ℤ) • x ∈ Set.range f
      simpa only [natCast_zsmul] using hux
    have hdu : d ∣ (u : ℤ) := Ideal.mem_span_singleton.mp (hd.symm ▸ hI)
    exact hu (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hpd).trans hdu))
  have ht := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I)
    (Int.isUnit_iff_natAbs_eq.mpr hu)
  have h1 : (1 : ℤ) ∈ I := ht ▸ Submodule.mem_top
  change (1 : ℤ) • x ∈ Set.range f at h1
  rwa [one_smul] at h1

private theorem p28ii143_prime_mul_factorial_pow_dvd (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    p * m.factorial ^ p ∣ (p * m).factorial := by
  have hind (k : ℕ) : (m - 1).factorial * m.factorial ^ k ∣ (m - 1 + k * m).factorial := by
    induction k with
    | zero => simp only [pow_zero, mul_one, zero_mul, add_zero, dvd_refl]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.add_mul, one_mul, ← add_assoc]
      exact (Nat.mul_dvd_mul_right ih m.factorial).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h1 := Nat.mul_dvd_mul_left (p * m) (hind (p - 1))
  have hpm : p * m - 1 = m - 1 + (p - 1) * m := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_mul]
    omega
  have hLHS : p * m * ((m - 1).factorial * m.factorial ^ (p - 1)) = p * m.factorial ^ p := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.succ_sub_one, mul_assoc p'.succ m, ← mul_assoc m, Nat.mul_factorial_pred hm.ne',
      pow_succ']
  have hRHS : p * m * (m - 1 + (p - 1) * m).factorial = (p * m).factorial := by
    rw [← hpm, Nat.mul_factorial_pred (Nat.mul_pos hp hm).ne']
  rwa [hLHS, hRHS] at h1

private theorem p28ii143_padicValNat_mul_of_not_dvd {p a b : ℕ} (hp : p.Prime)
    (ha : ¬ p ∣ a) (hb : b ≠ 0) : padicValNat p (a * b) = padicValNat p b := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero _)
  have hcop : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr ha
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  apply le_antisymm
  · rw [← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hb]
    have hd : p ^ multiplicity p (a * b) ∣ a * b :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.mul_ne_zero ha0 hb)).mpr le_rfl
    exact (hcop.pow_left _).dvd_of_dvd_mul_left hd
  · rw [← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.mul_ne_zero ha0 hb)]
    have hd : p ^ multiplicity p b ∣ b :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hb).mpr le_rfl
    exact hd.trans (dvd_mul_left b a)

private theorem p28ii143_padicValNat_factorial_le_pred {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    padicValNat p m.factorial ≤ m - 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let q := m / p
    let rem := m % p
    have hm_eq : p * q + rem = m := Nat.div_add_mod m p
    have hrem : rem < p := Nat.mod_lt m hp.pos
    have hadd : ∀ t : ℕ, t < p → padicValNat p (p * q + t).factorial = padicValNat p (p * q).factorial := by
      intro t ht
      induction t with
      | zero => rw [add_zero]
      | succ t iht =>
        have hnot : ¬ p ∣ (p * q + t + 1) := by
          intro hdiv
          have h1 : p ∣ t + 1 := (Nat.dvd_add_right (dvd_mul_right p q)).mp
            (by simpa only [add_assoc] using hdiv)
          exact Nat.not_le_of_gt ht (Nat.le_of_dvd (Nat.succ_pos t) h1)
        have hfac : (p * q + (t + 1)).factorial = (p * q + t + 1) * (p * q + t).factorial := by
          rw [← add_assoc, Nat.factorial_succ]
        rw [hfac, p28ii143_padicValNat_mul_of_not_dvd hp hnot (Nat.factorial_ne_zero _),
          iht (Nat.lt_of_succ_lt ht)]
    rw [← hm_eq, hadd rem hrem, Masullo.padicValNat_factorial_prime_mul hp q]
    by_cases hq : q = 0
    · rw [hq]
      have h0 : padicValNat p (Nat.factorial 0) = 0 := by
        rw [Nat.factorial_zero, Nat.padicValNat_def]
        exact Nat.eq_zero_of_le_zero (by
          by_contra hpos
          have h1 : 1 ≤ multiplicity p 1 := by omega
          have hd : p ^ 1 ∣ 1 := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one one_ne_zero).mpr h1
          rw [pow_one] at hd
          exact hp.ne_one (Nat.eq_one_of_dvd_one hd))
      rw [h0]
      omega
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
      have hp2 : 2 ≤ p := hp.two_le
      have h2q : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
      have hq_lt : q < m := by omega
      have hih := ih q hq_lt hq_pos
      omega

private def p28ii143_localOrderTerms {P T : Type*} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T) : Set T :=
  {t | ∃ j k u : ℕ, ¬ p.val ∣ u ∧ ∃ b ∈ K ^ (j + e * k),
    (u * (j.factorial * p.val ^ k * k.factorial)) • t = toT b}

private theorem p28ii143_localOrderTerms_mem_of_ringHom {P T : Type*} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T) (b : P) :
    toT b ∈ p28ii143_localOrderTerms K p e toT :=
  ⟨0, 0, 1, p.property.not_dvd_one, b,
    by rw [mul_zero, add_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top,
    by rw [Nat.factorial_zero, pow_zero, mul_one, mul_one, mul_one, one_smul]⟩

private theorem p28ii143_localOrderTerms_mul {P T : Type*} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ p28ii143_localOrderTerms K p e toT)
    (ht₂ : t₂ ∈ p28ii143_localOrderTerms K p e toT) :
    t₁ * t₂ ∈ p28ii143_localOrderTerms K p e toT := by
  obtain ⟨j₁, k₁, u₁, hu₁, b₁, hb₁, h1⟩ := ht₁
  obtain ⟨j₂, k₂, u₂, hu₂, b₂, hb₂, h2⟩ := ht₂
  refine ⟨j₁ + j₂, k₁ + k₂, u₁ * u₂,
    fun hd => (p.property.dvd_mul.mp hd).elim hu₁ hu₂,
    (((j₁ + j₂).choose j₁ * (k₁ + k₂).choose k₁ : ℕ) : P) * (b₁ * b₂), ?_, ?_⟩
  · apply Ideal.mul_mem_left
    have hexp : (j₁ + e * k₁) + (j₂ + e * k₂) = (j₁ + j₂) + e * (k₁ + k₂) := by ring
    rw [← hexp, pow_add]
    exact Ideal.mul_mem_mul hb₁ hb₂
  · have hj : (j₁ + j₂).choose j₁ * j₁.factorial * j₂.factorial = (j₁ + j₂).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j₁ j₂)
    have hk : (k₁ + k₂).choose k₁ * k₁.factorial * k₂.factorial = (k₁ + k₂).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k₁ k₂)
    have hden : u₁ * u₂ * ((j₁ + j₂).factorial * p.val ^ (k₁ + k₂) * (k₁ + k₂).factorial) =
        ((j₁ + j₂).choose j₁ * (k₁ + k₂).choose k₁) *
          ((u₁ * (j₁.factorial * p.val ^ k₁ * k₁.factorial)) *
            (u₂ * (j₂.factorial * p.val ^ k₂ * k₂.factorial))) := by
      rw [← hj, ← hk, pow_add]
      ring
    rw [hden, nsmul_eq_mul, map_mul, map_natCast, map_mul,
      ← h1, ← h2, nsmul_eq_mul, nsmul_eq_mul]
    simp only [Nat.cast_mul]
    ring

private theorem p28ii143_localOrderSpan_mul {P T : Type*} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T)
    {t₁ t₂ : T} (h1 : t₁ ∈ Submodule.span ℤ (p28ii143_localOrderTerms K p e toT))
    (h2 : t₂ ∈ Submodule.span ℤ (p28ii143_localOrderTerms K p e toT)) :
    t₁ * t₂ ∈ Submodule.span ℤ (p28ii143_localOrderTerms K p e toT) := by
  let M := Submodule.span ℤ (p28ii143_localOrderTerms K p e toT)
  induction h1 using Submodule.span_induction with
  | mem x₁ hx₁ =>
    induction h2 using Submodule.span_induction with
    | mem x₂ hx₂ => exact Submodule.subset_span (p28ii143_localOrderTerms_mul K p e toT hx₁ hx₂)
    | zero => rw [mul_zero]; exact M.zero_mem
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact M.add_mem hy₁ hy₂
    | smul n y _ hy => rw [mul_smul_comm]; exact M.smul_mem n hy
  | zero => rw [zero_mul]; exact M.zero_mem
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact M.add_mem hx₁ hx₂
  | smul n x _ hx => rw [smul_mul_assoc]; exact M.smul_mem n hx

private theorem p28ii143_delta_divpow_mem {P F : Type*} [CommRing P] [CommRing F] [Algebra P F]
    (p : Nat.Primes) [Fact p.val.Prime] [TauCeti.DeltaRing p.val F]
    (hnat_unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : F))
    (A_sub : Subalgebra P F)
    (hinv_mem : ∀ u : ℕ, ¬ p.val ∣ u → Ring.inverse (u : F) ∈ A_sub)
    (w : F)
    (hφw : Ring.inverse (p.val : F) * TauCeti.DeltaRing.frobenius p.val F w ∈ A_sub)
    (hdivw : ∀ k : ℕ, 0 < k → Ring.inverse (k.factorial : F) * w ^ k ∈ A_sub)
    (m : ℕ) (hm : 0 < m) (y : F) (hy : (m.factorial : F) * y = w ^ m) :
    TauCeti.DeltaRing.delta p.val y ∈ A_sub := by
  let invN (n : ℕ) : F := Ring.inverse (n : F)
  have hinvN (n : ℕ) (hn : n ≠ 0) : (n : F) * invN n = 1 :=
    Ring.mul_inverse_cancel (n : F) (hnat_unit n hn)
  have hp0 : p.val ≠ 0 := p.property.ne_zero
  have hpuF : IsUnit (p.val : F) := hnat_unit p.val hp0
  let φF : F →+* F := TauCeti.DeltaRing.frobenius p.val F
  let δF : F → F := TauCeti.DeltaRing.delta p.val
  have hpow_div_fac : invN m.factorial * (p.val : F) ^ (m - 1) ∈ A_sub := by
    let ev := padicValNat p.val m.factorial
    let u := m.factorial.divMaxPow p.val
    have hu : ¬ p.val ∣ u := Nat.not_dvd_divMaxPow p.property.one_lt (Nat.factorial_ne_zero m)
    have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero _)
    have hfac : u * p.val ^ ev = m.factorial := Nat.divMaxPow_mul_pow_padicValNat p.val m.factorial
    have hle : ev ≤ m - 1 := p28ii143_padicValNat_factorial_le_pred p.property hm
    have heq : invN m.factorial * (p.val : F) ^ (m - 1) =
        invN u * (p.val : F) ^ (m - 1 - ev) := by
      apply (hnat_unit m.factorial (Nat.factorial_ne_zero m)).mul_left_cancel
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul, ← hfac,
        Nat.cast_mul, Nat.cast_pow]
      calc
        (p.val : F) ^ (m - 1)
            = (p.val : F) ^ ev * (p.val : F) ^ (m - 1 - ev) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
        _ = ((u : F) * invN u) * (p.val : F) ^ ev * (p.val : F) ^ (m - 1 - ev) := by
              rw [hinvN u hu0, one_mul]
        _ = (u : F) * (p.val : F) ^ ev * (invN u * (p.val : F) ^ (m - 1 - ev)) := by ring
    rw [heq]
    exact A_sub.mul_mem (hinv_mem u hu) (A_sub.pow_mem (A_sub.natCast_mem _) _)
  have hterm1 : invN p.val * φF y =
      (invN m.factorial * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m := by
    apply (hnat_unit (p.val * m.factorial)
      (Nat.mul_ne_zero hp0 (Nat.factorial_ne_zero m))).mul_left_cancel
    rw [Nat.cast_mul]
    have hL : (p.val : F) * (m.factorial : F) * (invN p.val * φF y) = (φF w) ^ m := by
      calc
        (p.val : F) * (m.factorial : F) * (invN p.val * φF y)
            = ((p.val : F) * invN p.val) * ((m.factorial : F) * φF y) := by ring
        _ = φF ((m.factorial : F) * y) := by
              rw [hinvN p.val hp0, one_mul, map_mul, map_natCast]
        _ = (φF w) ^ m := by rw [hy, map_pow]
    have hR : (p.val : F) * (m.factorial : F) *
        ((invN m.factorial * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m) = (φF w) ^ m := by
      calc
        _ = ((m.factorial : F) * invN m.factorial) *
              ((p.val : F) * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m := by ring
        _ = ((p.val : F) * (invN p.val * φF w)) ^ m := by
              rw [hinvN m.factorial (Nat.factorial_ne_zero m), one_mul, ← pow_succ',
                Nat.sub_add_cancel hm, ← mul_pow]
        _ = (φF w) ^ m := by rw [← mul_assoc, hinvN p.val hp0, one_mul]
    exact hL.trans hR.symm
  obtain ⟨q, hq⟩ := p28ii143_prime_mul_factorial_pow_dvd p.val m p.property.pos hm
  have hterm2 : invN p.val * y ^ p.val =
      (q : F) * (invN (p.val * m).factorial * w ^ (p.val * m)) := by
    apply (hnat_unit (p.val * m.factorial ^ p.val)
      (Nat.mul_ne_zero hp0 (pow_ne_zero _ (Nat.factorial_ne_zero m)))).mul_left_cancel
    rw [Nat.cast_mul, Nat.cast_pow]
    have hL : (p.val : F) * (m.factorial : F) ^ p.val * (invN p.val * y ^ p.val) =
        w ^ (p.val * m) := by
      calc
        _ = ((p.val : F) * invN p.val) * ((m.factorial : F) * y) ^ p.val := by
              rw [mul_pow]; ring
        _ = w ^ (p.val * m) := by rw [hinvN p.val hp0, one_mul, hy, ← pow_mul, mul_comm]
    have hR : (p.val : F) * (m.factorial : F) ^ p.val *
        ((q : F) * (invN (p.val * m).factorial * w ^ (p.val * m))) = w ^ (p.val * m) := by
      have hqF : (p.val : F) * (m.factorial : F) ^ p.val * (q : F) = ((p.val * m).factorial : F) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← hq]
      rw [← mul_assoc, ← mul_assoc, hqF,
        hinvN (p.val * m).factorial (Nat.factorial_ne_zero _), one_mul]
    exact hL.trans hR.symm
  have hδy : δF y = invN p.val * φF y - invN p.val * y ^ p.val := by
    apply hpuF.mul_left_cancel
    have hf : φF y = y ^ p.val + (p.val : F) * δF y := TauCeti.DeltaRing.frobenius_apply y
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hinvN p.val hp0, one_mul, one_mul, hf]
    ring
  change δF y ∈ A_sub
  rw [hδy, hterm1, hterm2]
  exact A_sub.sub_mem (A_sub.mul_mem hpow_div_fac (A_sub.pow_mem hφw m))
    (A_sub.mul_mem (A_sub.natCast_mem q) (hdivw (p.val * m) (Nat.mul_pos p.property.pos hm)))

end Arithmetic

section Base

private theorem p28ii143_torsionFree_quot (N : Normalized G) : IsAddTorsionFree (A ⧸ G.I) := by
  have := N.flat
  have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  exact inferInstanceAs (IsAddTorsionFree (A ⧸ G.I))

private theorem p28ii143_residue_p (N : Normalized G) (p : Nat.Primes) :
    Ideal.Quotient.mk G.I (N.d p.val) = (p.val : A ⧸ G.I) := by
  simpa only [zero_add, pow_one] using N.residue_primePow p 0

private theorem p28ii143_residue_pow (N : Normalized G) (p : Nat.Primes) (a : ℕ) :
    Ideal.Quotient.mk G.I (N.d (p.val ^ (a + 1))) = (p.val : A ⧸ G.I) :=
  N.residue_primePow p a

private theorem p28ii143_base_denom_decomp (N : Normalized G) (p : Nat.Primes) (h : A)
    (hI : G.I = Ideal.span {h}) (e : ℕ) (he : 0 < e)
    (hJe : G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ e) :
    ∃ a₁ b₀ : A, N.d p.val = (p.val : A) * (1 + h * a₁) + h ^ e * b₀ := by
  have hd_mem : N.d p.val ∈ Ideal.span {(p.val : A)} ⊔ Ideal.span {h ^ e} := by
    rw [← Ideal.span_singleton_pow, ← hI]
    exact hJe (N.generates p.val p.property.one_lt ▸ Ideal.subset_span rfl)
  obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hd_mem
  obtain ⟨a₀, ha₀⟩ := Ideal.mem_span_singleton.mp hx₁
  obtain ⟨b₀, hb₀⟩ := Ideal.mem_span_singleton.mp hx₂
  have hhe_I : h ^ e ∈ G.I :=
    Ideal.pow_le_self he.ne' (Ideal.pow_mem_pow (hI ▸ Ideal.subset_span rfl) e)
  have ha₀_mod : Ideal.Quotient.mk G.I a₀ = 1 := by
    have hmk : Ideal.Quotient.mk G.I (N.d p.val) =
        (p.val : A ⧸ G.I) * Ideal.Quotient.mk G.I a₀ := by
      rw [← hsum, ha₀, hb₀, map_add, map_mul, map_mul, map_natCast,
        Ideal.Quotient.eq_zero_iff_mem.mpr hhe_I, zero_mul, add_zero]
    rw [p28ii143_residue_p N p] at hmk
    have hsub0 : p.val • (Ideal.Quotient.mk G.I a₀ - 1) = 0 := by
      rw [smul_sub, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← hmk, sub_self]
    have _ := p28ii143_torsionFree_quot N
    exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right p.property.ne_zero).mp hsub0)
  have ha₀_sub : a₀ - 1 ∈ Ideal.span {h} := by
    rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha₀_mod, map_one, sub_self]
  obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton.mp ha₀_sub
  refine ⟨a₁, b₀, ?_⟩
  have ha₀_eq : a₀ = 1 + h * a₁ := by linear_combination ha₁
  rw [← hsum, ha₀, hb₀, ha₀_eq]

private theorem p28ii143_base_phi_h_decomp (N : Normalized G) (p : Nat.Primes) (h : A)
    (hI : G.I = Ideal.span {h}) :
    ∃ v : A, G.psi p.val p.property.ne_zero h = h * N.d p.val * v := by
  have h1 : G.psi p.val p.property.ne_zero h ∈ Ideal.span {N.d p.val} := by
    rw [N.generates p.val p.property.one_lt]
    exact G.map_I_le p.val p.property.one_lt (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl))
  obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp h1
  have h2 : G.psi p.val p.property.ne_zero h ∈ G.I :=
    N.psi_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl))
  have hw₂_0 : Ideal.Quotient.mk G.I w₂ = 0 := by
    have hmk : p.val • Ideal.Quotient.mk G.I w₂ = 0 := by
      rw [nsmul_eq_mul, ← p28ii143_residue_p N p, ← map_mul, ← hw₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
    have _ := p28ii143_torsionFree_quot N
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp hmk
  have hw₂_I : w₂ ∈ Ideal.span {h} := by
    rw [← hI]; exact Ideal.Quotient.eq_zero_iff_mem.mp hw₂_0
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hw₂_I
  exact ⟨v, by rw [hw₂, hv]; ring⟩

/-- The Adams operation `ψ^p` on the polynomial algebra lifts the Frobenius: `ψ^p b ≡ b^p`
modulo `p`. -/
private theorem p28ii143_polyPsi_dvd {σ : Type w} (p : Nat.Primes) (b : MvPolynomial σ A) :
    ∃ d : MvPolynomial σ A,
      polyPsi G σ p.val p.property.ne_zero b - b ^ p.val = (p.val : MvPolynomial σ A) * d := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨d, hd⟩ := G.lambda.natCast_dvd_adams_sub_pow p.property a
    refine ⟨MvPolynomial.C d, ?_⟩
    rw [← MvPolynomial.algebraMap_eq, polyPsi_C, G.psi_apply, ← map_pow, ← map_sub, hd,
      map_mul, map_natCast, MvPolynomial.algebraMap_eq]
  | add a b ha hb =>
    obtain ⟨da, hda⟩ := ha
    obtain ⟨db, hdb⟩ := hb
    obtain ⟨t, ht⟩ := (Commute.all a b).exists_add_pow_prime_eq p.property
    refine ⟨da + db - a * b * t, ?_⟩
    rw [map_add, ht]
    linear_combination hda + hdb
  | mul_X b i ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨MvPolynomial.X i ^ p.val * d, ?_⟩
    rw [map_mul, polyPsi_X, mul_pow]
    linear_combination (MvPolynomial.X i ^ p.val) * hd

end Base

section OtherPrime

private theorem p28ii143_other_prime (N : Normalized G) (r : ℕ) (p ℓ : Nat.Primes) (hne : p ≠ ℓ)
    (e : ℕ) {σ : Type w} {T : Type*} [CommRing T] (K : Ideal (MvPolynomial σ A))
    (toT : MvPolynomial σ A →+* T)
    (τ : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) →+* T)
    (hτ : ∀ b : MvPolynomial σ A, τ (algebraMap _ _ b) = toT b)
    (hK_I : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    (htoT_kill : ∀ b ∈ K ^ r, toT b = 0)
    (z : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms ℓ))) :
    τ (primeInclude N σ ℓ z) ∈ Submodule.span ℤ (p28ii143_localOrderTerms K p e toT) := by
  have hcong : ∀ s ∈ Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms ℓ),
      ∃ m : ℕ, ((ℓ.val ^ m : ℕ) : MvPolynomial σ A) - s ∈ K := by
    let S_cong : Submonoid (MvPolynomial σ A) :=
      { carrier := {s | ∃ m : ℕ, ((ℓ.val ^ m : ℕ) : MvPolynomial σ A) - s ∈ K}
        one_mem' := ⟨0, by rw [pow_zero, Nat.cast_one, sub_self]; exact K.zero_mem⟩
        mul_mem' := by
          rintro s₁ s₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
          refine ⟨m₁ + m₂, ?_⟩
          have hsplit : ((ℓ.val ^ (m₁ + m₂) : ℕ) : MvPolynomial σ A) - s₁ * s₂ =
              ((ℓ.val ^ m₁ : ℕ) : MvPolynomial σ A) *
                  (((ℓ.val ^ m₂ : ℕ) : MvPolynomial σ A) - s₂) +
                (((ℓ.val ^ m₁ : ℕ) : MvPolynomial σ A) - s₁) * s₂ := by
            rw [pow_add, Nat.cast_mul]; ring
          rw [hsplit]
          exact K.add_mem (K.mul_mem_left _ hm₂) (K.mul_mem_right _ hm₁) }
    have hle : N.primeDenoms ℓ ≤ S_cong.comap (algebraMap A (MvPolynomial σ A)) := by
      refine Submonoid.closure_le.mpr ?_
      rintro _ (rfl | ⟨a, rfl⟩)
      · refine ⟨1, ?_⟩
        rw [pow_one, map_natCast, sub_self]
        exact K.zero_mem
      · refine ⟨1, ?_⟩
        rw [pow_one]
        have hsub : (ℓ.val : A) - N.d (ℓ.val ^ (a + 1)) ∈ G.I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast,
            p28ii143_residue_pow N ℓ a, sub_self]
        have h1 : algebraMap A (MvPolynomial σ A) ((ℓ.val : A) - N.d (ℓ.val ^ (a + 1))) ∈
            G.I.map (algebraMap A (MvPolynomial σ A)) := Ideal.mem_map_of_mem _ hsub
        rw [map_sub, map_natCast] at h1
        exact hK_I h1
    rintro s ⟨s', hs', rfl⟩
    exact hle hs'
  obtain ⟨⟨a', ⟨s, hs⟩⟩, hzs⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms ℓ)) z
  obtain ⟨m, hm⟩ := hcong s hs
  have hkill : toT (((ℓ.val ^ m : ℕ) : MvPolynomial σ A) - s) ^ r = 0 := by
    rw [← map_pow]
    exact htoT_kill _ (Ideal.pow_mem_pow hm r)
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_pow ((ℓ.val ^ m : ℕ) : MvPolynomial σ A)
    (((ℓ.val ^ m : ℕ) : MvPolynomial σ A) - s) r
  rw [sub_sub_cancel] at hv
  have hvT : ((ℓ.val ^ m : ℕ) : T) ^ r = toT s * toT v := by
    have h1 := congrArg toT hv
    rw [map_sub, map_pow, map_natCast, map_pow, hkill, sub_zero, map_mul] at h1
    exact h1
  have hP : ∀ b : MvPolynomial σ A,
      τ (primeInclude N σ ℓ (algebraMap _ _ b)) = toT b := fun b => by
    rw [(primeInclude N σ ℓ).commutes b]
    exact hτ b
  have hinc_eq : τ (primeInclude N σ ℓ z) * toT s = toT a' := by
    have h1 := congrArg (fun w => τ (primeInclude N σ ℓ w)) hzs
    simp only [map_mul] at h1
    rwa [hP s, hP a'] at h1
  have hcop : ¬ p.val ∣ ℓ.val := fun hd =>
    hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property ℓ.property).mp hd))
  apply Submodule.subset_span
  refine ⟨0, 0, (ℓ.val ^ m) ^ r,
    fun hd => hcop (p.property.dvd_of_dvd_pow (p.property.dvd_of_dvd_pow hd)),
    v * a', by rw [mul_zero, add_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, ?_⟩
  rw [Nat.factorial_zero, pow_zero, mul_one, mul_one, mul_one, nsmul_eq_mul, Nat.cast_pow,
    hvT, map_mul, mul_comm (toT s) (toT v), mul_assoc, mul_comm (toT s), hinc_eq]

end OtherPrime

section SamePrime
variable {σ : Type w}
local notation "P" => MvPolynomial σ A

private theorem p28ii143_same_prime (N : Normalized G) (r : ℕ) (p : Nat.Primes)
    (h : A) (hI : G.I = Ideal.span {h}) (e : ℕ) (he : 0 < e)
    (hJe : G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ e)
    {T : Type*} [CommRing T] (K : Ideal P) (toT : P →+* T)
    (τ : Localization (Algebra.algebraMapSubmonoid P N.denoms) →+* T)
    (hτ : ∀ b : P, τ (algebraMap P _ b) = toT b)
    (hK_I : G.I.map (algebraMap A P) ≤ K)
    (htoT_kill : ∀ b ∈ K ^ r, toT b = 0)
    (hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T))
    (z : Localization (Algebra.algebraMapSubmonoid P (N.primeDenoms p)))
    (hz : z ∈ primeFractions N σ p K) :
    τ (primeInclude N σ p z) ∈ Submodule.span ℤ (p28ii143_localOrderTerms K p e toT) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let M_span : Submodule ℤ T := Submodule.span ℤ (p28ii143_localOrderTerms K p e toT)
  let Sp : Submonoid P := Algebra.algebraMapSubmonoid P (N.primeDenoms p)
  let Lp := Localization Sp
  let M_p : Submonoid P := Sp ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom
  have hle_p : Sp ≤ M_p := le_sup_left
  have hMp_right : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ M_p := le_sup_right
  have hclo_le : ∀ a ∈ N.primeDenoms p, algebraMap A P a ∈ M_p :=
    fun a ha => hle_p ⟨a, ha, rfl⟩
  have hMp_le : M_p ≤ Algebra.algebraMapSubmonoid P N.denoms := by
    refine sup_le (algebraMapSubmonoid_le N σ p) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨(n : A), Submonoid.subset_closure
      (Or.inl ⟨n, mem_nonZeroDivisors_iff_ne_zero.mp hn, rfl⟩), map_intCast (algebraMap A P) n⟩
  let F := Localization M_p
  let cP : P →+* F := algebraMap P F
  let ι_p : Lp →+* F :=
    IsLocalization.map (M := Sp) (T := M_p) F (RingHom.id P) hle_p
  let j_p : F →+* Localization (Algebra.algebraMapSubmonoid P N.denoms) :=
    IsLocalization.map (M := M_p) (T := Algebra.algebraMapSubmonoid P N.denoms)
      (Localization (Algebra.algebraMapSubmonoid P N.denoms)) (RingHom.id P) hMp_le
  have hι_P (b : P) : ι_p (algebraMap P Lp b) = cP b :=
    IsLocalization.map_eq (M := Sp) (T := M_p) (g := RingHom.id P) hle_p b
  have hj_P (b : P) : j_p (cP b) =
      algebraMap P (Localization (Algebra.algebraMapSubmonoid P N.denoms)) b :=
    IsLocalization.map_eq (M := M_p) (T := Algebra.algebraMapSubmonoid P N.denoms)
      (g := RingHom.id P) hMp_le b
  have hjι : j_p.comp ι_p = (primeInclude N σ p).toRingHom := by
    apply IsLocalization.ringHom_ext Sp
    apply RingHom.ext
    intro b
    simp only [RingHom.comp_apply]
    rw [hι_P b, hj_P b]
    exact ((primeInclude N σ p).commutes b).symm
  let g : F →+* T := τ.comp j_p
  have hg_cP : ∀ b : P, g (cP b) = toT b := fun b => by
    change τ (j_p (cP b)) = toT b
    rw [hj_P b, hτ b]
  have hg_ι : ∀ w, g (ι_p w) = τ (primeInclude N σ p w) := fun w => by
    change τ ((j_p.comp ι_p) w) = _
    rw [hjι]
    rfl
  have hnat_unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : F) := fun n hn => by
    have hmem : (n : P) ∈ M_p :=
      hMp_right ⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn), Int.cast_natCast n⟩
    simpa only [map_natCast] using IsLocalization.map_units F (⟨(n : P), hmem⟩ : M_p)
  have hp0 : p.val ≠ 0 := p.property.ne_zero
  have hpuF : IsUnit (p.val : F) := hnat_unit p.val hp0
  let g₀ : P →+* F := cP.comp (polyPsi G σ p.val hp0)
  have hunits : ∀ y : M_p, IsUnit (g₀ y.val) := by
    have hle : M_p ≤ (IsUnit.submonoid F).comap g₀ := by
      refine sup_le ?_ ?_
      · rintro _ ⟨a', ha', rfl⟩
        have hA : N.primeDenoms p ≤ (IsUnit.submonoid F).comap (g₀.comp (algebraMap A P)) := by
          refine Submonoid.closure_le.mpr ?_
          rintro _ (rfl | ⟨a, rfl⟩)
          · change IsUnit (g₀ (algebraMap A P (p.val : A)))
            rw [map_natCast (algebraMap A P), map_natCast g₀]
            exact hpuF
          · obtain ⟨c, hc⟩ := psi_denom N p a
            have hmem : algebraMap A P (N.d (p.val ^ (a + 2))) ∈ M_p :=
              hclo_le _ (Submonoid.subset_closure (Or.inr ⟨a + 1, rfl⟩))
            have hu : IsUnit (cP (algebraMap A P (N.d (p.val ^ (a + 2))))) :=
              IsLocalization.map_units F (⟨_, hmem⟩ : M_p)
            refine isUnit_of_dvd_unit ⟨cP (algebraMap A P c), ?_⟩ hu
            change cP (algebraMap A P (N.d (p.val ^ (a + 2)))) =
              g₀ (algebraMap A P (N.d (p.val ^ (a + 1)))) * cP (algebraMap A P c)
            rw [hc, map_mul, map_mul]
            congr 1
            change _ = cP (polyPsi G σ p.val hp0 (algebraMap A P _))
            rw [polyPsi_C]
        exact hA ha'
      · rintro _ ⟨n, hn, rfl⟩
        have hmem : (Int.castRingHom P).toMonoidHom n ∈ M_p := hMp_right ⟨n, hn, rfl⟩
        change IsUnit (g₀ (n : P))
        rw [map_intCast g₀]
        have := IsLocalization.map_units F (⟨(n : P), hmem⟩ : M_p)
        simpa only [map_intCast] using this
    exact fun y => hle y.2
  let φF_raw : F →+* F := IsLocalization.lift (M := M_p) hunits
  have hφF_lift : TauCeti.DeltaRing.IsFrobeniusLift p.val φF_raw :=
    ⟨fun w => isUnit_iff_dvd_one.mp hpuF |>.trans (one_dvd _)⟩
  let _ : TauCeti.DeltaRing p.val F :=
    TauCeti.DeltaRing.ofFrobeniusLift hpuF.isRegular φF_raw hφF_lift
  let φF : F →+* F := TauCeti.DeltaRing.frobenius p.val F
  let δF : F → F := TauCeti.DeltaRing.delta p.val
  have hφF_eq : φF = φF_raw :=
    TauCeti.DeltaRing.frobenius_ofFrobeniusLift hpuF.isRegular φF_raw hφF_lift
  have hφ_cP : ∀ b : P, φF (cP b) = cP (polyPsi G σ p.val hp0 b) := fun b => by
    rw [hφF_eq]
    exact IsLocalization.lift_eq hunits b
  have hδ_cP : ∀ b : P, ∃ d : P, δF (cP b) = cP d := fun b => by
    obtain ⟨d, hd⟩ := p28ii143_polyPsi_dvd (G := G) p b
    refine ⟨d, ?_⟩
    apply hpuF.mul_left_cancel
    have h1 : (p.val : F) * δF (cP b) = φF (cP b) - (cP b) ^ p.val := by
      have hf : φF (cP b) = (cP b) ^ p.val + (p.val : F) * δF (cP b) :=
        TauCeti.DeltaRing.frobenius_apply (cP b)
      linear_combination -hf
    rw [h1, hφ_cP, ← map_pow, ← map_sub, hd, map_mul, map_natCast]
  have hι_δ : ∀ w : Lp, ι_p (primeDelta N σ p w) = δF (ι_p w) := by
    have hφ_comm : φF.comp ι_p = ι_p.comp (primePhi N σ p) := by
      apply IsLocalization.ringHom_ext Sp
      apply RingHom.ext
      intro b
      simp only [RingHom.comp_apply]
      rw [hι_P b, hφ_cP b, primePhi_algebraMap, hι_P]
    intro w
    apply hpuF.mul_left_cancel
    have hL : (p.val : F) * ι_p (primeDelta N σ p w) =
        ι_p (primePhi N σ p w) - (ι_p w) ^ p.val := by
      have h1 := congrArg ι_p (primePhi_eq N σ p w)
      rw [map_add, map_pow, map_mul, map_natCast] at h1
      linear_combination -h1
    have hR : (p.val : F) * δF (ι_p w) = φF (ι_p w) - (ι_p w) ^ p.val := by
      have hf : φF (ι_p w) = (ι_p w) ^ p.val + (p.val : F) * δF (ι_p w) :=
        TauCeti.DeltaRing.frobenius_apply (ι_p w)
      linear_combination -hf
    rw [hL, hR, show φF (ι_p w) = ι_p (primePhi N σ p w) from RingHom.congr_fun hφ_comm w]

  let invN (n : ℕ) : F := Ring.inverse (n : F)
  have hinvN (n : ℕ) (hn : n ≠ 0) : (n : F) * invN n = 1 :=
    Ring.mul_inverse_cancel (n : F) (hnat_unit n hn)
  let hF : F := cP (algebraMap A P h)
  let zF : F := invN p.val * hF ^ e
  have hpz : (p.val : F) * zF = hF ^ e := by
    dsimp only [zF]; rw [← mul_assoc, hinvN p.val hp0, one_mul]
  let UF : F := invN p.val * cP (algebraMap A P (N.d p.val))
  have hpU : (p.val : F) * UF = cP (algebraMap A P (N.d p.val)) := by
    dsimp only [UF]; rw [← mul_assoc, hinvN p.val hp0, one_mul]
  obtain ⟨a₁, b₀, hdp_eq⟩ := p28ii143_base_denom_decomp N p h hI e he hJe
  obtain ⟨v_phi, hv_phi⟩ := p28ii143_base_phi_h_decomp N p h hI
  let genSet : Set F :=
    {y | ∃ u : ℕ, ¬ p.val ∣ u ∧ (u : F) * y = 1} ∪
    {y | ∃ m : ℕ, 0 < m ∧ ∃ b ∈ K, (m.factorial : F) * y = (cP b) ^ m} ∪
    {y | ∃ m : ℕ, 0 < m ∧ (m.factorial : F) * y = zF ^ m}
  let A_sub : Subalgebra P F := Algebra.adjoin P genSet
  have hinv_mem (u : ℕ) (hu : ¬ p.val ∣ u) : invN u ∈ A_sub :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨u, hu, hinvN u (fun h0 => hu (h0 ▸ dvd_zero _))⟩))
  have hda_mem (m : ℕ) (hm : 0 < m) (b : P) (hb : b ∈ K) :
      invN m.factorial * (cP b) ^ m ∈ A_sub :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨m, hm, b, hb, by
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul]⟩))
  have hdz_mem (m : ℕ) (hm : 0 < m) : invN m.factorial * zF ^ m ∈ A_sub :=
    Algebra.subset_adjoin (Or.inr ⟨m, hm, by
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul]⟩)
  have hz_mem : zF ∈ A_sub := by
    have h1 := hdz_mem 1 Nat.one_pos
    have hu := hinvN 1 one_ne_zero
    simp only [Nat.cast_one, one_mul] at hu
    simpa only [Nat.factorial_one, pow_one, hu, one_mul] using h1
  have hU_eq : UF = 1 + cP (algebraMap A P a₁) * hF + cP (algebraMap A P b₀) * zF := by
    apply hpuF.mul_left_cancel
    rw [hpU, hdp_eq, map_add, map_add, map_mul, map_mul, map_add, map_add, map_one, map_one,
      map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast,
      mul_add, mul_add, mul_one]
    have h1 : (p.val : F) * (cP (algebraMap A P b₀) * zF) = hF ^ e * cP (algebraMap A P b₀) := by
      rw [mul_left_comm, hpz, mul_comm]
    rw [h1]
    ring
  have hU_mem : UF ∈ A_sub := by
    rw [hU_eq]
    exact A_sub.add_mem (A_sub.add_mem A_sub.one_mem
      (A_sub.mul_mem (A_sub.algebraMap_mem _) (A_sub.algebraMap_mem _)))
      (A_sub.mul_mem (A_sub.algebraMap_mem _) hz_mem)
  have hφh : φF hF = (p.val : F) * hF * UF * cP (algebraMap A P v_phi) := by
    rw [hφ_cP, polyPsi_C, hv_phi, map_mul, map_mul, map_mul, map_mul, ← hpU]
    ring
  have hφz : φF zF = (p.val : F) ^ e * zF * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by
    apply hpuF.mul_left_cancel
    have h1 := congrArg φF hpz
    rw [map_mul, map_natCast, map_pow, hφh] at h1
    rw [h1]
    calc
      ((p.val : F) * hF * UF * cP (algebraMap A P v_phi)) ^ e
          = (p.val : F) ^ e * hF ^ e * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by ring
      _ = (p.val : F) ^ e * ((p.val : F) * zF) * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by
            rw [hpz]
      _ = (p.val : F) * ((p.val : F) ^ e * zF * UF ^ e * (cP (algebraMap A P v_phi)) ^ e) := by
            ring
  have hφz_div : invN p.val * φF zF ∈ A_sub := by
    have hp_pow : (p.val : F) ^ e = (p.val : F) * (p.val : F) ^ (e - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel he).symm]
      rw [pow_succ']
    have heq : invN p.val * φF zF =
        (p.val : F) ^ (e - 1) * zF * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by
      apply hpuF.mul_left_cancel
      rw [← mul_assoc, hinvN p.val hp0, one_mul, hφz, hp_pow]
      ring
    rw [heq]
    exact A_sub.mul_mem (A_sub.mul_mem (A_sub.mul_mem
      (A_sub.pow_mem (A_sub.natCast_mem _) _) hz_mem)
      (A_sub.pow_mem hU_mem _)) (A_sub.pow_mem (A_sub.algebraMap_mem _) _)
  have hφa_div (b : P) (hb : b ∈ K) : invN p.val * φF (cP b) ∈ A_sub := by
    obtain ⟨d, hd⟩ := hδ_cP b
    have heq : invN p.val * φF (cP b) =
        ((p.val - 1).factorial : F) * (invN p.val.factorial * (cP b) ^ p.val) + cP d := by
      apply hpuF.mul_left_cancel
      have hf : φF (cP b) = (cP b) ^ p.val + (p.val : F) * δF (cP b) :=
        TauCeti.DeltaRing.frobenius_apply (cP b)
      rw [← mul_assoc, hinvN p.val hp0, one_mul, hf, hd, mul_add]
      congr 1
      have hfac : (p.val : F) * ((p.val - 1).factorial : F) = (p.val.factorial : F) := by
        rw [← Nat.cast_mul, Nat.mul_factorial_pred hp0]
      rw [← mul_assoc, ← mul_assoc, hfac, hinvN p.val.factorial (Nat.factorial_ne_zero _), one_mul]
    rw [heq]
    exact A_sub.add_mem (A_sub.mul_mem (A_sub.natCast_mem _) (hda_mem p.val p.property.pos b hb))
      (A_sub.algebraMap_mem d)
  have hδA : ∀ y ∈ A_sub, δF y ∈ A_sub := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y _ => δF y ∈ A_sub) ?_ ?_ ?_ ?_ hy
    · rintro y ((⟨u, hu, huy⟩ | ⟨m, hm, b, hb, hmy⟩) | ⟨m, hm, hmy⟩)
      · have hφy : φF y = y := by
          have h1 := congrArg φF huy
          rw [map_mul, map_natCast, map_one] at h1
          calc
            φF y = ((u : F) * y) * φF y := by rw [huy, one_mul]
            _ = y * ((u : F) * φF y) := by ring
            _ = y := by rw [h1, mul_one]
        have hδu : δF (u : F) ∈ A_sub := by
          obtain ⟨d, hd⟩ := hδ_cP (u : P)
          rw [map_natCast] at hd
          rw [hd]
          exact A_sub.algebraMap_mem d
        have hδy : δF y = -δF (u : F) * y ^ (p.val + 1) := by
          apply hpuF.mul_left_cancel
          have hfu : (u : F) = (u : F) ^ p.val + (p.val : F) * δF (u : F) := by
            have hf : φF (u : F) = (u : F) ^ p.val + (p.val : F) * δF (u : F) :=
              TauCeti.DeltaRing.frobenius_apply (u : F)
            rwa [map_natCast] at hf
          have hfy : y ^ p.val + (p.val : F) * δF y = y := by
            have hf : φF y = y ^ p.val + (p.val : F) * δF y :=
              TauCeti.DeltaRing.frobenius_apply y
            rw [← hf, hφy]
          have hmul1 : (p.val : F) * δF y = y - y ^ p.val := by linear_combination hfy
          have hmul2 : (p.val : F) * (-δF (u : F) * y ^ (p.val + 1)) =
              ((u : F) ^ p.val - (u : F)) * y ^ (p.val + 1) := by
            have h1 : (p.val : F) * (-δF (u : F)) = (u : F) ^ p.val - (u : F) := by
              linear_combination hfu
            rw [← mul_assoc, h1]
          rw [hmul1, hmul2, sub_mul]
          have hp1 : (u : F) ^ p.val * y ^ (p.val + 1) = y := by
            rw [pow_succ, ← mul_assoc, ← mul_pow, huy, one_pow, one_mul]
          have hp2 : (u : F) * y ^ (p.val + 1) = y ^ p.val := by
            rw [pow_succ', ← mul_assoc, huy, one_mul]
          rw [hp1, hp2]
        rw [hδy]
        exact A_sub.mul_mem (A_sub.neg_mem hδu)
          (A_sub.pow_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨u, hu, huy⟩))) _)
      · exact p28ii143_delta_divpow_mem p hnat_unit A_sub hinv_mem (cP b) (hφa_div b hb)
          (fun k hk => hda_mem k hk b hb) m hm y hmy
      · exact p28ii143_delta_divpow_mem p hnat_unit A_sub hinv_mem zF hφz_div hdz_mem m hm y hmy
    · intro b
      obtain ⟨d, hd⟩ := hδ_cP b
      rw [hd]
      exact A_sub.algebraMap_mem d
    · intro x₁ x₂ hx₁ hx₂ hdx₁ hdx₂
      have hcor : TauCeti.DeltaRing.addCorrection p.val x₁ x₂ ∈ A_sub := by
        have heq : A_sub.val (TauCeti.DeltaRing.addCorrection p.val ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩) =
            TauCeti.DeltaRing.addCorrection p.val x₁ x₂ :=
          TauCeti.DeltaRing.map_addCorrection (p := p.val) A_sub.val _ _
        rw [← heq]
        exact Subtype.property _
      change TauCeti.DeltaRing.delta p.val (x₁ + x₂) ∈ A_sub
      rw [TauCeti.DeltaRing.delta_add]
      exact A_sub.add_mem (A_sub.add_mem hdx₁ hdx₂) hcor
    · intro x₁ x₂ hx₁ hx₂ hdx₁ hdx₂
      change TauCeti.DeltaRing.delta p.val (x₁ * x₂) ∈ A_sub
      rw [TauCeti.DeltaRing.delta_mul]
      exact A_sub.add_mem (A_sub.add_mem (A_sub.mul_mem (A_sub.pow_mem hx₁ _) hdx₂)
        (A_sub.mul_mem (A_sub.pow_mem hx₂ _) hdx₁))
        (A_sub.mul_mem (A_sub.mul_mem (A_sub.natCast_mem _) hdx₁) hdx₂)
  have hφA : ∀ y ∈ A_sub, φF y ∈ A_sub := fun y hy => by
    have hf : φF y = y ^ p.val + (p.val : F) * δF y := TauCeti.DeltaRing.frobenius_apply y
    rw [hf]
    exact A_sub.add_mem (A_sub.pow_mem hy _) (A_sub.mul_mem (A_sub.natCast_mem _) (hδA y hy))
  let W : Submonoid F := Submonoid.closure (Set.range fun k : ℕ => φF^[k] UF)
  have hWA : ∀ w ∈ W, w ∈ A_sub := fun w hw => by
    refine Submonoid.closure_induction ?_ A_sub.one_mem
      (fun _ _ _ _ ha hb => A_sub.mul_mem ha hb) hw
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact hU_mem
    | succ k ih => dsimp only; rw [Function.iterate_succ_apply']; exact hφA _ ih
  have hφW : ∀ w ∈ W, φF w ∈ W := fun w hw => by
    refine Submonoid.closure_induction ?_ (by rw [map_one]; exact W.one_mem)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact W.mul_mem ha hb) hw
    rintro _ ⟨k, rfl⟩
    exact Submonoid.subset_closure ⟨k + 1, by dsimp only; rw [Function.iterate_succ_apply']⟩
  let B_pull : Subalgebra P Lp :=
    { carrier := {w | ∃ u ∈ W, u * ι_p w ∈ A_sub}
      mul_mem' := fun {x₁ x₂} ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩ =>
        ⟨u₁ * u₂, W.mul_mem hu₁ hu₂, by
          rw [map_mul, show u₁ * u₂ * (ι_p x₁ * ι_p x₂) = (u₁ * ι_p x₁) * (u₂ * ι_p x₂) by ring]
          exact A_sub.mul_mem hx₁ hx₂⟩
      one_mem' := ⟨1, W.one_mem, by rw [map_one, one_mul]; exact A_sub.one_mem⟩
      add_mem' := fun {x₁ x₂} ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩ =>
        ⟨u₁ * u₂, W.mul_mem hu₁ hu₂, by
          rw [map_add, show u₁ * u₂ * (ι_p x₁ + ι_p x₂) =
            u₂ * (u₁ * ι_p x₁) + u₁ * (u₂ * ι_p x₂) by ring]
          exact A_sub.add_mem (A_sub.mul_mem (hWA u₂ hu₂) hx₁) (A_sub.mul_mem (hWA u₁ hu₁) hx₂)⟩
      zero_mem' := ⟨1, W.one_mem, by rw [map_zero, mul_zero]; exact A_sub.zero_mem⟩
      algebraMap_mem' := fun b =>
        ⟨1, W.one_mem, by
          rw [one_mul, hι_P b]
          exact A_sub.algebraMap_mem b⟩ }
  have hprime_le : primeFractions N σ p K ≤ B_pull := by
    change sInf {B | (∀ x ∈ K, primeFraction N σ p x ∈ B) ∧
      ∀ w ∈ B, primeDelta N σ p w ∈ B} ≤ B_pull
    refine sInf_le ⟨?_, ?_⟩
    · intro b hb
      refine ⟨UF, Submonoid.subset_closure ⟨0, rfl⟩, ?_⟩
      have hfrac : UF * ι_p (primeFraction N σ p b) = invN p.val * φF (cP b) := by
        apply hpuF.mul_left_cancel
        rw [← mul_assoc, hpU, ← mul_assoc, hinvN p.val hp0, one_mul, hφ_cP b]
        have hspec := mul_primeFraction N σ p b
        have hmap := congrArg ι_p hspec
        rw [map_mul, hι_P, hι_P] at hmap
        exact hmap
      rw [hfrac]
      exact hφa_div b hb
    · intro w hw
      obtain ⟨u, huW, huw⟩ := hw
      have hδeq : φF u * δF (ι_p w) + δF u * (ι_p w) ^ p.val = δF (u * ι_p w) := by
        have h1 : δF (u * ι_p w) = u ^ p.val * δF (ι_p w) + (ι_p w) ^ p.val * δF u +
            (p.val : F) * δF u * δF (ι_p w) := TauCeti.DeltaRing.delta_mul u (ι_p w)
        have h2 : φF u = u ^ p.val + (p.val : F) * δF u := TauCeti.DeltaRing.frobenius_apply u
        linear_combination -h1 + δF (ι_p w) * h2
      have hclear : (φF u * u ^ p.val) * δF (ι_p w) =
          u ^ p.val * δF (u * ι_p w) - δF u * (u * ι_p w) ^ p.val := by
        have hpow : u ^ p.val * (ι_p w) ^ p.val = (u * ι_p w) ^ p.val := (mul_pow _ _ _).symm
        linear_combination u ^ p.val * hδeq - δF u * hpow
      refine ⟨φF u * u ^ p.val, W.mul_mem (hφW u huW) (W.pow_mem huW _), ?_⟩
      rw [hι_δ w, hclear]
      exact A_sub.sub_mem (A_sub.mul_mem (A_sub.pow_mem (hWA u huW) _) (hδA _ huw))
        (A_sub.mul_mem (hδA u (hWA u huW)) (A_sub.pow_mem huw _))
  have hgA : ∀ y ∈ A_sub, g y ∈ M_span := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y _ => g y ∈ M_span) ?_ ?_ ?_ ?_ hy
    · rintro y ((⟨u, hu, huy⟩ | ⟨m, hm, b, hb, hmy⟩) | ⟨m, hm, hmy⟩)
      · apply Submodule.subset_span
        refine ⟨0, 0, u, hu, 1, by rw [mul_zero, add_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, ?_⟩
        rw [Nat.factorial_zero, pow_zero, mul_one, mul_one, mul_one, nsmul_eq_mul, map_one]
        have h1 := congrArg g huy
        rwa [map_mul, map_natCast, map_one] at h1
      · apply Submodule.subset_span
        refine ⟨m, 0, 1, p.property.not_dvd_one, b ^ m, by
          simpa only [mul_zero, add_zero] using Ideal.pow_mem_pow hb m, ?_⟩
        rw [pow_zero, Nat.factorial_zero, mul_one, mul_one, one_mul, nsmul_eq_mul]
        have h1 := congrArg g hmy
        rwa [map_mul, map_natCast, map_pow, hg_cP, ← map_pow] at h1
      · apply Submodule.subset_span
        refine ⟨0, m, 1, p.property.not_dvd_one, (algebraMap A P h) ^ (e * m), ?_, ?_⟩
        · rw [zero_add]
          exact Ideal.pow_mem_pow (hK_I (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl))) _
        · rw [Nat.factorial_zero, one_mul, one_mul, nsmul_eq_mul]
          have h1 : ((p.val ^ m * m.factorial : ℕ) : F) * y = hF ^ (e * m) := by
            rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, hmy, ← mul_pow, hpz, ← pow_mul]
          have h2 := congrArg g h1
          rw [map_mul, map_natCast, map_pow, hg_cP, ← map_pow] at h2
          exact h2
    · intro b
      rw [hg_cP b]
      exact Submodule.subset_span (p28ii143_localOrderTerms_mem_of_ringHom K p e toT b)
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [map_add]; exact M_span.add_mem hy₁ hy₂
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [map_mul]; exact p28ii143_localOrderSpan_mul K p e toT hy₁ hy₂
  have hiter_sub (k : ℕ) : ∃ aA bA, aA ∈ A_sub ∧ bA ∈ A_sub ∧
      φF^[k] UF - 1 = aA * hF + bA * zF := by
    induction k with
    | zero =>
      refine ⟨cP (algebraMap A P a₁), cP (algebraMap A P b₀),
        A_sub.algebraMap_mem _, A_sub.algebraMap_mem _, ?_⟩
      rw [Function.iterate_zero_apply, hU_eq]; ring
    | succ k ih =>
      obtain ⟨aA, bA, haA, hbA, heq⟩ := ih
      have hstep : φF^[k + 1] UF - 1 = φF (φF^[k] UF - 1) := by
        rw [Function.iterate_succ_apply', map_sub, map_one]
      rw [hstep, heq, map_add, map_mul, map_mul, hφh, hφz]
      refine ⟨φF aA * ((p.val : F) * UF * cP (algebraMap A P v_phi)),
        φF bA * ((p.val : F) ^ e * UF ^ e * (cP (algebraMap A P v_phi)) ^ e),
        A_sub.mul_mem (hφA aA haA) (A_sub.mul_mem (A_sub.mul_mem (A_sub.natCast_mem _) hU_mem)
          (A_sub.algebraMap_mem _)),
        A_sub.mul_mem (hφA bA hbA) (A_sub.mul_mem (A_sub.mul_mem
          (A_sub.pow_mem (A_sub.natCast_mem _) _) (A_sub.pow_mem hU_mem _))
          (A_sub.pow_mem (A_sub.algebraMap_mem _) _)), ?_⟩
      ring
  have h1M : (1 : T) ∈ M_span := by
    have h1 : toT 1 ∈ M_span := Submodule.subset_span (p28ii143_localOrderTerms_mem_of_ringHom K p e toT 1)
    rwa [map_one] at h1
  have hW_inv : ∀ w ∈ W, ∃ v ∈ M_span, g w * v = 1 := by
    intro w hw
    refine Submonoid.closure_induction ?_ ⟨1, h1M, by rw [map_one, one_mul]⟩
      (fun w₁ w₂ _ _ ⟨v₁, hv₁, hw₁⟩ ⟨v₂, hv₂, hw₂⟩ => ⟨v₁ * v₂, p28ii143_localOrderSpan_mul K p e toT hv₁ hv₂, by
        rw [map_mul]; calc g w₁ * g w₂ * (v₁ * v₂) = (g w₁ * v₁) * (g w₂ * v₂) := by ring
          _ = 1 := by rw [hw₁, hw₂, mul_one]⟩) hw
    rintro _ ⟨k, rfl⟩
    obtain ⟨aA, bA, haA, hbA, heq⟩ := hiter_sub k
    let η : T := g (φF^[k] UF - 1)
    have hηM : η ∈ M_span := hgA _ (heq.symm ▸
      A_sub.add_mem (A_sub.mul_mem haA (A_sub.algebraMap_mem _)) (A_sub.mul_mem hbA hz_mem))
    have hK_h : g hF ∈ K.map toT := by
      rw [hg_cP]
      exact Ideal.mem_map_of_mem _ (hK_I (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl)))
    have hK_z : g zF ∈ K.map toT := by
      have hpuT : IsUnit (p.val : T) := hunit_nat p.val hp0
      have h1 := congrArg g hpz
      rw [map_mul, map_natCast, map_pow] at h1
      have hpow : g hF ^ e ∈ K.map toT := Ideal.pow_le_self he.ne' (Ideal.pow_mem_pow hK_h e)
      rw [← h1] at hpow
      have hmul := (K.map toT).mul_mem_left (↑(hpuT.unit⁻¹) : T) hpow
      rwa [← mul_assoc, hpuT.val_inv_mul, one_mul] at hmul
    have hηK : η ∈ K.map toT := by
      change g (φF^[k] UF - 1) ∈ _
      rw [heq, map_add, map_mul, map_mul]
      exact (K.map toT).add_mem ((K.map toT).mul_mem_left _ hK_h)
        ((K.map toT).mul_mem_left _ hK_z)
    have hη_pow : η ^ r = 0 := by
      have hm : η ^ r ∈ (K ^ r).map toT := by
        rw [Ideal.map_pow]; exact Ideal.pow_mem_pow hηK r
      have hbot : (K ^ r).map toT = ⊥ :=
        le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr fun b hb => Ideal.mem_bot.mpr (htoT_kill b hb))
      exact Ideal.mem_bot.mp (hbot ▸ hm)
    have hpow_M (i : ℕ) : (-η) ^ i ∈ M_span := by
      induction i with
      | zero => rw [pow_zero]; exact h1M
      | succ i ih => rw [pow_succ]; exact p28ii143_localOrderSpan_mul K p e toT ih (M_span.neg_mem hηM)
    refine ⟨∑ i ∈ Finset.range r, (-η) ^ i, M_span.sum_mem fun i _ => hpow_M i, ?_⟩
    have hgw : g (φF^[k] UF) = 1 - (-η) := by
      dsimp only [η]; rw [map_sub, map_one]; ring
    rw [hgw, mul_comm, geom_sum_mul_neg, neg_pow, hη_pow, mul_zero, sub_zero]

  obtain ⟨w, hwW, hwa⟩ := hprime_le hz
  obtain ⟨v, hvM, hwv⟩ := hW_inv w hwW
  rw [← hg_ι z]
  have hgz : g (ι_p z) = g (w * ι_p z) * v := by
    rw [map_mul]
    calc
      g (ι_p z) = g (ι_p z) * (g w * v) := by rw [hwv, mul_one]
      _ = g w * g (ι_p z) * v := by ring
  rw [hgz]
  exact p28ii143_localOrderSpan_mul K p e toT (hgA _ hwa) hvM

end SamePrime

section Bound
variable {σ : Type w}

private theorem p28ii143_mixed_inv_mem (N : Normalized G) (r : ℕ) (p : Nat.Primes)
    (e : ℕ) {T : Type*} [CommRing T] (K : Ideal (MvPolynomial σ A))
    (toT : MvPolynomial σ A →+* T)
    (τ : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) →+* T)
    (hτ : ∀ b : MvPolynomial σ A, τ (algebraMap _ _ b) = toT b)
    (hK_I : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    (htoT_kill : ∀ b ∈ K ^ r, toT b = 0) (n : ℕ) (hn : MixedOrders.IsMixed n) :
    τ (↑(mixed_isUnit N σ n hn).unit⁻¹) ∈
      Submodule.span ℤ (p28ii143_localOrderTerms K p e toT) := by
  let M_span : Submodule ℤ T := Submodule.span ℤ (p28ii143_localOrderTerms K p e toT)
  have hmul := (mixed_isUnit N σ n hn).mul_val_inv
  let dP : MvPolynomial σ A := algebraMap A (MvPolynomial σ A) (N.d n)
  have hdL : algebraMap A (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A)
      N.denoms)) (N.d n) = algebraMap _ _ dP := IsScalarTower.algebraMap_apply A _ _ _
  have h1 : toT dP * τ ↑(mixed_isUnit N σ n hn).unit⁻¹ = 1 := by
    rw [← hτ dP, ← map_mul, ← hdL, hmul, map_one]
  have hsub : dP - 1 ∈ K := by
    have h0 : N.d n - 1 ∈ G.I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, N.residue_mixed n hn, map_one, sub_self]
    have h2 : algebraMap A (MvPolynomial σ A) (N.d n - 1) ∈
        G.I.map (algebraMap A (MvPolynomial σ A)) := Ideal.mem_map_of_mem _ h0
    rw [map_sub, map_one] at h2
    exact hK_I h2
  let η : T := toT dP - 1
  have hηM : η ∈ M_span := by
    have : toT (dP - 1) ∈ M_span :=
      Submodule.subset_span (p28ii143_localOrderTerms_mem_of_ringHom K p e toT (dP - 1))
    rwa [map_sub, map_one] at this
  have hη_pow : η ^ r = 0 := by
    have : η = toT (dP - 1) := by rw [map_sub, map_one]
    rw [this, ← map_pow]
    exact htoT_kill _ (Ideal.pow_mem_pow hsub r)
  have h1M : (1 : T) ∈ M_span := by
    have h1 : toT 1 ∈ M_span :=
      Submodule.subset_span (p28ii143_localOrderTerms_mem_of_ringHom K p e toT 1)
    rwa [map_one] at h1
  have hpow_M (i : ℕ) : (-η) ^ i ∈ M_span := by
    induction i with
    | zero => rw [pow_zero]; exact h1M
    | succ i ih => rw [pow_succ]; exact p28ii143_localOrderSpan_mul K p e toT ih (M_span.neg_mem hηM)
  have hs : ∑ i ∈ Finset.range r, (-η) ^ i ∈ M_span := M_span.sum_mem fun i _ => hpow_M i
  have hgeom : toT dP * ∑ i ∈ Finset.range r, (-η) ^ i = 1 := by
    have hd : toT dP = 1 - (-η) := by dsimp only [η]; ring
    rw [hd, mul_comm, geom_sum_mul_neg, neg_pow, hη_pow, mul_zero, sub_zero]
  have hu : τ ↑(mixed_isUnit N σ n hn).unit⁻¹ = ∑ i ∈ Finset.range r, (-η) ^ i := by
    calc τ ↑(mixed_isUnit N σ n hn).unit⁻¹
        = τ ↑(mixed_isUnit N σ n hn).unit⁻¹ * (toT dP * ∑ i ∈ Finset.range r, (-η) ^ i) := by
          rw [hgeom, mul_one]
      _ = (toT dP * τ ↑(mixed_isUnit N σ n hn).unit⁻¹) * ∑ i ∈ Finset.range r, (-η) ^ i := by
          ring
      _ = _ := by rw [h1, one_mul]
  rw [hu]
  exact hs

private theorem p28ii143_adams_mem_span (N : Normalized G) (ch : Choice) (r : ℕ)
    (p : Nat.Primes) (h : A) (hI : G.I = Ideal.span {h}) (e : ℕ) (he : 0 < e)
    (hJe : G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ e)
    {T : Type*} [CommRing T] (K : Ideal (MvPolynomial σ A))
    (toT : MvPolynomial σ A →+* T)
    (τ : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) →+* T)
    (hτ : ∀ b : MvPolynomial σ A, τ (algebraMap _ _ b) = toT b)
    (hK_I : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    (htoT_kill : ∀ b ∈ K ^ r, toT b = 0)
    (hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T))
    (y : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms))
    (hy : y ∈ adams N σ ch K) :
    τ y ∈ Submodule.span ℤ (p28ii143_localOrderTerms K p e toT) := by
  let M_span : Submodule ℤ T := Submodule.span ℤ (p28ii143_localOrderTerms K p e toT)
  have hFpp : ∀ y ∈ fractions N σ K, τ y ∈ M_span := by
    intro y hy
    have hyprop : y ∈ Algebra.adjoin (MvPolynomial σ A)
        (⋃ ℓ : Nat.Primes, primeInclude N σ ℓ '' (primeFractions N σ ℓ K : Set _)) := hy
    refine Algebra.adjoin_induction (p := fun w _ => τ w ∈ M_span) ?_ ?_ ?_ ?_ hyprop
    · intro w hw
      obtain ⟨ℓ, z, hz, rfl⟩ := Set.mem_iUnion.mp hw
      by_cases hℓ : p = ℓ
      · subst hℓ
        exact p28ii143_same_prime N r p h hI e he hJe K toT τ hτ hK_I htoT_kill hunit_nat z hz
      · exact p28ii143_other_prime N r p ℓ hℓ e K toT τ hτ hK_I htoT_kill z
    · intro b
      rw [hτ b]
      exact Submodule.subset_span (p28ii143_localOrderTerms_mem_of_ringHom K p e toT b)
    · intro w₁ w₂ _ _ h1 h2
      rw [map_add]; exact M_span.add_mem h1 h2
    · intro w₁ w₂ _ _ h1 h2
      rw [map_mul]; exact p28ii143_localOrderSpan_mul K p e toT h1 h2
  cases ch with
  | primePower => exact hFpp y hy
  | all =>
    have hyprop : y ∈ Algebra.adjoin (MvPolynomial σ A)
        ((fractions N σ K : Set _) ∪
          MixedOrders.generators K (psiNat G σ) N.d (mixed_isUnit N σ)) := hy
    refine Algebra.adjoin_induction (p := fun w _ => τ w ∈ M_span) ?_ ?_ ?_ ?_ hyprop
    · rintro w (hw | ⟨n, hn, x, hx, rfl⟩)
      · exact hFpp w hw
      · rw [map_mul, hτ]
        exact p28ii143_localOrderSpan_mul K p e toT
          (p28ii143_mixed_inv_mem N r p e K toT τ hτ hK_I htoT_kill n hn)
          (Submodule.subset_span (p28ii143_localOrderTerms_mem_of_ringHom K p e toT _))
    · intro b
      rw [hτ b]
      exact Submodule.subset_span (p28ii143_localOrderTerms_mem_of_ringHom K p e toT b)
    · intro w₁ w₂ _ _ h1 h2
      rw [map_add]; exact M_span.add_mem h1 h2
    · intro w₁ w₂ _ _ h1 h2
      rw [map_mul]; exact p28ii143_localOrderSpan_mul K p e toT h1 h2

end Bound

section Local
variable {σ : Type w} {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R]
variable (U : Presentation G R σ) (N : Normalized G) (ch : Choice)

private theorem p28ii143_prime_local (r : ℕ+) (p : Nat.Primes) (h : A)
    (hI : G.I = Ideal.span {h}) (e : ℕ) (he : 0 < e)
    (hJe : G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ e) (c : ℕ)
    (hc : ∀ j k : ℕ, j + e * k < r.val →
      p.val ^ padicValNat p.val (j.factorial * p.val ^ k * k.factorial) ∣ c)
    (x : adams N σ ch U.K) :
    ∃ u : ℕ, ¬ p.val ∣ u ∧
      u • ((c : ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ U.K ^ r.val)) * U.eta N ch r.val x) ∈
        Set.range (U.polyJet r.val) := by
  let K : Ideal (MvPolynomial σ A) := U.K
  let T := ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ K ^ r.val)
  let toT : MvPolynomial σ A →+* T := U.polyJet r.val
  let _ : Algebra ℚ T := Algebra.TensorProduct.leftAlgebra
  have hK_I : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K := U.base_le_K
  have htoT_kill : ∀ b ∈ K ^ r.val, toT b = 0 := fun b hb => by
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
      (Ideal.Quotient.mk (K ^ r.val) b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  have hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T) := fun n hn => by
    have hnQ : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    simpa only [map_natCast] using hnQ.map (algebraMap ℚ T)
  let τ := U.tau N r.val
  have hτ : ∀ b : MvPolynomial σ A, τ (algebraMap _ _ b) = toT b := fun b =>
    U.tau_algebraMap N r.val b
  let M_span : Submodule ℤ T := Submodule.span ℤ (p28ii143_localOrderTerms K p e toT)
  have hy_mem : τ x.val ∈ M_span :=
    p28ii143_adams_mem_span N ch r.val p h hI e he hJe K toT τ hτ hK_I htoT_kill hunit_nat
      x.val x.property
  have hclear_span : ∀ t ∈ M_span, ∃ u : ℕ, ¬ p.val ∣ u ∧ u • ((c : T) * t) ∈ Set.range toT := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, k, u, hu, b, hb, hEq⟩ := ht
      let Dm := j.factorial * p.val ^ k * k.factorial
      have hDm : Dm ≠ 0 := Nat.mul_ne_zero
        (Nat.mul_ne_zero (Nat.factorial_ne_zero j) (pow_ne_zero k p.property.ne_zero))
        (Nat.factorial_ne_zero k)
      by_cases hd : j + e * k < r.val
      · obtain ⟨q_c, hqc⟩ := hc j k hd
        refine ⟨u * Dm.divMaxPow p.val,
          fun hdiv => (p.property.dvd_mul.mp hdiv).elim hu
            (Nat.not_dvd_divMaxPow p.property.one_lt hDm),
          q_c • b, ?_⟩
        rw [map_nsmul, ← hEq, ← nsmul_eq_mul, smul_smul, smul_smul, hqc]
        apply congrArg (· • t)
        change q_c * (u * Dm) = u * Dm.divMaxPow p.val * (p.val ^ padicValNat p.val Dm * q_c)
        have hdm := Nat.divMaxPow_mul_pow_padicValNat p.val Dm
        calc
          q_c * (u * Dm) = u * (Dm.divMaxPow p.val * p.val ^ padicValNat p.val Dm) * q_c := by
                rw [hdm]; ring
          _ = u * Dm.divMaxPow p.val * (p.val ^ padicValNat p.val Dm * q_c) := by ring
      · have hb' : b ∈ K ^ r.val := Ideal.pow_le_pow_right (Nat.le_of_not_gt hd) hb
        have hzero : toT b = 0 := htoT_kill b hb'
        have hn : u * Dm ≠ 0 := Nat.mul_ne_zero (fun h0 => hu (h0 ▸ dvd_zero _)) hDm
        have ht0 : t = 0 := (hunit_nat (u * Dm) hn).mul_left_cancel (by
          rw [mul_zero, ← nsmul_eq_mul]; exact hEq.trans hzero)
        exact ⟨1, p.property.not_dvd_one, 0, by rw [ht0, mul_zero, smul_zero, map_zero]⟩
    | zero => exact ⟨1, p.property.not_dvd_one, 0, by rw [mul_zero, smul_zero, map_zero]⟩
    | add t₁ t₂ _ _ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁, b₁, hb₁⟩ := ih₁
      obtain ⟨u₂, hu₂, b₂, hb₂⟩ := ih₂
      refine ⟨u₁ * u₂, fun hdiv => (p.property.dvd_mul.mp hdiv).elim hu₁ hu₂,
        u₂ • b₁ + u₁ • b₂, ?_⟩
      rw [map_add, map_nsmul, map_nsmul, hb₁, hb₂, mul_add, smul_add,
        smul_smul, smul_smul, mul_comm u₂ u₁]
    | smul z t _ ih =>
      obtain ⟨u, hu, b, hb⟩ := ih
      refine ⟨u, hu, z • b, ?_⟩
      rw [map_zsmul, hb, mul_smul_comm, smul_comm u z]
  have hx : U.eta N ch r.val x = τ x.val := rfl
  rw [hx]
  exact hclear_span (τ x.val) hy_mem

end Local

section ModPrime

/-- Paper: Complete Lemma II.1.2.1.4, p. 140. Under the factorization `φ_p(I)A = I J_p`, reduction
of the Cartier ideal `J_p` modulo `p` is generated by the `(p-1)`st power of the image of `h`. -/
private theorem p28ii143_map_J_mod_prime (N : Normalized G) (p : Nat.Primes) (h : A)
    (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular h)
    (hfactor : G.I.map (G.psi p.val p.property.ne_zero) = G.I * G.J p.val) :
    (G.J p.val).map (Ideal.Quotient.mk (Ideal.span {(p.val : A)})) =
      Ideal.span {(Ideal.Quotient.mk (Ideal.span {(p.val : A)}) h) ^ (p.val - 1)} := by
  let π := Ideal.Quotient.mk (Ideal.span {(p.val : A)})
  have hreg : IsLeftRegular (π h) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : h * x ∈ Ideal.span {(p.val : A)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul π h x).trans hy)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
    let πI := Ideal.Quotient.mk G.I
    have hh0 : πI h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI ▸ Ideal.mem_span_singleton_self h)
    have hpz : p.val • πI z = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (A ⧸ G.I), smul_eq_mul, ← map_natCast πI, ← map_mul,
        ← hz, map_mul, hh0, zero_mul]
    have _ := p28ii143_torsionFree_quot N
    have hz0 : πI z = 0 := (nsmul_eq_zero_iff_right p.property.ne_zero).mp hpz
    have hzI := Ideal.Quotient.eq_zero_iff_mem.mp hz0
    rw [hI] at hzI
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hzI
    have hmul : h * x = h * ((p.val : A) * w) := by rw [hz, hw]; ring
    have hxw : x = (p.val : A) * w := hh hmul
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨w, hxw⟩)
  have hφ : π (G.psi p.val p.property.ne_zero h) = (π h) ^ p.val := by
    obtain ⟨d, hd⟩ := G.lambda.natCast_dvd_adams_sub_pow p.property h
    have hpsi : G.psi p.val p.property.ne_zero h = h ^ p.val + (p.val : A) * d := by
      rw [G.psi_apply]; linear_combination hd
    have hp0 : π (p.val : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hpsi, map_add, map_mul, hp0, zero_mul, add_zero, map_pow]
  have hprod := congrArg (Ideal.map π) hfactor
  simp only [hI, Ideal.map_mul, Ideal.map_span, Set.image_singleton, hφ] at hprod
  have hpow : (π h) ^ p.val = π h * (π h) ^ (p.val - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel p.property.one_le]
  rw [hpow, ← Ideal.span_singleton_mul_span_singleton] at hprod
  apply le_antisymm
  · intro x hx
    have hx' : π h * x ∈ Ideal.span {π h} * (G.J p.val).map π :=
      Ideal.mem_span_singleton_mul.mpr ⟨x, hx, rfl⟩
    rw [← hprod] at hx'
    obtain ⟨y, hy, hyx⟩ := Ideal.mem_span_singleton_mul.mp hx'
    exact hreg hyx ▸ hy
  · intro x hx
    have hx' : π h * x ∈ Ideal.span {π h} * Ideal.span {(π h) ^ (p.val - 1)} :=
      Ideal.mem_span_singleton_mul.mpr ⟨x, hx, rfl⟩
    rw [hprod] at hx'
    obtain ⟨y, hy, hyx⟩ := Ideal.mem_span_singleton_mul.mp hx'
    exact hreg hyx ▸ hy

end ModPrime

namespace Presentation
variable {σ : Type w} {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R]
  (U : Presentation G R σ) (N : Normalized G) (ch : Choice)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. On a normalized `I`-crystalline all-orders prism,
the integer `c_r = (r-1)! ∏_{p ∈ S_r} p^{r-1}` of (II.1.4.3.4) clears the denominators of every
rational jet `τ_r(F)` of the Adams algebra, for either choice of fractions and every presentation:
`c_r τ_r(F) ⊆ im(P → (P/K^r) ⊗ ℚ)`. No `I`-adic completeness is assumed. -/
theorem clearsJets_cofinalConstant (h : G.IsICrystalline) (r : ℕ+) :
    U.ClearsJets N ch r (cofinalConstant h r) := by
  intro x
  have hprinc : ∃ h : A, G.I = Ideal.span {h} := by
    rcases N.principal with hI | ⟨h, _, hI⟩
    · exact ⟨0, hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
    · exact ⟨h, hI⟩
  obtain ⟨h₀, hI⟩ := hprinc
  apply p28ii143_integral_of_local_multiples (U.polyJet r.val)
  intro p
  by_cases hp : p ∈ (h r.val r.property).toFinset
  · have hJe : G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ 1 := by
      rw [pow_one, ← N.generates p.val p.property.one_lt, Ideal.span_singleton_le_iff_mem]
      have hsub : N.d p.val - (p.val : A) ∈ G.I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, p28ii143_residue_p N p, map_natCast,
          sub_self]
      have hadd : N.d p.val = (p.val : A) + (N.d p.val - (p.val : A)) := by ring
      rw [hadd]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) hsub
    refine p28ii143_prime_local U N ch r p h₀ hI 1 Nat.one_pos hJe (cofinalConstant h r)
      (fun j k hjk => ?_) x
    have hD_dvd : p.val ^ padicValNat p.val (j.factorial * p.val ^ k * k.factorial) ∣
        j.factorial * p.val ^ k * k.factorial :=
      (Nat.pow_dvd_iff_le_multiplicity p.property.ne_one
        (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero j)
          (pow_ne_zero k p.property.ne_zero)) (Nat.factorial_ne_zero k))).mpr
        (by rw [← Nat.padicValNat_def])
    have hjk_le : j + k ≤ r.val - 1 := by omega
    have hk_le : k ≤ r.val - 1 := by omega
    have hfac_dvd : j.factorial * k.factorial ∣ (r.val - 1).factorial :=
      (Nat.factorial_mul_factorial_dvd_factorial_add j k).trans
        (Nat.factorial_dvd_factorial hjk_le)
    have hpow_dvd : p.val ^ k ∣ ∏ q ∈ (h r.val r.property).toFinset, q.val ^ (r.val - 1) :=
      (Nat.pow_dvd_pow p.val hk_le).trans
        (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val ^ (r.val - 1)) hp)
    have hmul_dvd : j.factorial * p.val ^ k * k.factorial ∣ cofinalConstant h r := by
      rw [show j.factorial * p.val ^ k * k.factorial =
        (j.factorial * k.factorial) * p.val ^ k by ring]
      exact mul_dvd_mul hfac_dvd hpow_dvd
    exact hD_dvd.trans hmul_dvd
  · have hJe : G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ r.val := by
      have hnot : p ∉ {ℓ : Nat.Primes | ¬ G.J ℓ.val ≤ Ideal.span {(ℓ.val : A)} ⊔ G.I ^ r.val} := by
        simpa only [Set.Finite.mem_toFinset] using hp
      exact Classical.not_not.mp hnot
    refine p28ii143_prime_local U N ch r p h₀ hI r.val r.property hJe (cofinalConstant h r)
      (fun j k hjk => ?_) x
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
      have h1 : r.val ≤ r.val * k := Nat.le_mul_of_pos_right r.val hk1
      omega
    subst hk0
    have hj_le : j ≤ r.val - 1 := by omega
    rw [pow_zero, Nat.factorial_zero, mul_one, mul_one]
    have hD_dvd : p.val ^ padicValNat p.val j.factorial ∣ j.factorial :=
      (Nat.pow_dvd_iff_le_multiplicity p.property.ne_one (Nat.factorial_ne_zero j)).mpr
        (by rw [← Nat.padicValNat_def])
    exact hD_dvd.trans ((Nat.factorial_dvd_factorial hj_le).trans (dvd_mul_right _ _))

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. If `φ_p(I)A = I J_p` at every prime
(II.1.2.1.7), the integer `(2r-2)!` clears the denominators of every rational jet `τ_r(F)`. -/
theorem clearsJets_factorization
    (hf : ∀ p : Nat.Primes, G.I.map (G.psi p.val p.property.ne_zero) = G.I * G.J p.val)
    (r : ℕ+) : U.ClearsJets N ch r (2 * r.val - 2).factorial := by
  intro x
  apply p28ii143_integral_of_local_multiples (U.polyJet r.val)
  intro p
  have hp1 : 0 < p.val - 1 := by have := p.property.two_le; omega
  have hbase : ∃ h : A, G.I = Ideal.span {h} ∧
      G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ (p.val - 1) := by
    rcases N.principal with hI | ⟨h, hh, hI⟩
    · refine ⟨0, hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, ?_⟩
      have hdp : N.d p.val = (p.val : A) := by
        have hsub : N.d p.val - (p.val : A) ∈ (⊥ : Ideal A) := by
          rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, p28ii143_residue_p N p,
            map_natCast, sub_self]
        exact sub_eq_zero.mp (Ideal.mem_bot.mp hsub)
      rw [← N.generates p.val p.property.one_lt, hdp]
      exact le_sup_left
    · refine ⟨h, hI, ?_⟩
      let π := Ideal.Quotient.mk (Ideal.span {(p.val : A)})
      have hmap : (G.J p.val).map π ≤ (G.I ^ (p.val - 1)).map π := by
        rw [p28ii143_map_J_mod_prime N p h hI hh (hf p), Ideal.map_pow, hI, Ideal.map_span,
          Set.image_singleton, ← Ideal.span_singleton_pow]
      rw [← Ideal.comap_map_quotientMk]
      exact Ideal.map_le_iff_le_comap.mp hmap
  obtain ⟨h₀, hI, hJe⟩ := hbase
  refine p28ii143_prime_local U N ch r p h₀ hI (p.val - 1) hp1 hJe (2 * r.val - 2).factorial
    (fun j k hjk => ?_) x
  have hle : j + (p.val - 1) * k + k ≤ 2 * r.val - 2 := by
    have hk_le : k ≤ (p.val - 1) * k := Nat.le_mul_of_pos_left k hp1
    omega
  have h1 := Masullo.denominatorPrimePart_dvd_factorial (∅ : Finset Unit) (fun _ => 0)
    p.property j k
  simp only [Finset.prod_empty, Finset.sum_empty, one_mul, Nat.zero_add] at h1
  exact h1.trans (Nat.factorial_dvd_factorial hle)

end Presentation
end Masullo.ADIV.AllOrders
