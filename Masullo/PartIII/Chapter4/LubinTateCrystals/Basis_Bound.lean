module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basis_Arithmetic

/-! The denominator bound of Complete, Lemma III.4.3.2.1, pp. 327–329.

At primes avoiding π at most one division factor is a nonunit. The normal
forms for its generator have distinct degrees. Clearing the other factors
and then using the radical of the ideal of clearing scalars leaves a power
of π to cancel. We cancel it using that each denominator reduces modulo π
to a power of the parameter. -/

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
local notation "Z" => (X 1 - X 0 : P)
local notation "B" => denom M v

section NormalForms
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
local notation "i" => algebraMap R K
local notation "j" => algebraMap R (Polynomial K)
local notation "Y" => (Polynomial.X : Polynomial K)

/-- The monic-division normal forms in (III.4.3.2.3), indexed by their distinct degrees. -/
private def forms (m : ℕ) (t : Polynomial K) (n : ℕ) : Polynomial K :=
  Y ^ (n % m) * t ^ (n / m)

variable (R) (m : ℕ) (t : Polynomial K)

private def normal : Submodule R (Polynomial K) :=
  Submodule.span R (Set.range (forms m t))

private theorem basis_mem (hm : 0 < m) (a b : ℕ) (ha : a < m) :
    Y ^ a * t ^ b ∈ normal R m t := by
  apply Submodule.subset_span
  refine ⟨a + m*b, ?_⟩
  rw [forms, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt ha, zero_add]

private theorem scalar_mem (r : R) {p : Polynomial K} (hp : p ∈ normal R m t) :
    j r * p ∈ normal R m t := by
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ r hp

private theorem stable (hm : 0 < m) (u : Polynomial K)
    (h : ∀ a b, a < m → u * (Y ^ a * t ^ b) ∈ normal R m t)
    {p : Polynomial K} (hp : p ∈ normal R m t) : u * p ∈ normal R m t := by
  induction hp using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨n, rfl⟩ := h'
    exact h _ _ (Nat.mod_lt _ hm)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

variable {R}

private theorem normal_adjoin (hm : 0 < m) (x d₀ : R) (ht : j d₀ * t = Y ^ m - j x)
    {p : Polynomial K} (hp : p ∈ Algebra.adjoin R ({Y, t} : Set (Polynomial K))) :
    p ∈ normal R m t := by
  have h1 : (1 : Polynomial K) ∈ normal R m t := by
    simpa only [pow_zero, one_mul] using basis_mem R m t hm 0 0 hm
  suffices ∀ u ∈ normal R m t, p * u ∈ normal R m t by
    simpa only [mul_one] using this 1 h1
  induction hp using Algebra.adjoin_induction with
  | mem z hz =>
    intro u hu
    refine stable R m t hm z ?_ hu
    intro a b ha
    rcases hz with rfl | htz
    · rw [← mul_assoc, ← pow_succ']
      rcases (show a+1 ≤ m from ha).eq_or_lt with he | hl
      · rw [he, ← sub_add_cancel (Y ^ m) (j x), ← ht, add_mul, mul_assoc, ← pow_succ']
        apply Submodule.add_mem
        · exact scalar_mem R m t _ (by
            simpa only [pow_zero, one_mul] using basis_mem R m t hm 0 (b+1) hm)
        · exact scalar_mem R m t _ (by
            simpa only [pow_zero, one_mul] using basis_mem R m t hm 0 b hm)
      exact basis_mem R m t hm _ _ hl
    · rw [Set.mem_singleton_iff.mp htz, mul_left_comm, ← pow_succ']
      exact basis_mem R m t hm _ _ ha
  | algebraMap a => exact fun _ hu ↦ scalar_mem R m t a hu
  | add a b _ _ ha hb =>
    intro u hu
    rw [add_mul]
    exact Submodule.add_mem _ (ha u hu) (hb u hu)
  | mul a b _ _ ha hb =>
    intro u hu
    rw [mul_assoc]
    exact ha _ (hb u hu)

private theorem form_degree (hm : 0 < m) (x d₀ : K) (hd : d₀ ≠ 0)
    (ht : Polynomial.C d₀ * t = Y ^ m - Polynomial.C x) (n : ℕ) :
    (forms m t n).natDegree = n ∧
      d₀ ^ (n / m) * (forms m t n).coeff n = 1 := by
  have htdeg : t.natDegree = m := by
    rw [← Polynomial.natDegree_C_mul (p := t) hd, ht, Polynomial.natDegree_X_pow_sub_C]
  have htn : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at htdeg
    omega
  have htl : d₀ * t.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_C (a := d₀), ← Polynomial.leadingCoeff_mul, ht,
      Polynomial.leadingCoeff_X_pow_sub_C hm]
  have he : (forms m t n).natDegree = n := by
    rw [forms, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ htn),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, htdeg, mul_comm, add_comm, Nat.div_add_mod]
  refine ⟨he, ?_⟩
  have hc : (forms m t n).coeff n = (forms m t n).leadingCoeff := by
    exact (congrArg (forms m t n).coeff he.symm).trans Polynomial.coeff_natDegree
  rw [hc, forms, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, one_mul,
    Polynomial.leadingCoeff_pow, ← mul_pow, htl, one_pow]

private theorem normal_bound (hi : Function.Injective i)
    (hm : 0 < m) (x d₀ : R) (hd : i d₀ ≠ 0) (ht : j d₀ * t = Y ^ m - j x)
    {p : Polynomial K} (hp : p ∈ Algebra.adjoin R ({Y, t} : Set (Polynomial K)))
    (n : ℕ) (hn : ∀ k, n < k → p.coeff k = 0) :
    ∃ a : R, i a = i d₀ ^ (n / m) * p.coeff n := by
  have hdeg := form_degree m t hm (i x) (i d₀) hd ht
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (normal_adjoin m t hm x d₀ ht hp)
  have he (k : ℕ) (hk : ∀ u ∈ f.support, u ≤ k) :
      (f.sum fun u a ↦ a • forms m t u).coeff k = i (f k) * (forms m t k).coeff k := by
    simp only [Finsupp.sum, Polynomial.finsetSum_coeff, Algebra.smul_def,
      Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
    apply Finset.sum_eq_single
    · intro u hu hne
      have hlt : (forms m t u).natDegree < k := (hdeg u).1.trans_lt (lt_of_le_of_ne (hk u hu) hne)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro hk'
      rw [Finsupp.notMem_support_iff.mp hk', map_zero, zero_mul]
  have hmax (k : ℕ) (hk : ∀ u ∈ f.support, u ≤ k) :
      i d₀ ^ (k / m) * (f.sum fun u a ↦ a • forms m t u).coeff k = i (f k) := by
    rw [he k hk, mul_left_comm, (hdeg k).2, mul_one]
  refine ⟨f n, (hmax n ?_).symm⟩
  intro u hu
  let k := f.support.max' ⟨u, hu⟩
  refine (Finset.le_max' _ _ hu).trans ?_
  by_contra! h
  have hz := hmax k fun a ha ↦ Finset.le_max' _ _ ha
  rw [hn k h, mul_zero, ← map_zero i] at hz
  exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ ⟨u, hu⟩) (hi hz.symm)

end NormalForms

section Cancellation

private theorem cancel_factor (j : ℕ) (a : S) (ha : ϖ ∣ d (j+1) * a) : ϖ ∣ a := by
  have hh : ∃ r : ℕ, ϖ ∣ d (j+1) - PowerSeries.X ^ r := by
    clear ha
    induction j with
    | zero =>
      obtain ⟨u, hu, _⟩ := first_decomp M v
      exact ⟨Q-1, u, by rw [hu, add_sub_cancel_left]⟩
    | succ j ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r * Q, ?_⟩
      rw [← shift, pow_mul, ← sub_add_sub_cancel _ (d (j+1) ^ Q)]
      exact dvd_add (frob_sub M v _) (hr.trans (sub_dvd_pow_sub_pow _ _ _))
  obtain ⟨r, hr⟩ := hh
  have h := dvd_sub ha (dvd_mul_of_dvd_left hr a)
  rw [sub_mul, sub_sub_cancel] at h
  clear hr
  induction r with
  | zero => rwa [pow_zero, one_mul] at h
  | succ r ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    obtain ⟨b, hb⟩ := h
    have hz := congrArg PowerSeries.constantCoeff hb
    simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul, PowerSeries.constantCoeff_C] at hz
    obtain ⟨b', rfl⟩ := PowerSeries.X_dvd_iff.mpr
      ((mul_eq_zero.mp hz.symm).resolve_left (pi_ne v c))
    rw [mul_left_comm ϖ] at hb
    exact ⟨b', PowerSeries.X_mul_cancel hb⟩

private theorem denoms_rep {p : P} (hp : p ∈ primeDenoms M v (Fin 2)) :
    ∃ s : S, C s = p ∧ (∀ a : S, ϖ ∣ s * a → ϖ ∣ a) := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    exact ⟨_, rfl, cancel_factor M v j⟩
  | one => exact ⟨1, map_one _, fun a ha ↦ by rwa [one_mul] at ha⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, rfl, hs⟩ := ha
    obtain ⟨t, rfl, ht⟩ := hb
    exact ⟨s*t, map_mul _ _ _, fun a ha ↦ ht a (hs _ (by rwa [← mul_assoc]))⟩

private theorem different_factors (m : Ideal S) (hn : ϖ ∉ m)
    {i j : ℕ} (hi : d (i+1) ∈ m) (hj : d (j+1) ∈ m) : i = j := by
  suffices ∀ a b : ℕ, a < b → d (a+1) ∈ m → d (b+1) ∈ m → False by
    exact le_antisymm (le_of_not_gt fun h ↦ this _ _ h hj hi)
      (le_of_not_gt fun h ↦ this _ _ h hi hj)
  intro a b hab ha hb
  have hiso : M.iteratedIsogeny v b ∈ m := by
    rw [M.iteratedIsogeny_eq_X_mul_prod_divisionFactor]
    exact Ideal.mul_mem_left _ _ (m.mem_of_dvd
      (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hab⟩)) ha)
  have hd : M.iteratedIsogeny v b ∣ d (b+1) - PowerSeries.C (d (b+1)).constantCoeff := by
    let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ b)).toRingHom
    let f := (M.firstDivisionFactor v).map σ
    obtain ⟨z, hz⟩ : PowerSeries.X ∣ f - PowerSeries.C f.constantCoeff :=
      PowerSeries.X_dvd_iff.mpr (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
    have h0 : (M.iteratedIsogeny v b).constantCoeff = 0 := by
      rw [M.iteratedIsogeny_eq_idealHom]
      exact (M.idealHom _).zero_constantCoeff
    have he := congrArg (PowerSeries.substAlgHom
      (PowerSeries.HasSubst.of_constantCoeff_zero' h0)) hz
    rw [map_sub, map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_X
      (.of_constantCoeff_zero' h0), PowerSeries.subst_C] at he
    rw [M.divisionFactor_succ_eq_subst, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' h0]
    exact ⟨_, he⟩
  have hc := m.sub_mem hb (m.mem_of_dvd hd hiso)
  rw [sub_sub_cancel] at hc
  exact hn (m.mem_of_dvd (map_dvd PowerSeries.C (factor_assoc M v b).dvd) hc)

end Cancellation

local notation "R₀" => MvPolynomial Unit S
local notation "K₀" => FractionRing R₀
local notation "ι₀" => algebraMap R₀ K₀
local notation "L" => Localization (primeDenoms M v (Fin 2))
local notation "A" => algebraMap P L
local notation "Y" => (Polynomial.X : Polynomial K₀)

private def integral (z : K₀) : Ideal S where
  carrier := {s | ∃ a : R₀, ι₀ a = ι₀ (C s) * z}
  zero_mem' := ⟨0, by rw [map_zero, map_zero, map_zero, zero_mul]⟩
  add_mem' := by
    rintro s t ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add, add_mul]⟩
  smul_mem' := by
    rintro s t ⟨a, ha⟩
    exact ⟨C s * a, by rw [map_mul, ha, smul_eq_mul, map_mul, map_mul, mul_assoc]⟩

private theorem cancel_integral (z : K₀) (s : S)
    (hs : ∀ a : S, ϖ ∣ s * a → ϖ ∣ a) (hz : s ∈ integral z) (h : ϖ ∈ integral z) :
    (1 : S) ∈ integral z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hz
  have he : C s * a = C ϖ * b := by
    apply IsFractionRing.injective R₀ K₀
    rw [map_mul, ha, map_mul, hb, mul_left_comm]
  have hd : C ϖ ∣ a := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro u
    apply hs
    rw [← coeff_C_mul, he, coeff_C_mul]
    exact dvd_mul_right _ _
  obtain ⟨a', rfl⟩ := hd
  rw [map_mul] at ha
  have hne : ι₀ (C ϖ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R₀ K₀)).mpr <|
      (map_ne_zero_iff _ (C_injective Unit S)).mpr <|
        (map_ne_zero_iff _ PowerSeries.C_injective).mpr (pi_ne v c)
  exact ⟨a', by rw [map_one, map_one, one_mul]; exact mul_left_cancel₀ hne ha⟩

section Away

local notation "j₀" => algebraMap R₀ (Polynomial K₀)
local notation "σ" => locFrobenius M v (Fin 2)
local notation "x₀" => (X () : R₀)
local notation "I" => (Ideal.span {C PowerSeries.X, Z} : Ideal P)

private def clearAway (m : Ideal S) (hm : m.IsPrime) (U : Subalgebra R₀ (Polynomial K₀)) :
    Subalgebra R₀ (Polynomial K₀) where
  carrier := {z | ∃ s : S, s ∉ m ∧ j₀ (C s) * z ∈ U}
  algebraMap_mem' a := ⟨1, hm.one_notMem, U.mul_mem (U.algebraMap_mem _) (U.algebraMap_mem _)⟩
  zero_mem' := ⟨1, hm.one_notMem, U.mul_mem (U.algebraMap_mem _) U.zero_mem⟩
  one_mem' := ⟨1, hm.one_notMem, U.mul_mem (U.algebraMap_mem _) U.one_mem⟩
  add_mem' := by
    rintro z w ⟨s, hs, hz⟩ ⟨t, ht, hw⟩
    refine ⟨s*t, hm.mul_notMem hs ht, ?_⟩
    rw [map_mul, map_mul, mul_add, mul_assoc, mul_left_comm, mul_assoc]
    exact U.add_mem (U.mul_mem (U.algebraMap_mem _) hz) (U.mul_mem (U.algebraMap_mem _) hw)
  mul_mem' := by
    rintro z w ⟨s, hs, hz⟩ ⟨t, ht, hw⟩
    refine ⟨s*t, hm.mul_notMem hs ht, ?_⟩
    rw [map_mul, map_mul, mul_mul_mul_comm]
    exact U.mul_mem hz hw

private theorem clearAway_cancel {m : Ideal S} {hm : m.IsPrime}
    {U : Subalgebra R₀ (Polynomial K₀)} {s : S} (hs : s ∉ m)
    {z : Polynomial K₀} (hz : j₀ (C s) * z ∈ clearAway m hm U) : z ∈ clearAway m hm U := by
  obtain ⟨t, ht, h⟩ := hz
  exact ⟨t*s, hm.mul_notMem ht hs, by rw [map_mul, map_mul, mul_assoc]; exact h⟩

private def Evaluates (f : L →+* Polynomial K₀) : Prop :=
  (∀ a : S, f (A (C a)) = j₀ (C a)) ∧ f (A (X 0)) = j₀ x₀ ∧ f (A (X 1)) = Y

private theorem eval_mem (f : L →+* Polynomial K₀) (hf : Evaluates M v f) (U : Subalgebra R₀ (Polynomial K₀))
    (hy : Y ∈ U) (p : P) : f (A p) ∈ U := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [hf.1]; exact U.algebraMap_mem _
  | add p q hp hq => rw [map_add, map_add]; exact U.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    apply U.mul_mem hp
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 by rfl, hf.2.1]
      exact U.algebraMap_mem _
    · exact hf.2.2.symm ▸ hy

private theorem lift_pow (k : ℕ) (p : P) : (σ ^ k) (A p) = A ((Ψ ^ k) p) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ', pow_succ' Ψ]
    change σ ((σ ^ k) (A p)) = A (Ψ ((Ψ ^ k) p))
    rw [ih, locFrobenius, IsLocalization.map_eq]

private theorem lift_factor (k : ℕ) : (Ψ ^ k) (C (d 1)) = C (d (k+1)) := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ']
    change Ψ ((Ψ ^ k) _) = _
    rw [ih, frob_C, shift]

private theorem lift_pi (k : ℕ) :
    ∃ s : S, (Ψ ^ k) (C ϖ) = C s ∧ s ∣ ϖ := by
  have he : (Ψ ^ k) (C ϖ) = C ((φ ^ k) ϖ) := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ' φ]
      change Ψ ((Ψ ^ k) _) = C (φ ((φ ^ k) _))
      rw [ih, frob_C]
  refine ⟨_, he, ?_⟩
  have h : ∀ a : S, (φ ^ k) (PowerSeries.C a.constantCoeff) =
      PowerSeries.C ((φ ^ k) a).constantCoeff := by
    intro a
    obtain ⟨z, hz⟩ : PowerSeries.X ∣ a - PowerSeries.C a.constantCoeff :=
      PowerSeries.X_dvd_iff.mpr (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
    have hc := congrArg PowerSeries.constantCoeff (congrArg (φ ^ k) hz)
    rw [map_sub, map_mul, M.globalFrobenius_pow_X, M.iteratedIsogeny_eq_X_mul_prod_divisionFactor,
      map_sub, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_mul,
      sub_eq_zero] at hc
    rw [hc]
    generalize a.constantCoeff = b
    clear hc hz he
    induction k generalizing b with
    | zero => rw [pow_zero]; exact (congrArg PowerSeries.C (PowerSeries.constantCoeff_C b)).symm
    | succ k ih =>
      rw [pow_succ]
      change (φ ^ k) (φ _) = PowerSeries.C ((φ ^ k) (φ _)).constantCoeff
      rw [M.globalFrobenius_C]
      exact ih _
  have hc := h (M.firstDivisionFactor v)
  rw [M.firstDivisionFactor_constantCoeff] at hc
  rw [hc]
  exact map_dvd PowerSeries.C (factor_assoc M v k).dvd

private theorem lift_Z (k : ℕ) : (Ψ ^ k) Z = X 1 ^ (Q ^ k) - X 0 ^ (Q ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_one, pow_one]; rfl
  | succ k ih =>
    rw [pow_succ']
    change Ψ ((Ψ ^ k) Z) = _
    rw [ih, map_sub, map_pow, map_pow, frob_X, frob_X, ← pow_mul, ← pow_mul, pow_succ']

private theorem fraction_eq (p : P) :
    A (C (d 1)) * primeFraction M v p = A (Ψ p) := by
  rw [primeFraction, Localization.mk_eq_mk'_apply, mul_comm]
  exact IsLocalization.mk'_spec _ _ _

private theorem iter_frac (f : L →+* Polynomial K₀) (hf : Evaluates M v f) (k : ℕ) :
    j₀ (C (d (k+1))) * f ((σ ^ k) (primeFraction M v Z)) =
      Y ^ (Q ^ (k+1)) - j₀ (x₀ ^ (Q ^ (k+1))) := by
  have h := congrArg f (congrArg (σ ^ k) (fraction_eq M v Z))
  rw [map_mul, lift_pow, lift_factor, lift_pow, map_mul, hf.1] at h
  have he : (Ψ ^ k) (Ψ Z) = (Ψ ^ (k+1)) Z := by rw [pow_succ]; rfl
  rwa [he, lift_Z, map_sub, map_pow, map_pow, map_sub, map_pow, map_pow,
    hf.2.1, hf.2.2, ← map_pow j₀] at h

-- Test all Frobenius iterates at once. The defining divided Frobenius
-- relation then gives stability because every conjugate of π avoids m.
private theorem prime_mem (f : L →+* Polynomial K₀) (hf : Evaluates M v f) (m : Ideal S) (hm : m.IsPrime) (hn : ϖ ∉ m)
    (U : Subalgebra R₀ (Polynomial K₀)) (hy : Y ∈ U)
    (ht : ∀ k : ℕ, f ((σ ^ k) (primeFraction M v Z)) ∈ clearAway m hm U)
    {z : L} (hz : z ∈ primeEnvelope M v I) : f z ∈ clearAway m hm U := by
  let D := clearAway m hm U
  have hall (u : P) (k : ℕ) : f ((σ ^ k) (A u)) ∈ D := by
    rw [lift_pow]
    exact ⟨1, hm.one_notMem, U.mul_mem (U.algebraMap_mem _) (eval_mem M v f hf _ hy _)⟩
  let T : Subalgebra P L := {
    carrier := {u | ∀ k : ℕ, f ((σ ^ k) u) ∈ D}
    algebraMap_mem' := hall
    zero_mem' := fun k ↦ by rw [map_zero, map_zero]; exact D.zero_mem
    one_mem' := fun k ↦ by rw [map_one, map_one]; exact D.one_mem
    add_mem' := fun {a b} ha hb k ↦ by rw [map_add, map_add]; exact D.add_mem (ha k) (hb k)
    mul_mem' := fun {a b} ha hb k ↦ by rw [map_mul, map_mul]; exact D.mul_mem (ha k) (hb k) }
  have hle : primeEnvelope M v I ≤ T := by
    refine sInf_le ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hp
      have he : primeFraction M v (a * C PowerSeries.X + b * Z) =
          A (Ψ a * C PowerSeries.X) + A (Ψ b) * primeFraction M v Z := by
        have hu : IsUnit (A (C (d 1))) := IsLocalization.map_units L
          (⟨C (d 1), Submonoid.subset_closure ⟨0, rfl⟩⟩ : primeDenoms M v (Fin 2))
        apply hu.mul_right_inj.mp
        rw [fraction_eq, mul_add, mul_left_comm _ (A (Ψ b)), fraction_eq, ← map_mul,
          ← map_mul, ← map_add, map_add Ψ, map_mul Ψ, map_mul Ψ, frob_C, frob_h,
          map_mul, ← mul_assoc, mul_comm (C (d 1))]
      rw [he]
      exact T.add_mem (T.algebraMap_mem _) (T.mul_mem (T.algebraMap_mem _) ht)
    · intro u hu
      change ∀ k : ℕ, f ((σ ^ k) (dividedFrobenius M v (Fin 2) u)) ∈ D
      intro k
      obtain ⟨s, hs, hdiv⟩ := lift_pi M v k
      apply clearAway_cancel (s := s) (fun h ↦ hn (m.mem_of_dvd hdiv h))
      have he : A (C ϖ) * dividedFrobenius M v (Fin 2) u = σ u - u ^ Q :=
        (existsUnique_dividedFrobenius M v (Fin 2) u).exists.choose_spec
      have hx := congrArg f (congrArg (σ ^ k) he)
      rw [map_mul, lift_pow, hs, map_mul, hf.1, map_sub, map_pow, map_sub, map_pow] at hx
      rw [hx]
      have hw : f ((σ ^ k) (σ u)) ∈ D := by
        have hw := (show ∀ l : ℕ, f ((σ ^ l) u) ∈ D from hu) (k+1)
        rw [pow_succ] at hw
        exact hw
      exact D.sub_mem hw (D.pow_mem (hu k) _)
  have he := (show ∀ k : ℕ, f ((σ ^ k) z) ∈ D from hle hz) 0
  rw [pow_zero] at he
  exact he

private theorem away_bound (f : L →+* Polynomial K₀) (hf : Evaluates M v f)
    (z : L) (hz : z ∈ primeEnvelope M v I) (n : ℕ)
    (hn : ∀ k, n < k → (f z).coeff k = 0) :
    ϖ ∈ (integral (ι₀ (C (B n)) * (f z).coeff n)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro m ⟨hle, hm⟩
  by_contra hπ
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ k, k ≠ j → d (k+1) ∉ m := by
    by_cases h : ∃ k, d (k+1) ∈ m
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun k hk hk' ↦ hk (different_factors M v m hπ hk' hj)⟩
    exact ⟨0, fun k _ hk ↦ h ⟨k, hk⟩⟩
  let t := fun k : ℕ ↦ f ((σ ^ k) (primeFraction M v Z))
  let U := Algebra.adjoin R₀ ({Y, t j} : Set (Polynomial K₀))
  have hy : Y ∈ U := Algebra.subset_adjoin (Set.mem_insert _ _)
  have ht (k : ℕ) : t k ∈ clearAway m hm U := by
    by_cases h : k = j
    · subst k
      exact ⟨1, hm.one_notMem, U.mul_mem (U.algebraMap_mem _)
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))⟩
    refine ⟨_, hj k h, ?_⟩
    rw [show j₀ (C (d (k+1))) * t k = _ from iter_frac M v f hf k]
    exact U.sub_mem (U.pow_mem hy _) (U.algebraMap_mem _)
  obtain ⟨s, hs, hu⟩ := prime_mem M v f hf m hm hπ U hy ht hz
  have hcoeff (k : ℕ) : (j₀ (C s) * f z).coeff k = ι₀ (C s) * (f z).coeff k :=
    Polynomial.coeff_C_mul _
  have hd : ι₀ (C (d (j+1))) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective R₀ K₀), map_ne_zero_iff _ (C_injective Unit S)]
    intro he
    have hx := (factor_assoc M v j).dvd
    rw [he, map_zero, zero_dvd_iff] at hx
    exact pi_ne v c hx
  have hq := q_gt v
  obtain ⟨a, ha⟩ := normal_bound (Q^(j+1)) (t j) (IsFractionRing.injective R₀ K₀)
    (pow_pos (by omega) _) (x₀ ^ (Q^(j+1))) (C (d (j+1))) hd (iter_frac M v f hf j) hu n
    (fun k hk ↦ by rw [hcoeff, hn k hk, mul_zero])
  obtain ⟨b, hb⟩ := factor_dvd M v j n
  apply hs
  apply hle
  refine ⟨C b * a, ?_⟩
  rw [map_mul, ha, hcoeff, hb, map_mul, map_pow C, map_mul, map_pow ι₀]
  ring

private theorem eval_coeff (f : L →+* Polynomial K₀) (hf : Evaluates M v f)
    (p : P) (n : ℕ) : ∃ a : R₀, ι₀ a = (f (A p)).coeff n := by
  let U : Subalgebra R₀ (Polynomial K₀) :=
    (Polynomial.mapAlgHom (Algebra.ofId R₀ K₀)).range
  have hy : Y ∈ U := ⟨Polynomial.X, Polynomial.map_X _⟩
  obtain ⟨q, hq⟩ := eval_mem M v f hf _ hy p
  rw [← hq]
  exact ⟨q.coeff n, (Polynomial.coeff_map ι₀ _).symm⟩

/-- Paper: Complete Lemma III.4.3.2.1, (III.4.3.2.3), p. 327. At a single place, the
leading coefficient in degree at most n is cleared by the single-place factorial. -/
theorem prime_bound (f : L →+* Polynomial K₀)
    (hC : ∀ a : S, f (A (C a)) = j₀ (C a)) (hX : f (A (X 0)) = j₀ x₀) (hY : f (A (X 1)) = Y)
    (z : L) (hz : z ∈ primeEnvelope M v I) (n : ℕ)
    (hn : ∀ k, n < k → (f z).coeff k = 0) :
    ∃ a : R₀, ι₀ a = ι₀ (C (B n)) * (f z).coeff n := by
  have hf : Evaluates M v f := ⟨hC, hX, hY⟩
  let y := ι₀ (C (B n)) * (f z).coeff n
  obtain ⟨⟨p, u⟩, hp⟩ := IsLocalization.surj (primeDenoms M v (Fin 2)) z
  obtain ⟨s, hs, hc⟩ := denoms_rep M v u.property
  have h : s ∈ integral y := by
    obtain ⟨a, ha⟩ := eval_coeff M v f hf p n
    have he := congrArg f hp
    rw [← hs, map_mul, hC, mul_comm] at he
    refine ⟨C (B n) * a, ?_⟩
    rw [map_mul, ha, ← he, Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
    exact mul_left_comm _ _ _
  obtain ⟨r, hr⟩ := Ideal.mem_radical_iff.mp (away_bound M v f hf z hz n hn)
  have aux : ∀ r : ℕ, ϖ ^ r ∈ integral y → (1 : S) ∈ integral y := by
    intro l
    induction l with
    | zero => rw [pow_zero]; exact id
    | succ l ih =>
      intro hπ
      rw [pow_succ] at hπ
      apply ih
      have h' : ϖ ∈ integral (ι₀ (C (ϖ ^ l)) * y) := by
        obtain ⟨a, ha⟩ := hπ
        exact ⟨a, by rw [ha, map_mul, map_mul, mul_comm _ (ι₀ (C ϖ)), mul_assoc]⟩
      have hs' : s ∈ integral (ι₀ (C (ϖ ^ l)) * y) := by
        obtain ⟨a, ha⟩ := h
        exact ⟨C (ϖ ^ l)*a, by rw [map_mul, ha, mul_left_comm]⟩
      obtain ⟨a, ha⟩ := cancel_integral v _ s hc hs' h'
      rw [map_one, map_one, one_mul] at ha
      exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := aux r hr
  rw [map_one, map_one, one_mul] at ha
  exact ⟨a, ha⟩

end Away
end Masullo.ADIII.LTCrystals.DividedLine
