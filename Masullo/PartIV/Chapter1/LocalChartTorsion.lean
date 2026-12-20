module

public import Masullo.PartIV.Chapter1.LocalChartAlgebra
import Masullo.PartIV.Chapter1.LocalChartTorsion_Imports

/-! Complete IV.1.4 (2026-12-13), the local puncture and extension across logarithm zeros (pp. 385–387). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

variable {v : ChartPlace H}

namespace LocalChart

/-- Paper: Complete IV.1.4.2, p. 386. Representation of the chart by a
test of the division tower. The functions t^(1/p^n) and V are identified
in the Laurent coordinates, including after finite scalar extension. -/
structure ChartPoint (T : TowerParameter v M) {D : CoeffField v} {B : Band}
    (A : LaurentChart D B) where
  pt : PuncturedTowerPoint M.action A.test
  toV : v.w.adicCompletionIntegers H →+* A.test.carrier
  continuous : Continuous toV
  plus : ∀ b, toV b ∈ A.test.plus
  commutes : toV.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = A.test.algebraMapB
  constants : ∀ b i, A.coeff (toV b) i = if i.val = 0 then
    algebraMap (v.w.adicCompletion H) D.L b else 0
  roots : ∀ n i, A.coeff (T.root ⟨⟨A.test, pt⟩, toV, continuous, plus, commutes⟩ n) i =
    if i.val = (rootIndex v.p n).val then 1 else 0

variable {T : TowerParameter v M} {D : CoeffField v} {B : Band} {A : LaurentChart D B}

/-- Paper: Complete IV.1.4.2, p. 386. The morphism from the chart to X. -/
@[expose] def ChartPoint.testOverV (x : ChartPoint T A) : IntegralLocalTest M v.w :=
  ⟨⟨A.test, x.pt⟩, x.toV, x.continuous, x.plus, x.commutes⟩

/-- Paper: Complete IV.1.4.2, p. 386. The rational inequalities on a test
are imposed in its chosen plus ring. The divisors in the mixed band are units. -/
@[expose] def Factors (T : TowerParameter v M) (W : IntegralLocalTest M v.w) : Band → Prop
  | .integral N _ => ∃ b ∈ W.test.plus, W.toV v.π = T.root W 0 ^ N * b
  | .mixed l r _ _ => IsUnit (W.toV v.π) ∧
      (∃ b ∈ W.test.plus, W.toV v.π ^ l.den = T.root W 0 ^ l.num.toNat * b) ∧
      (∃ b ∈ W.test.plus, T.root W 0 ^ r.num.toNat = W.toV v.π ^ r.den * b)

section Monomials

private theorem exists_monomial (Z : LaurentChart D B) (j : exponents v.p) (b : D.L)
    (hb : ∀ N hN, B = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D a B := by
    cases B with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (k : exponents v.p) (hk : k ≠ j) : A.coeff f k * A.coeff g (i - k) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j k : exponents v.p} {b c : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = k then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + k then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm k j, mul_ite, mul_zero]

private theorem monomial_pow {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (n : ℕ) :
    ∀ i : exponents v.p, A.coeff (f ^ n) i = if i = n • j then b ^ n else 0 := by
  induction n with
  | zero =>
    intro i
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [pow_zero, zero_nsmul, hi] using A.one i
  | succ n ih =>
    intro i
    simp only [pow_succ, monomial_mul ih hf, succ_nsmul]

private theorem monomial_bound {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    {r c : ℚ} (h : -c ≤ weight D r j b) : BoundedAt D r c (A.coeff f) := by
  intro i hi
  have hij : i = j := by
    by_contra hn
    exact hi ((hf i).trans (ite_eq_right hn))
  subst i
  rwa [hf, ite_eq_left rfl]

private theorem mem_plus_of_bound {f : A.test.carrier} (hf : B.bound D (A.coeff f) 0) :
    f ∈ A.test.plus := by
  have hp : 0 < (v.p : ℝ) := by exact_mod_cast v.prime.pos
  rw [A.plus, Huber.mem_powerBoundedSubring, Huber.isPowerBounded_iff, Huber.isBounded_iff]
  intro U hU
  obtain ⟨c, hc⟩ := (A.topology U).mp hU
  let δ := (v.p : ℝ) ^ (c : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hp _
  cases B with
  | integral N hN =>
    obtain ⟨q, hq, hq'⟩ := A.gauss N rfl
    have hf' : q f ≤ 1 := by simpa only [Rat.cast_zero, Real.rpow_zero] using (hq' f 0).mpr hf
    refine ⟨{y | q y < δ}, hq.continuousAt.preimage_mem_nhds (by
      rw [map_zero]; exact Iio_mem_nhds hδ), ?_⟩
    rintro _ ⟨y, hy, _, ⟨n, rfl⟩, rfl⟩
    apply hc _ ((hq' _ c).mp ?_)
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (apply_nonneg q _) (pow_le_one₀ (apply_nonneg q _) hf')).trans
      (le_of_lt hy)
  | mixed a b ha hab =>
    obtain ⟨q, hq, hq'⟩ := A.gauss a (Or.inl rfl)
    obtain ⟨r, hr, hr'⟩ := A.gauss b (Or.inr rfl)
    have hqf : q f ≤ 1 := by simpa only [Rat.cast_zero, Real.rpow_zero] using (hq' f 0).mpr hf.1
    have hrf : r f ≤ 1 := by simpa only [Rat.cast_zero, Real.rpow_zero] using (hr' f 0).mpr hf.2
    refine ⟨{y | q y < δ} ∩ {y | r y < δ}, Filter.inter_mem
      (hq.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Iio_mem_nhds hδ))
      (hr.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Iio_mem_nhds hδ)), ?_⟩
    rintro _ ⟨y, hy, _, ⟨n, rfl⟩, rfl⟩
    apply hc _ ⟨(hq' _ c).mp ?_, (hr' _ c).mp ?_⟩
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (apply_nonneg q _) (pow_le_one₀ (apply_nonneg q _) hqf)).trans
        (le_of_lt hy.1)
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (apply_nonneg r _) (pow_le_one₀ (apply_nonneg r _) hrf)).trans
        (le_of_lt hy.2)

private theorem coeff_uniformizer {x : ChartPoint T A} (i : exponents v.p) :
    A.coeff (x.toV v.π) i = if i = 0 then algebraMap (v.w.adicCompletion H) D.L v.π else 0 := by
  have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  simpa only [hi] using x.constants v.π i

private theorem coeff_parameter {x : ChartPoint T A} (i : exponents v.p) :
    A.coeff (T.root x.testOverV 0) i = if i = rootIndex v.p 0 then 1 else 0 := by
  have hi : i.val = (rootIndex v.p 0).val ↔ i = rootIndex v.p 0 :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  simpa only [ChartPoint.testOverV, hi] using x.roots 0 i

private theorem ord_power (b : D.L) (n : ℕ) : ord D (b ^ n) = (n : ℚ) * ord D b := by
  simp only [ord, map_pow, WithZero.log_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

private theorem ord_inverse (b : D.L) : ord D b⁻¹ = -ord D b := by
  simp only [ord, map_inv₀, WithZero.log_inv, Int.cast_neg, neg_neg, neg_div]

private theorem num_eq_mul_den {q : ℚ} (hq : 0 ≤ q) : (q.num.toNat : ℚ) = q * q.den := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  exact (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den

private theorem mul_seminorm_lt_one {R : Type*} [CommRing R] [TopologicalSpace R]
    (s : MulRingSeminorm R) (hs : Continuous s) {a : R} (ha : IsTopologicallyNilpotent a) :
    s a < 1 := by
  have h : Filter.Tendsto (fun n : ℕ ↦ s a ^ n) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, map_zero, map_pow] using (hs.tendsto 0).comp ha
  obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
  by_contra! h'
  exact (not_lt_of_ge (one_le_pow₀ h')) hn

private theorem chart_pi_isUnit {a b : ℚ} {ha : 0 < a} {hab : a < b}
    {A : LaurentChart D (.mixed a b ha hab)} (x : ChartPoint T A) :
    IsUnit (x.toV v.π) := by
  let p : D.L := algebraMap (v.w.adicCompletion H) D.L v.π
  have hp : p ≠ 0 := by
    intro h
    have h' : (v.π : v.w.adicCompletion H) = 0 :=
      (algebraMap (v.w.adicCompletion H) D.L).injective (h.trans (map_zero _).symm)
    have hv := v.uniformizer
    rw [h', map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  obtain ⟨f, hf⟩ := exists_monomial A 0 p⁻¹ (by intro _ _ h; cases h)
  have he : x.toV v.π * f = 1 := A.ext fun i ↦ by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp only [monomial_mul (coeff_uniformizer (x := x)) hf, zero_add, A.one, hi]
    exact congrArg (fun a : D.L ↦ if i = 0 then a else 0) (mul_inv_cancel₀ hp)
  exact isUnit_iff_exists_inv.mpr ⟨f, he⟩

private theorem chart_factors (x : ChartPoint T A) : Factors T x.testOverV B := by
  let t : A.test.carrier := T.root x.testOverV 0
  let s := rootIndex v.p 0
  let b : D.L := algebraMap (v.w.adicCompletion H) D.L v.π
  have hb : b ≠ 0 := by
    have hπ : (v.π : v.w.adicCompletion H) ≠ 0 := by
      intro h
      have hv := v.uniformizer
      rw [h, map_zero] at hv
      exact WithZero.exp_ne_zero hv.symm
    exact (map_ne_zero_iff _ ((algebraMap (v.w.adicCompletion H) D.L).injective)).mpr hπ
  have hs : s.val = 1 := by simp only [s, rootIndex, pow_zero, inv_one]
  have hbo : ord D b = 1 := ord_pi D
  have hπcoeff (i : exponents v.p) :
      A.coeff (x.toV v.π) i = if i = 0 then b else 0 := coeff_uniformizer i
  have htcoeff (i : exponents v.p) : A.coeff t i = if i = s then 1 else 0 := coeff_parameter i
  cases B with
  | integral N hN =>
    obtain ⟨f, hf⟩ := exists_monomial A (-(N • s)) b
      (fun _ _ _ ↦ (integral_iff D _ hb).mpr (by rw [hbo]; norm_num))
    have hf' : f ∈ A.test.plus := mem_plus_of_bound (monomial_bound hf (by
      simp only [weight, hbo, mul_one, neg_zero, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul,
        nsmul_eq_mul, hs, neg_add_cancel, le_refl]))
    have hmul : t ^ N * f = x.toV v.π := A.ext fun i ↦ by
      simp only [monomial_mul (monomial_pow htcoeff N) hf, add_neg_cancel,
        one_pow, one_mul, hπcoeff]
    exact ⟨f, hf', hmul.symm⟩
  | mixed l r hl hlr =>
    obtain ⟨f, hf⟩ := exists_monomial A (-(l.num.toNat • s)) (b ^ l.den) (by
      intro _ _ h; cases h)
    obtain ⟨g, hg⟩ := exists_monomial A (r.num.toNat • s) (b⁻¹ ^ r.den) (by
      intro _ _ h; cases h)
    have hf_weight (q : ℚ) (hq : l ≤ q) :
        0 ≤ weight D q (-(l.num.toNat • s)) (b ^ l.den) := by
      simp only [weight, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul, nsmul_eq_mul, hs, mul_one,
        ord_power, hbo, num_eq_mul_den hl.le]
      linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ (l.den : ℚ) by positivity)]
    have hg_weight (q : ℚ) (hq : q ≤ r) :
        0 ≤ weight D q (r.num.toNat • s) (b⁻¹ ^ r.den) := by
      simp only [weight, AddSubgroup.coe_nsmul, nsmul_eq_mul, hs, mul_one,
        ord_power, ord_inverse, hbo, num_eq_mul_den (hl.trans hlr).le]
      linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ (r.den : ℚ) by positivity)]
    have hf' : f ∈ A.test.plus := mem_plus_of_bound
      ⟨monomial_bound hf (by simpa only [neg_zero] using hf_weight l le_rfl),
        monomial_bound hf (by simpa only [neg_zero] using hf_weight r hlr.le)⟩
    have hg' : g ∈ A.test.plus := mem_plus_of_bound
      ⟨monomial_bound hg (by simpa only [neg_zero] using hg_weight l hlr.le),
        monomial_bound hg (by simpa only [neg_zero] using hg_weight r le_rfl)⟩
    have hmul₁ : t ^ l.num.toNat * f = x.toV v.π ^ l.den := A.ext fun i ↦ by
      simp only [monomial_mul (monomial_pow htcoeff _) hf, add_neg_cancel,
        one_pow, one_mul, monomial_pow hπcoeff, nsmul_zero]
    have hmul₂ : x.toV v.π ^ r.den * g = t ^ r.num.toNat := A.ext fun i ↦ by
      simp only [monomial_mul (monomial_pow hπcoeff _) hg, monomial_pow htcoeff,
        nsmul_zero, zero_add, ← mul_pow, mul_inv_cancel₀ hb, one_pow]
    exact ⟨chart_pi_isUnit x, ⟨f, hf', hmul₁.symm⟩, ⟨g, hg', hmul₂.symm⟩⟩

end Monomials

section ChartMonomials

private theorem monomial_top_nil {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hw : ∀ r, 0 < r → 0 < weight D r j b) : IsTopologicallyNilpotent f := by
  intro U hU
  obtain ⟨c, hc⟩ := (A.topology U).mp hU
  have he (r : ℚ) (hr : 0 < r) :
      ∀ᶠ n : ℕ in Filter.atTop, BoundedAt D r c (A.coeff (f ^ n)) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (-c / weight D r j b)
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    apply monomial_bound (monomial_pow hf n)
    have h : -c ≤ n * weight D r j b :=
      ((div_lt_iff₀ (hw r hr)).mp (hk.trans_le (Nat.cast_le.mpr hn))).le
    simp only [weight, AddSubgroup.coe_nsmul, nsmul_eq_mul, ord_power] at h ⊢
    nlinarith only [h]
  apply Filter.mem_map.mpr
  cases B with
  | integral N hN =>
    filter_upwards [he N (by exact_mod_cast zero_lt_one.trans hN)] with n hn
    exact hc _ hn
  | mixed l r hl hlr =>
    filter_upwards [he l hl, he r (hl.trans hlr)] with n hn hn'
    exact hc _ ⟨hn, hn'⟩

private theorem continuous_V (f : v.w.adicCompletionIntegers H →+* A.test.carrier)
    (hp : ∀ b, f b ∈ A.test.plus) (hπ : IsTopologicallyNilpotent (f v.π)) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero]
  intro U hU
  have hb := Huber.IsUniform.isBounded_powerBoundedSubring.subset A.test.le_powerBounded
  obtain ⟨W, hW, hmul⟩ := Huber.isBounded_iff.mp hb U hU
  obtain ⟨n, hn⟩ := (hπ.eventually_mem hW).exists
  have hne : (v.π : v.w.adicCompletion H) ≠ 0 := by
    intro h
    have hv := v.uniformizer
    rw [h, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have hcont : Continuous (fun b : v.w.adicCompletionIntegers H ↦
      b.val / (v.π.val ^ n)) := continuous_subtypeVal.div_const _
  have hopen : IsOpen (v.w.adicCompletionIntegers H : Set (v.w.adicCompletion H)) :=
    Valued.isOpen_valuationSubring _
  have hs := hcont.continuousAt (x := 0) |>.preimage_mem_nhds
    (hopen.mem_nhds (by
      rw [Subring.coe_zero, zero_div]
      exact (v.w.adicCompletionIntegers H).zero_mem))
  apply Filter.mem_map.mpr
  filter_upwards [hs] with b hb
  let a : v.w.adicCompletionIntegers H := ⟨b.val / v.π.val ^ n, hb⟩
  have he : b = v.π ^ n * a := Subtype.ext (mul_div_cancel₀ b.val (pow_ne_zero n hne)).symm
  exact hmul ⟨_, hn, _, hp a, by simp only [← map_pow, ← map_mul, ← he]⟩

private theorem chart_constants (A : LaurentChart D B) :
    ∃ f : v.w.adicCompletionIntegers H →+* A.test.carrier, Continuous f ∧
      (∀ b, f b ∈ A.test.plus) ∧
      f.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = A.test.algebraMapB ∧
      ∀ b i, A.coeff (f b) i = if i.val = 0 then
        algebraMap (v.w.adicCompletion H) D.L b else 0 := by
  let ι := (algebraMap (v.w.adicCompletion H) D.L).comp (v.w.adicCompletionIntegers H).subtype
  have hv (b : v.w.adicCompletionIntegers H) : Valued.v (ι b) ≤ 1 := by
    rw [RingHom.comp_apply, D.extends_val]
    exact pow_le_one₀ zero_le b.property
  choose c hc using fun b ↦ exists_monomial A 0 (ι b) (fun _ _ _ ↦ hv b)
  have hi (i : exponents v.p) : i.val = 0 ↔ i = 0 :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  let f : v.w.adicCompletionIntegers H →+* A.test.carrier :=
    { toFun := c
      map_zero' := A.ext fun i ↦ by simp only [hc, map_zero, ite_self, Pi.zero_apply]
      map_one' := A.ext fun i ↦ by simp only [hc, A.one, map_one, hi]
      map_add' := fun x y ↦ A.ext fun i ↦ by
        simp only [map_add, Pi.add_apply, hc]
        split <;> simp only [add_zero]
      map_mul' := fun x y ↦ A.ext fun i ↦ by
        rw [hc, monomial_mul (hc x) (hc y), zero_add, map_mul] }
  have hp (b) : f b ∈ A.test.plus := by
    have bound (r : ℚ) (hr : 0 < r) : BoundedAt D r 0 (A.coeff (f b)) := by
      by_cases h0 : ι b = 0
      · intro i hi
        exact (hi (by simp only [show f b = c b from rfl, hc, h0, ite_self])).elim
      apply monomial_bound (hc b)
      rw [weight, ZeroMemClass.coe_zero, zero_add, neg_zero]
      exact mul_nonneg hr.le ((integral_iff D _ h0).mp (hv b))
    apply mem_plus_of_bound
    cases B with
    | integral N hN => exact bound N (by exact_mod_cast zero_lt_one.trans hN)
    | mixed l r hl hlr => exact ⟨bound l hl, bound r (hl.trans hlr)⟩
  refine ⟨f, continuous_V f hp (monomial_top_nil (hc v.π) ?_), hp, ?_, ?_⟩
  · intro r hr
    have he : ord D (ι v.π) = 1 := ord_pi D
    rwa [weight, ZeroMemClass.coe_zero, zero_add, he, mul_one]
  · exact RingHom.ext fun b ↦ A.ext fun i ↦ by
      simp only [A.constants, hi]
      exact hc (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b) i
  · intro b i
    simp only [hi]
    exact hc b i

private theorem chart_roots (A : LaurentChart D B) :
    ∃ t : ℕ → A.test.carrier, (∀ n, IsUnit (t n)) ∧
      (∀ n, IsTopologicallyNilpotent (t n)) ∧ (∀ n, t (n + 1) ^ v.p = t n) ∧
      ∀ n i, A.coeff (t n) i = if i.val = (rootIndex v.p n).val then 1 else 0 := by
  choose t ht using fun n ↦ exists_monomial A (rootIndex v.p n) 1
    (fun _ _ _ ↦ (map_one _).le)
  have hp : (0 : ℚ) < v.p := by exact_mod_cast v.prime.pos
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨a, ha⟩ := exists_monomial A (-rootIndex v.p n) 1 (fun _ _ _ ↦ (map_one _).le)
    refine isUnit_iff_exists_inv.mpr ⟨a, A.ext fun i ↦ ?_⟩
    have he : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp only [monomial_mul (ht n) ha, mul_one, add_neg_cancel, A.one, he]
  · intro n
    apply monomial_top_nil (ht n)
    intro r hr
    simp only [weight, ord, map_one, WithZero.log_one, Int.cast_zero, neg_zero, zero_div,
      mul_zero, add_zero, rootIndex]
    exact inv_pos.mpr (pow_pos hp _)
  · intro n
    have h : v.p • rootIndex v.p (n + 1) = rootIndex v.p n := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex, pow_succ, mul_inv_rev]
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    exact A.ext fun i ↦ by rw [monomial_pow (ht _) _, h, one_pow, ht]
  · intro n i
    simp only [ht, Subtype.val_inj]

end ChartMonomials

section Transport

private theorem stage_constant {V : Type*} [CommRing V] (π : V) (f : PowerSeries V)
    (i : ℕ) (b : V) :
    towerStage π f i (PowerSeries.C b) = towerStage π f 0 (PowerSeries.C b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := towerStage_succ π f i (PowerSeries.C b)
    rw [PowerSeries.subst_C] at h
    exact h.trans ih

private theorem parameter_tower_map_ideal (T : TowerParameter v M) :
    (towerIdeal v.π (PowerSeries.X ^ v.p)).map T.equiv.toRingHom =
      towerIdeal v.π (divisionStep v M) := by
  let b := towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)
  let h := towerStage v.π (divisionStep v M) 0 PowerSeries.X
  let t := T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X)
  have hδ : t - h ∈ Ideal.span {b} := T.mod_pi
  rw [towerIdeal, Ideal.map_span, Set.image_pair]
  change Ideal.span {T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C v.π)), t} =
    Ideal.span {b, h}
  rw [T.constants]
  have hb₁ : Ideal.span {b} ≤ Ideal.span {b, h} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hb₂ : Ideal.span {b} ≤ Ideal.span {b, t} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_add_cancel t h ▸ (Ideal.span {b, h}).add_mem (hb₁ hδ)
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_sub_cancel t h ▸ (Ideal.span {b, t}).sub_mem
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (hb₂ hδ)

end Transport

section RootEvaluation

private theorem adic_pair {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {a b : R} (ha : IsAdic (Ideal.span {a})) (hb : IsTopologicallyNilpotent b) :
    IsAdic (Ideal.span {b, a}) := by
  rw [Ideal.span_insert, isAdic_iff]
  constructor
  · intro n
    apply ((Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ n).toAddSubgroup.isOpen_of_mem_nhds
      (g := 0)
    exact Filter.mem_of_superset (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)
      (Ideal.pow_right_mono le_sup_right n)
  · intro U hU
    obtain ⟨n, _, hn⟩ := ha.hasBasis_nhds_zero.mem_iff.mp hU
    obtain ⟨m, hm⟩ := (hb.eventually_mem (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)).exists
    refine ⟨m + n, Set.Subset.trans ?_ hn⟩
    have hle : (Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ (m + n) ≤
        Ideal.span {a} ^ n := Ideal.sup_pow_add_le_pow_sup_pow.trans
      (sup_le (by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact hm) le_rfl)
    exact hle

private theorem extend_root_stages {V R : Type u} [CommRing V] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsLinearTopology R R]
    (π : V) {p : ℕ} (hp : p ≠ 0) (E : ℕ → PowerSeries V →+* R)
    (hc : ∀ n b, E n (PowerSeries.C b) = E 0 (PowerSeries.C b))
    (ht : ∀ i, E (i + 1) PowerSeries.X ^ p = E i PowerSeries.X)
    (hn : ∀ i, IsTopologicallyNilpotent (E i PowerSeries.X))
    (J : Ideal R) [IsAdicComplete J R] (hJ : IsAdic J)
    (ha : E 0 (PowerSeries.C π) ∈ J) (hb : E 0 PowerSeries.X ∈ J) :
    ∃ φ : CompletedTower π (PowerSeries.X ^ p) →+* R,
      (∀ i P, φ (towerStage π (PowerSeries.X ^ p) i P) = E i P) ∧
      ∀ U ∈ nhds (0 : R), ∃ n : ℕ, ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U := by
  let f : PowerSeries V := PowerSeries.X ^ p
  have hf : f.constantCoeff = 0 := by rw [show f = PowerSeries.X ^ p from rfl, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hp]
  let L := (PowerSeries.substAlgHom (R := V) (PowerSeries.HasSubst.X_pow (R := V) hp)).toRingHom
  have hL (P) : L P = P.subst f := congrFun (PowerSeries.coe_substAlgHom (R := V)
    (PowerSeries.HasSubst.X_pow hp)) P
  -- Every stage is used. The extension property needs no extra power condition,
  -- so we take the auxiliary exponent of the chain to be one.
  have C := chart_chain π 1 0 f L L hL (fun _ ↦ rfl)
    (fun b ↦ by rw [hL, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hL, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hf,
      Algebra.algebraMap_self_apply])
    (fun P ↦ ⟨L P, by rw [pow_one, sub_self]; exact dvd_zero _⟩)
  have step (i : ℕ) (P : PowerSeries V) : E (i + 1) (L P) = E i P := by
    rw [hL]
    exact chart_eval_compatible hf (fun b ↦ (hc (i + 1) b).trans (hc i b).symm)
      ((map_pow (E (i + 1)) _ p).trans (ht i)) (hn i) P
  obtain ⟨φ, hφ, he⟩ := C.extend J E step ha hb
  refine ⟨φ, fun i P ↦ by simpa only [Nat.zero_add, mul_one] using he i P, fun U hU ↦ ?_⟩
  obtain ⟨n, _, hn'⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨n, fun x hx ↦ hn' (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφ) n ?_)⟩
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hx

private theorem root_evaluation (S : UniformTateTest (𝓞 H))
    (j : v.w.adicCompletionIntegers H →+* S.plus) (hj : IsTopologicallyNilpotent (j v.π))
    (t : ℕ → S.carrier) (hu : IsUnit (t 0)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v.p = t n) :
    ∃ φ : CompletedTower v.π (PowerSeries.X ^ v.p) →+* S.plus,
      (∀ b, φ (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C b)) = j b) ∧
      (∀ i, (φ (towerStage v.π (PowerSeries.X ^ v.p) i PowerSeries.X)).val = t i) ∧
      ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
        ∀ x ∈ towerIdeal v.π (PowerSeries.X ^ v.p) ^ n, φ x ∈ U := by
  choose E hX hC _ using fun n ↦ chart_eval_series_plus S j (hn n)
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have he (n) : IsTopologicallyNilpotent (E n PowerSeries.X) := by
    have eq : E n PowerSeries.X = ⟨t n, S.mem_plus_of_isTopologicallyNilpotent (hn n)⟩ :=
      Subtype.ext (hX n)
    rw [eq]
    exact S.isTopologicallyNilpotent_plus (hn n)
  let J := Ideal.span {j v.π, E 0 PowerSeries.X}
  have ha : IsAdic J := by
    have hu' : IsUnit (E 0 PowerSeries.X).val := by rw [hX]; exact hu
    exact adic_pair (S.plus.isAdic_span_singleton_of_isOpen_of_isBounded S.isOpen_plus
      (Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded)
      (Huber.isPseudoUniformizer_iff.mpr ⟨hu', tendsto_subtype_rng.mp (he 0)⟩)
      (E 0 PowerSeries.X).property) hj
  have : IsAdicComplete J S.plus := ha.isAdicComplete_iff.mpr ⟨S.completeSpace_plus, inferInstance⟩
  obtain ⟨φ, hφ, hc⟩ := extend_root_stages v.π v.prime.ne_zero E
    (fun n b ↦ (hC n b).trans (hC 0 b).symm)
    (fun i ↦ Subtype.ext (by rw [Subring.coe_pow, hX, hX, ht])) he J ha
    (by rw [hC]; exact Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact ⟨φ, fun b ↦ (hφ 0 _).trans (hC 0 b),
    fun i ↦ (congrArg Subtype.val (hφ i _)).trans (hX i), hc⟩

end RootEvaluation

section DivisionEvaluation

-- At n = p^i m, invert the action of the prime-to-p part m on coordinate i.
private theorem complete_coordinates {E : Type*} {p : ℕ} (hp : p.Prime) (d : ℕ → E → E)
    (h1 : ∀ x, d 1 x = x) (hm : ∀ n m x, d (n * m) x = d n (d m x))
    (hb : ∀ m : ℕ+, Nat.Coprime m p → Function.Bijective (d m))
    (x : ℕ → E) (hx : ∀ i, d p (x (i + 1)) = x i) :
    ∃ y : ℕ+ → E, (∀ n m : ℕ+, y n = d m (y (n * m))) ∧
      ∀ i, y ⟨p ^ i, pow_pos hp.pos i⟩ = x i := by
  have step (i k : ℕ) : d (p ^ k) (x (i + k)) = x i := by
    induction k with
    | zero => rw [pow_zero, add_zero, h1]
    | succ k ih => rw [pow_succ, hm, ← add_assoc, hx, ih]
  have h (n : ℕ+) : Function.Bijective (d (ordCompl[p] n.val)) :=
    hb ⟨_, Nat.ordCompl_pos p n.pos.ne'⟩ (Nat.coprime_ordCompl hp n.pos.ne').symm
  choose y hy using fun n : ℕ+ ↦ (h n).surjective (x (n.val.factorization p))
  refine ⟨y, fun n m ↦ (h n).injective ?_, fun i ↦ ?_⟩
  · have he : ordCompl[p] n.val * m.val = p ^ (m.val.factorization p) *
        (ordCompl[p] (n * m).val) := by
      rw [PNat.mul_coe, Nat.ordCompl_mul, mul_left_comm, Nat.ordProj_mul_ordCompl_eq_self]
    rw [hy, ← hm, he, hm, hy, PNat.mul_coe, Nat.factorization_mul n.pos.ne' m.pos.ne',
      Finsupp.add_apply, step]
  · have hpow : d (ordCompl[p] (p ^ i)) (y ⟨p ^ i, pow_pos hp.pos i⟩) =
        x ((p ^ i).factorization p) := hy ⟨p ^ i, pow_pos hp.pos i⟩
    rwa [Nat.ordCompl_self_pow hp, Nat.factorization_pow_self hp, h1] at hpow

variable (S : UniformTateTest (𝓞 H))

private def localAction (M : IntegralModel c) (m : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    {y : S.carrier // IsTopologicallyNilpotent y} :=
  ⟨S.evalFormalEndo (M.action.act (m : 𝓞 F)) x.val x.property,
    S.evalFormalEndo_isTopologicallyNilpotent _ _ _⟩

private theorem apply_localAction (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (E : PowerSeries (v.w.adicCompletionIntegers H) →+* S.plus)
    (hC : ∀ b, E (PowerSeries.C b) = j b)
    (hX : IsTopologicallyNilpotent (E PowerSeries.X)) (m : ℕ) :
    (localAction S M m ⟨(E PowerSeries.X).val, tendsto_subtype_rng.mp hX⟩).val =
      (E (localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val := by
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have hn : IsTopologicallyNilpotent (E PowerSeries.X).val := tendsto_subtype_rng.mp hX
  obtain ⟨G, hg, hc, hsum⟩ := chart_eval_series_plus S j hn
  have he : G = E := chart_series_hom_ext_plus
    (RingHom.ext fun b ↦ (hc b).trans (hC b).symm) (Subtype.ext hg) hX
  subst G
  let e := M.action.act (m : 𝓞 F)
  have hs := hsum (localDiscMap v.w e.toPowerSeries)
  simp only [localDiscMap, PowerSeries.coeff_map, hj] at hs
  exact (S.hasSum_evalFormalEndo e _ hn).unique hs

private theorem localAction_evaluation (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    ∃ E : PowerSeries (v.w.adicCompletionIntegers H) →+* S.plus, (∀ b, E (PowerSeries.C b) = j b) ∧
      (E PowerSeries.X).val = x.val ∧
      (E (localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val =
        (localAction S M m x).val := by
  obtain ⟨E, hx, hc, _⟩ := chart_eval_series_plus S j x.property
  have hn : IsTopologicallyNilpotent (E PowerSeries.X) := by
    rw [show E PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
      from Subtype.ext hx]
    exact S.isTopologicallyNilpotent_plus x.property
  refine ⟨E, hc, hx, (apply_localAction S M j hj E hc hn m).symm.trans ?_⟩
  exact congrArg (fun z ↦ (localAction S M m z).val) (Subtype.ext hx)

private theorem inverse_substitution_dvd {V : Type*} [CommRing V] {P : PowerSeries V}
    (hP : P.constantCoeff = 0) (e : PowerSeries V ≃+* PowerSeries V)
    (hsub : ∀ Q, e Q = Q.subst P) : PowerSeries.X ∣ e.symm PowerSeries.X := by
  apply PowerSeries.X_dvd_iff.mpr
  have h := e.apply_symm_apply PowerSeries.X
  rw [hsub] at h
  simpa only [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hP,
    Algebra.algebraMap_self_apply, PowerSeries.constantCoeff_X] using
      congrArg PowerSeries.constantCoeff h

private theorem primeToP_equiv (M : IntegralModel c)
    (m : ℕ+) (hm : Nat.Coprime m v.p) :
    ∃ e : PowerSeries (v.w.adicCompletionIntegers H) ≃+* PowerSeries (v.w.adicCompletionIntegers H),
      (∀ b, e (PowerSeries.C b) = PowerSeries.C b) ∧
      e PowerSeries.X = localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries ∧
      PowerSeries.X ∣ e.symm PowerSeries.X := by
  let P := localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries
  have hP : P.constantCoeff = 0 := by
    dsimp only [P]
    rw [localDiscMap, PowerSeries.constantCoeff_map,
      (M.action.act _).zero_constantCoeff, map_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  let e := RingEquiv.ofBijective (PowerSeries.substAlgHom (R := (v.w.adicCompletionIntegers H)) hs)
    (show Function.Bijective ⇑(PowerSeries.substAlgHom (R := (v.w.adicCompletionIntegers H)) hs) by
      rw [PowerSeries.coe_substAlgHom]; exact primeToP_substitution v M m hm)
  have hsub (Q) : e Q = Q.subst P :=
    congrFun (PowerSeries.coe_substAlgHom (R := (v.w.adicCompletionIntegers H)) hs) Q
  have hC (b) : e (PowerSeries.C b) = PowerSeries.C b := by rw [hsub, PowerSeries.subst_C]; rfl
  have hX : e PowerSeries.X = P := by rw [hsub, PowerSeries.subst_X hs]
  exact ⟨e, hC, hX, inverse_substitution_dvd hP e hsub⟩

private theorem localAction_bijective (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (hm : Nat.Coprime m v.p) : Function.Bijective (localAction S M m) := by
  let P := localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries
  obtain ⟨e, hC, hX, hd⟩ := primeToP_equiv (v := v) M m hm
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have eval := localAction_evaluation S M j hj m
  constructor
  · intro x y hxy
    obtain ⟨E, hc, hx, he⟩ := eval x
    obtain ⟨G, hc', hy, hg⟩ := eval y
    have hnil : IsTopologicallyNilpotent (G P) := by
      rw [show G P = ⟨_, S.mem_plus_of_isTopologicallyNilpotent (localAction S M m y).property⟩
        from Subtype.ext hg]
      exact S.isTopologicallyNilpotent_plus (localAction S M m y).property
    have heq : E.comp e.toRingHom = G.comp e.toRingHom := by
      apply chart_series_hom_ext_plus
      · exact RingHom.ext fun b ↦ by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hC, hc, hc']
      · exact Subtype.ext (by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX, he, hg, hxy])
      · simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX] using hnil
    have hx' : E = G := RingHom.ext fun Q ↦ by
      obtain ⟨R, rfl⟩ := e.surjective Q
      exact RingHom.congr_fun heq R
    exact Subtype.ext (hx.symm.trans ((congrArg (fun φ ↦ (φ PowerSeries.X).val) hx').trans hy))
  · intro x
    obtain ⟨E, hc, hx, _⟩ := eval x
    let G := E.comp e.symm.toRingHom
    have hc' (b) : G (PowerSeries.C b) = j b := by
      exact (congrArg E (e.symm_apply_eq.mpr (hC b).symm)).trans (hc b)
    have hn : IsTopologicallyNilpotent (G PowerSeries.X) := by
      have he : IsTopologicallyNilpotent (E PowerSeries.X) := by
        rw [show E PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
          from Subtype.ext hx]
        exact S.isTopologicallyNilpotent_plus x.property
      obtain ⟨Q, hQ⟩ := hd
      rw [show G PowerSeries.X = E (e.symm PowerSeries.X) from rfl, hQ, map_mul]
      exact he.mul_right _
    refine ⟨⟨_, tendsto_subtype_rng.mp hn⟩,
      Subtype.ext ((apply_localAction S M j hj G hc' hn m).trans ?_)⟩
    exact (congrArg (fun Q ↦ (E Q).val) (e.symm_apply_eq.mpr hX.symm)).trans hx

end DivisionEvaluation

section ChartConstruction

-- A maximal ideal containing all division coordinates would contain the entire
-- augmentation ideal under evaluation, including the unit t.
private theorem coords_punctured (T : TowerParameter v M) (S : UniformTateTest (𝓞 H))
    (φ : CompletedTower v.π (divisionStep v M) →+* S.plus)
    (hφ : ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U)
    (hu : IsUnit (φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))).val)
    (y : ℕ+ → S.carrier)
    (hy : ∀ i, y ⟨v.p ^ i, pow_pos v.prime.pos i⟩ =
      (φ (towerStage v.π (divisionStep v M) i PowerSeries.X)).val) :
    Ideal.span (Set.range y) = ⊤ := by
  let f := divisionStep v M
  by_contra h
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ h
  let := hJ
  have hcl := Ideal.isClosed_of_isMaximal_of_isOpen_isUnit (chart_unit_open S) J
  have hi (i) : (φ (towerStage v.π f i PowerSeries.X)).val ∈ J :=
    hle (Ideal.subset_span ⟨_, hy i⟩)
  have hcont (U) (hU : U ∈ nhds (0 : S.carrier)) :=
    hφ _ (continuous_subtypeVal.continuousAt (x := (0 : S.plus)) |>.preimage_mem_nhds hU)
  have ht := chart_aug_mem_closed v.π f T.aug T.aug_division (S.plus.subtype.comp φ)
    hcont J hcl hi (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))
    (by rw [T.aug_roots, PowerSeries.constantCoeff_X])
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu)

private theorem division_coordinates (T : TowerParameter v M)
    (S : UniformTateTest (𝓞 H)) (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (φ : CompletedTower v.π (divisionStep v M) →+* S.plus)
    (hc : ∀ b, φ (towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)) = j b)
    (hφ : ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U)
    (hu : IsUnit (φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))).val) :
    ∃ pt : PuncturedTowerPoint M.action S, ∀ i,
      (φ (towerStage v.π (divisionStep v M) i PowerSeries.X)).val =
        pt.coord ⟨v.p ^ i, pow_pos v.prime.pos i⟩ := by
  let f := divisionStep v M
  let E (i) := φ.comp (towerStage v.π f i)
  have hC (i b) : E i (PowerSeries.C b) = j b :=
    (congrArg φ (stage_constant v.π f i b)).trans (hc b)
  have hn (i) : IsTopologicallyNilpotent (E i PowerSeries.X) := by
    obtain ⟨m, hm⟩ := chart_stage_radical v M i
    apply (isTopologicallyNilpotent_pow_iff (Nat.succ_ne_zero m)).mp
    dsimp only [E, RingHom.comp_apply]
    rw [← map_pow]
    apply chart_mem_ideal_nilpotent_eval _ _ hφ
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hm
  let x := fun i ↦ (⟨(E i PowerSeries.X).val, tendsto_subtype_rng.mp (hn i)⟩ :
    {y : S.carrier // IsTopologicallyNilpotent y})
  have step (i) : localAction S M v.p (x (i + 1)) = x i := by
    have h := towerStage_succ v.π f i PowerSeries.X
    have hf : f.constantCoeff = 0 := by
      dsimp only [f, divisionStep, localDiscMap]
      rw [PowerSeries.constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
    rw [PowerSeries.subst_X (.of_constantCoeff_zero' hf)] at h
    exact Subtype.ext ((apply_localAction S M j hj _ (hC _) (hn (i + 1)) v.p).trans
      (congrArg (fun z ↦ (φ z).val) h))
  have h1 (y) : localAction S M 1 y = y := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_one, M.action.act_one, S.evalFormalEndo_id]
  have hmul (n m y) : localAction S M (n * m) y = localAction S M n (localAction S M m y) := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_mul, M.action.act_mul, S.evalFormalEndo_comp]
  obtain ⟨y, hy, hy'⟩ := complete_coordinates v.prime _ h1 hmul
    (localAction_bijective S M j hj) x step
  refine ⟨⟨fun n ↦ (y n).val, fun n ↦ (y n).property,
    fun n m ↦ congrArg Subtype.val (hy n m), ?_⟩, fun i ↦ congrArg Subtype.val (hy' i).symm⟩
  exact coords_punctured T S φ hφ hu _ (fun i ↦ congrArg Subtype.val (hy' i))

-- This construction applies both to the chart itself and to a field-valued
-- point obtained by moving its compatible roots.
private theorem lift_test_roots (T : TowerParameter v M) (S : UniformTateTest (𝓞 H))
    (f : v.w.adicCompletionIntegers H →+* S.carrier) (hf : Continuous f)
    (hp : ∀ b, f b ∈ S.plus)
    (hc : f.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = S.algebraMapB)
    (t : ℕ → S.carrier) (hu : IsUnit (t 0)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v.p = t n) :
    ∃ pt : PuncturedTowerPoint M.action S,
      ∀ n, T.root ⟨⟨S, pt⟩, f, hf, hp, hc⟩ n = t n := by
  let j := f.codRestrict S.plus hp
  have hπ : IsTopologicallyNilpotent v.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le)
  obtain ⟨ψ, hC, hX, hψ⟩ := root_evaluation (v := v) S j
    (S.isTopologicallyNilpotent_plus (hπ.map hf)) t hu hn ht
  let φ := ψ.comp T.equiv.symm.toRingHom
  have he (a) : φ (T.equiv a) = ψ a := congrArg ψ (T.equiv.symm_apply_apply a)
  have hconst (b) : φ (towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)) = j b := by
    rw [← T.constants, he, hC]
  have hmap : (towerIdeal v.π (divisionStep v M)).map T.equiv.symm.toRingHom ≤
      towerIdeal v.π (PowerSeries.X ^ v.p) := by
    rw [← parameter_tower_map_ideal T, Ideal.map_map]
    exact le_of_eq (by rw [show T.equiv.symm.toRingHom.comp T.equiv.toRingHom = RingHom.id _
      from RingHom.ext T.equiv.symm_apply_apply, Ideal.map_id])
  have hcont := chart_continuous_comp _ _ _ _ hmap hψ
  obtain ⟨pt, hpt⟩ := division_coordinates T S j (fun b ↦ RingHom.congr_fun hc b)
    φ hconst hcont (by rw [he, hX]; exact hu)
  let W : IntegralLocalTest M v.w := ⟨⟨S, pt⟩, f, hf, hp, hc⟩
  have hφ : IsTowerEvaluation v W (S.plus.subtype.comp φ) := by
    refine ⟨fun b ↦ congrArg Subtype.val (hconst b), hpt, fun U hU ↦ ?_⟩
    exact hcont _ (continuous_subtypeVal.continuousAt (x := (0 : S.plus)) |>.preimage_mem_nhds hU)
  have eq := (existsUnique_towerEvaluation v W).unique
    (existsUnique_towerEvaluation v W).exists.choose_spec hφ
  refine ⟨pt, fun n ↦ (RingHom.congr_fun eq
    (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) n PowerSeries.X))).trans ?_⟩
  exact (congrArg Subtype.val (he _)).trans (hX n)

private theorem lift_chart_roots (T : TowerParameter v M)
    (f : v.w.adicCompletionIntegers H →+* A.test.carrier) (hf : Continuous f)
    (hp : ∀ b, f b ∈ A.test.plus)
    (hc : f.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = A.test.algebraMapB)
    (t : ℕ → A.test.carrier) (hu : IsUnit (t 0)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v.p = t n) :
    ∃ pt : PuncturedTowerPoint M.action A.test,
      ∀ n, T.root ⟨⟨A.test, pt⟩, f, hf, hp, hc⟩ n = t n := by
  exact lift_test_roots T A.test f hf hp hc t hu hn ht

end ChartConstruction

/-- Paper: Complete IV.1.4.2, p. 386. Each Laurent algebra gives a chart
in the coordinate determined by the augmented isomorphism. -/
theorem chartPoint_nonempty (T : TowerParameter v M) (A : LaurentChart D B) :
    Nonempty (ChartPoint T A) := by
  obtain ⟨f, hf, hp, hc, hf'⟩ := chart_constants A
  obtain ⟨t, hu, ht, he, ht'⟩ := chart_roots A
  obtain ⟨pt, hpt⟩ := lift_chart_roots (A := A) T f hf hp hc t (hu 0) ht he
  refine ⟨⟨pt, f, hf, hp, hc, hf', fun n i ↦ ?_⟩⟩
  rw [hpt]
  exact ht' n i

/-- Non-vacuity witness for `Factors` on an integral band and a mixed band
with non-integer rational endpoints. -/
theorem factors_witness (T : TowerParameter v M) :
    (∃ (A : LaurentChart (baseField v) (.integral 2 (by decide))) (x : ChartPoint T A),
      Factors T x.testOverV (.integral 2 (by decide))) ∧
    (∃ (A : LaurentChart (baseField v) (.mixed (1 / 2) (2 / 3) (by norm_num) (by norm_num)))
      (x : ChartPoint T A),
      Factors T x.testOverV (.mixed (1 / 2) (2 / 3) (by norm_num) (by norm_num))) := by
  have self_factor (B : Band) :
      ∃ (A : LaurentChart (baseField v) B) (x : ChartPoint T A), Factors T x.testOverV B := by
    obtain ⟨A⟩ := laurentChart_nonempty (baseField v) B
    obtain ⟨x⟩ := chartPoint_nonempty T A
    exact ⟨A, x, chart_factors x⟩
  exact ⟨self_factor _, self_factor _⟩

/-- Paper: Complete IV.1.4.2, p. 386. On normalized rank-one points the
chart is cut out by the printed inequalities. -/
theorem ChartPoint.radii (x : ChartPoint T A) {ϖ : A.test.carrier}
    (hϖ : Huber.IsPseudoUniformizer ϖ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : RankOneSpectrum A.test ϖ ρ) :
    B.contains (z.seminorm (T.root x.testOverV 0)) (z.seminorm (x.toV v.π)) := by
  let t : A.test.carrier := T.root x.testOverV 0
  have ht := T.punctured x.testOverV
  have ht₀ : 0 < z.seminorm t :=
    lt_of_le_of_ne (apply_nonneg z.seminorm _) ((ht.isUnit.map z.seminorm).ne_zero).symm
  have ht₁ : z.seminorm t < 1 := mul_seminorm_lt_one _ z.continuous_seminorm
    ht.isTopologicallyNilpotent
  have h := chart_factors x
  cases B with
  | integral N hN =>
    obtain ⟨f, hf, hmul⟩ := h
    let f₀ : A.test.carrier := f
    have he : x.toV v.π = t ^ N * f₀ := hmul
    refine ⟨hN, ht₀, ht₁, apply_nonneg z.seminorm _, ?_⟩
    change z.seminorm (x.toV v.π) ≤ z.seminorm t ^ N
    rw [he, map_mul, map_pow]
    exact mul_le_of_le_one_right (pow_nonneg ht₀.le _) (z.le_one_on_plus _ hf)
  | mixed l r hl hlr =>
    obtain ⟨hp, ⟨f, hf, hmul₁⟩, ⟨g, hg, hmul₂⟩⟩ := h
    let f₀ : A.test.carrier := f
    let g₀ : A.test.carrier := g
    have he₁ : x.toV v.π ^ l.den = t ^ l.num.toNat * f₀ := hmul₁
    have he₂ : t ^ r.num.toNat = x.toV v.π ^ r.den * g₀ := hmul₂
    have hπ₀ : 0 < z.seminorm (x.toV v.π) :=
      lt_of_le_of_ne (apply_nonneg z.seminorm _) ((hp.map z.seminorm).ne_zero).symm
    refine ⟨ht₀, ht₁, hπ₀, ?_, ?_⟩
    · change z.seminorm (x.toV v.π) ^ l.den ≤ z.seminorm t ^ l.num.toNat
      rw [← map_pow, he₁, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg ht₀.le _) (z.le_one_on_plus _ hf)
    · change z.seminorm t ^ r.num.toNat ≤ z.seminorm (x.toV v.π) ^ r.den
      rw [← map_pow, he₂, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg hπ₀.le _) (z.le_one_on_plus _ hg)

section ResidueFieldCover

private theorem pi_topologically_nilpotent (v : ChartPlace H) :
    IsTopologicallyNilpotent (v.π : v.w.adicCompletion H) :=
  Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le

private theorem map_root (T : TowerParameter v M) {W Z : IntegralLocalTest M v.w}
    (f : IntegralLocalTest.Hom W Z) (n : ℕ) :
    f.hom.toRingHom (T.root W n) = T.root Z n := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  have hcomp : IsTowerEvaluation v Z (f.hom.toRingHom.comp φ) := by
    refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun U hU ↦ ?_⟩
    · rw [RingHom.comp_apply, hφ.constants]
      exact RingHom.congr_fun f.comm_toV b
    · rw [RingHom.comp_apply, hφ.coord]
      exact congrArg (fun x : PuncturedTowerPoint M.action Z.test ↦ x.coord
        ⟨v.p ^ i, pow_pos v.prime.pos i⟩) f.map_pt
    · have hpre := f.hom.continuous_toRingHom.continuousAt.preimage_mem_nhds
        (show U ∈ nhds (f.hom.toRingHom 0) by rwa [map_zero])
      obtain ⟨m, hm⟩ := hφ.continuous _ hpre
      exact ⟨m, fun x hx ↦ hm x hx⟩
  have he := (existsUnique_towerEvaluation v Z).unique hcomp
    (existsUnique_towerEvaluation v Z).exists.choose_spec
  exact RingHom.congr_fun he _

private theorem quotient_norm_le_one {L : Type*} [NormedField L] {a b : L}
    (hb : 0 < ‖b‖) (hab : ‖a‖ ≤ ‖b‖) : ‖a / b‖ ≤ 1 :=
  (norm_div a b).trans_le ((div_le_one hb).mpr hab)

end ResidueFieldCover

section RestrictTower

open scoped PowerSeries.WithPiTopology

private theorem eq_of_adic_approximations {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (I : Ideal R)
    {f g : R →+* S}
    (hf : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, f x ∈ U)
    (hg : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, g x ∈ U)
    {x : R} (a : ℕ → R) (ha : ∀ n : ℕ, x - a n ∈ I ^ n) (he : ∀ n, f (a n) = g (a n)) :
    f x = g x := by
  have limit_of_approximation (φ : R →+* S)
      (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, φ x ∈ U) :
      Filter.Tendsto (fun n ↦ φ (a n)) Filter.atTop (nhds (φ x)) := by
    have ht : Filter.Tendsto (fun n ↦ φ (x - a n)) Filter.atTop (nhds 0) := by
      intro U hU
      obtain ⟨k, hk⟩ := hφ U hU
      exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop k).mono fun n hn ↦
        hk _ (Ideal.pow_le_pow_right hn (ha n)))
    simpa only [map_sub, sub_sub_cancel, sub_zero] using ht.const_sub (φ x)
  exact tendsto_nhds_unique (limit_of_approximation f hf)
    ((limit_of_approximation g hg).congr fun n ↦ (he n).symm)

private theorem root_tower_X_pow {V : Type*} [CommRing V] (π : V) {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    towerStage π (PowerSeries.X ^ p) n PowerSeries.X ^ (p ^ n) =
      towerStage π (PowerSeries.X ^ p) 0 PowerSeries.X := by
  induction n with
  | zero => rw [pow_zero, pow_one]
  | succ n ih =>
    have h := towerStage_succ π (PowerSeries.X ^ p) n PowerSeries.X
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow hp), map_pow] at h
    rw [pow_succ', pow_mul, h, ih]

-- Compare truncations within each stage, then approximate in the completed tower.
private theorem root_tower_ext {V S : Type*} [CommRing V] [CommRing S] (π : V)
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {p : ℕ} (hp : p ≠ 0)
    {φ ψ : CompletedTower π (PowerSeries.X ^ p) →+* S}
    (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U)
    (hψ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, ψ x ∈ U)
    (hC : ∀ b, φ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)) =
      ψ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)))
    (hX : ∀ n, φ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X) =
      ψ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X)) :
    φ = ψ := by
  let f : PowerSeries V := PowerSeries.X ^ p
  let J := towerIdeal π f
  have hstage (n : ℕ) (P : PowerSeries V) : φ (towerStage π f n P) = ψ (towerStage π f n P) := by
    let σ := towerStage π f n
    let a (k : ℕ) := σ (↑(PowerSeries.trunc (p ^ n * k) P))
    have hmem (k : ℕ) : σ P - a k ∈ J ^ k := by
      have hdiv : PowerSeries.X ^ (p ^ n * k) ∣
          P - (↑(PowerSeries.trunc (p ^ n * k) P) : PowerSeries V) := by
        apply PowerSeries.X_pow_dvd_iff.mpr
        intro i hi
        rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hi, sub_self]
      have hh := map_dvd σ hdiv
      rw [map_sub, map_pow, pow_mul, root_tower_X_pow π hp n] at hh
      exact (J ^ k).mem_of_dvd hh
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
    apply eq_of_adic_approximations J hφ hψ a hmem
    intro k
    let Pₖ := PowerSeries.trunc (p ^ n * k) P
    have hφC : (φ.comp σ).comp PowerSeries.C = (ψ.comp σ).comp PowerSeries.C :=
      RingHom.ext fun b ↦ by
        simp only [RingHom.comp_apply, σ, stage_constant π f n]
        exact hC b
    have ht : (φ.comp σ) PowerSeries.X = (ψ.comp σ) PowerSeries.X := hX n
    change (φ.comp σ) (Pₖ : PowerSeries V) = (ψ.comp σ) (Pₖ : PowerSeries V)
    simp only [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, hφC, ht]
  apply RingHom.ext
  intro x
  choose i P hP using chart_stage_approx π f x
  exact eq_of_adic_approximations J hφ hψ (fun n ↦ towerStage π f (i n) (P n)) hP
    (fun n ↦ hstage _ _)

private theorem p_coordinates_eq (T : TowerParameter v M) {W Z : IntegralLocalTest M v.w}
    (hS : W.test = Z.test) :
    HEq W.toV Z.toV → (∀ n, HEq (T.root W n) (T.root Z n)) →
      ∀ n, HEq (W.pt.coord ⟨v.p ^ n, pow_pos v.prime.pos n⟩)
        (Z.pt.coord ⟨v.p ^ n, pow_pos v.prime.pos n⟩) := by
  cases W with
  | mk W w hw hwp hwc =>
    cases Z with
    | mk Z z hz hzp hzc =>
      cases W with
      | mk S x =>
        cases Z with
        | mk Q y =>
          change S = Q at hS
          subst Q
          intro hV ht n
          let W : IntegralLocalTest M v.w := ⟨⟨S, x⟩, w, hw, hwp, hwc⟩
          let Z : IntegralLocalTest M v.w := ⟨⟨S, y⟩, z, hz, hzp, hzc⟩
          let φ := (existsUnique_towerEvaluation v W).exists.choose
          let ψ := (existsUnique_towerEvaluation v Z).exists.choose
          have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
          have hψ : IsTowerEvaluation v Z ψ := (existsUnique_towerEvaluation v Z).exists.choose_spec
          have hmap := parameter_tower_map_ideal T
          have hcont {P : IntegralLocalTest M v.w}
              {f : CompletedTower v.π (divisionStep v M) →+* P.test.carrier}
              (hf : IsTowerEvaluation v P f) :=
            chart_continuous_comp _ _ _ _ hmap.le hf.continuous
          have he : φ.comp T.equiv.toRingHom = ψ.comp T.equiv.toRingHom := by
            apply root_tower_ext v.π v.prime.ne_zero (hcont (P := W) hφ) (hcont (P := Z) hψ)
            · intro b
              change φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C b))) =
                ψ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C b)))
              rw [T.constants, hφ.constants, hψ.constants]
              exact RingHom.congr_fun (eq_of_heq hV) b
            · intro i
              exact eq_of_heq (ht i)
          obtain ⟨a, ha⟩ := T.equiv.surjective
            (towerStage v.π (divisionStep v M) n PowerSeries.X)
          have he' := RingHom.congr_fun he a
          change φ (T.equiv a) = ψ (T.equiv a) at he'
          rw [ha, hφ.coord, hψ.coord] at he'
          exact heq_of_eq he'

private theorem primeToP_eval_injective (W : IntegralLocalTest M v.w)
    (m : ℕ+) (hm : Nat.Coprime m v.p) {a b : W.test.carrier}
    (ha : IsTopologicallyNilpotent a) (hb : IsTopologicallyNilpotent b)
    (h : W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) a ha =
      W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) b hb) : a = b := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  have hbij := localAction_bijective (v := v) W.test M j
    (fun b ↦ RingHom.congr_fun W.commutes b) m hm
  have he : localAction W.test M m ⟨a, ha⟩ = localAction W.test M m ⟨b, hb⟩ := Subtype.ext h
  exact congrArg Subtype.val (hbij.injective he)

private theorem ChartPoint.map_of_roots
    (x : ChartPoint T A) (Z : IntegralLocalTest M v.w) (f : A.test ⟶ Z.test)
    (hV : f.toRingHom.comp x.toV = Z.toV)
    (hroot : ∀ i, f.toRingHom (T.root x.testOverV i) = T.root Z i) :
    x.pt.map f = Z.pt := by
  refine PuncturedTowerPoint.ext (funext fun n ↦ ?_)
  let W : IntegralLocalTest M v.w :=
    { test := Z.test
      pt := x.pt.map f
      toV := f.toRingHom.comp x.toV
      continuous_toV := f.continuous_toRingHom.comp x.continuous
      map_plus := fun b ↦ f.map_mem_plus _ (x.plus b)
      commutes := by rw [RingHom.comp_assoc, x.commutes, f.commutes] }
  let φ : IntegralLocalTest.Hom x.testOverV W := ⟨⟨f, rfl⟩, rfl⟩
  have hr (i : ℕ) : T.root W i = T.root Z i := (map_root T φ i).symm.trans (hroot i)
  have hp := p_coordinates_eq T (W := W) (Z := Z) rfl
    (heq_of_eq hV) (fun i ↦ heq_of_eq (hr i))
  obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.pos.ne' v.p v.prime.ne_one
  let q : ℕ+ := ⟨v.p ^ k, pow_pos v.prime.pos k⟩
  let m' : ℕ+ := ⟨m, Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hn
    exact n.pos.ne' hn)⟩
  have hqm : q * m' = n := Subtype.ext hn.symm
  apply primeToP_eval_injective Z m' (v.prime.coprime_iff_not_dvd.mpr hm).symm
    (W.pt.isTopologicallyNilpotent n) (Z.pt.isTopologicallyNilpotent n)
  have hW := W.pt.compat q m'
  have hY := Z.pt.compat q m'
  rw [hqm] at hW hY
  exact hW.symm.trans ((eq_of_heq (hp k)).trans hY)

end RestrictTower

section FactorDescent

private theorem ChartPoint.factors_of_hom (x : ChartPoint T A) (Z : IntegralLocalTest M v.w)
    (φ : IntegralLocalTest.Hom x.testOverV Z) : Factors T Z B := by
  have hf := chart_factors x
  have hb : φ.hom.toRingHom (x.testOverV.toV v.π) = Z.toV v.π := RingHom.congr_fun φ.comm_toV _
  have ht := map_root T φ 0
  cases B with
  | integral N hN =>
    obtain ⟨a, ha, h⟩ := hf
    refine ⟨φ.hom.toRingHom a, φ.hom.map_mem_plus _ ha, ?_⟩
    simpa only [hb, map_mul, map_pow, ht] using congrArg φ.hom.toRingHom h
  | mixed l r hl hlr =>
    obtain ⟨hπ, ⟨a, ha, h⟩, ⟨b, hb', h'⟩⟩ := hf
    refine ⟨hb ▸ hπ.map φ.hom.toRingHom,
      ⟨φ.hom.toRingHom a, φ.hom.map_mem_plus _ ha, ?_⟩,
      ⟨φ.hom.toRingHom b, φ.hom.map_mem_plus _ hb', ?_⟩⟩
    · simpa only [hb, map_mul, map_pow, ht] using congrArg φ.hom.toRingHom h
    · simpa only [hb, map_mul, map_pow, ht] using congrArg φ.hom.toRingHom h'

end FactorDescent

section LaurentEvaluation

private theorem compatible_exponents {p : ℕ} (hp : p.Prime) {G : Type*} [CommGroup G]
    (t : ℕ → G) (ht : ∀ i, t (i + 1) ^ p = t i) :
    ∃ u : exponents p → G, (∀ i j, u (i + j) = u i * u j) ∧
      (∀ n, u (rootIndex p n) = t n) ∧ ∀ i, 0 ≤ i.val → ∃ n m : ℕ, u i = t n ^ m := by
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  choose d a ha using fun i : exponents p ↦ (mem_exponents hp _).mp i.property
  let u (i) := t (d i) ^ a i
  have he (i : exponents p) (n : ℕ) (m : ℤ) (hm : i.val * (p : ℚ) ^ n = m) (k : ℕ) :
      i.val * (p : ℚ) ^ (n + k) = ((p : ℤ) ^ k * m : ℤ) ∧
        t (n + k) ^ ((p : ℤ) ^ k * m) = t n ^ m := by
    constructor
    · rw [pow_add, ← mul_assoc, hm, mul_comm, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    · have step : t (n + k) ^ (p ^ k) = t n := by
        induction k with
        | zero => rw [add_zero, pow_zero, pow_one]
        | succ k ih => rw [← add_assoc, pow_succ', pow_mul, ht, ih]
      rw [zpow_mul, ← Nat.cast_pow, zpow_natCast, step]
  have hu (i : exponents p) (n : ℕ) (m : ℤ) (hm : i.val * (p : ℚ) ^ n = m) : u i = t n ^ m := by
    obtain ⟨h, e⟩ := he i (d i) (a i) (ha i) n
    obtain ⟨h', e'⟩ := he i n m hm (d i)
    rw [add_comm n] at h' e'
    have eq : (p : ℤ) ^ n * a i = (p : ℤ) ^ d i * m := by exact_mod_cast h.symm.trans h'
    rw [eq] at e
    exact e.symm.trans e'
  refine ⟨u, fun i j ↦ ?_, fun n ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨h, e⟩ := he i _ _ (ha i) (d j)
    obtain ⟨h', e'⟩ := he j _ _ (ha j) (d i)
    rw [add_comm (d j)] at h' e'
    rw [hu (i + j) (d i + d j) ((p : ℤ) ^ d j * a i + (p : ℤ) ^ d i * a j)
      (by rw [AddSubgroup.coe_add, add_mul, h, h', Int.cast_add]), zpow_add, e, e']
  · rw [hu _ n 1 (by simp only [rootIndex, inv_mul_cancel₀ (pow_ne_zero n hpq.ne'), Int.cast_one]),
      zpow_one]
  · have h : 0 ≤ a i := by
      exact_mod_cast (ha i ▸ mul_nonneg hi (pow_nonneg hpq.le (d i)) : (0 : ℚ) ≤ a i)
    exact ⟨d i, (a i).toNat, by rw [← zpow_natCast, Int.toNat_of_nonneg h]⟩

private def allowed (v : ChartPlace H) (B : Band) (a : v.w.adicCompletion H) : Prop :=
  ∀ N hN, B = .integral N hN → Valued.v a ≤ 1

-- The root system gives the images of all exponents in ℤ[1/p]. Only the mixed
-- band needs a coefficient map on the entire field.
private structure LaurentData (T : TowerParameter v M) (W : IntegralLocalTest M v.w)
    (B : Band) where
  fac : Factors T W B
  u : exponents v.p → W.test.carrier
  add : ∀ i j, u (i + j) = u i * u j
  root : ∀ n, u (rootIndex v.p n) = T.root W n
  pos : ∀ i, 0 ≤ i.val → u i ∈ W.test.plus
  coeff : v.w.adicCompletion H → W.test.carrier
  integral : ∀ a : v.w.adicCompletionIntegers H, coeff a = W.toV a
  sum : ∀ {a b}, allowed v B a → allowed v B b → coeff (a + b) = coeff a + coeff b
  mul : ∀ {a b}, allowed v B a → allowed v B b → coeff (a * b) = coeff a * coeff b

variable {W : IntegralLocalTest M v.w}

private theorem laurent_data (h : Factors T W B) : Nonempty (LaurentData T W B) := by
  have hn (n) : T.root W n ^ (v.p ^ n) = T.root W 0 := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ', pow_mul, T.root_pow, ih]
  have hu (n) : IsUnit (T.root W n) :=
    (isUnit_pow_iff (pow_ne_zero n v.prime.ne_zero)).mp (by rw [hn]; exact (T.punctured W).isUnit)
  obtain ⟨u, ha, hr, hp⟩ := compatible_exponents v.prime (fun n ↦ (hu n).unit)
    (fun n ↦ Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec,
      IsUnit.unit_spec, T.root_pow]))
  have hpos (i : exponents v.p) (hi : 0 ≤ i.val) : (u i).val ∈ W.test.plus := by
    obtain ⟨n, m, he⟩ := hp i hi
    rw [he, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    exact W.test.plus.pow_mem (W.test.mem_plus_of_isTopologicallyNilpotent
      ((isTopologicallyNilpotent_pow_iff (pow_ne_zero n v.prime.ne_zero)).mp
        (by rw [hn]; exact (T.punctured W).isTopologicallyNilpotent))) _
  suffices ∃ c : v.w.adicCompletion H → W.test.carrier,
      (∀ a : v.w.adicCompletionIntegers H, c a = W.toV a) ∧
      (∀ a b, allowed v B a → allowed v B b → c (a + b) = c a + c b) ∧
      (∀ a b, allowed v B a → allowed v B b → c (a * b) = c a * c b) by
    obtain ⟨c, hc, hs, hm⟩ := this
    exact ⟨⟨h, fun i ↦ (u i).val, fun i j ↦ by rw [ha, Units.val_mul],
      fun n ↦ by rw [hr, IsUnit.unit_spec], hpos, c, hc, fun {_ _} ↦ hs _ _, fun {_ _} ↦ hm _ _⟩⟩
  cases B with
  | integral N hN =>
    classical
    let V := v.w.adicCompletionIntegers H
    let c (a : v.w.adicCompletion H) := if ha : a ∈ V then W.toV ⟨a, ha⟩ else 0
    have hc (a : V) : c a = W.toV a := dite_eq_left a.property
    refine ⟨c, hc, fun a b ha hb ↦ ?_, fun a b ha hb ↦ ?_⟩
    · let x : V := ⟨a, ha N hN rfl⟩
      let y : V := ⟨b, hb N hN rfl⟩
      exact (hc (x + y)).trans
        ((map_add W.toV x y).trans (congrArg₂ (· + ·) (hc x).symm (hc y).symm))
    · let x : V := ⟨a, ha N hN rfl⟩
      let y : V := ⟨b, hb N hN rfl⟩
      exact (hc (x * y)).trans
        ((map_mul W.toV x y).trans (congrArg₂ (· * ·) (hc x).symm (hc y).symm))
  | mixed l r hl hlr =>
    let V := (v.w.adicCompletionIntegers H).toSubring
    let : Algebra V (v.w.adicCompletion H) := Algebra.ofSubsemiring V
    have hv : v.π.val ≠ 0 := fun he ↦ WithZero.exp_ne_zero
      (v.uniformizer.symm.trans ((congrArg Valued.v he).trans (map_zero _)))
    have : IsLocalization.Away (v.π : V) (v.w.adicCompletion H) :=
      V.isLocalizationAway_of_isOpen (Valued.isOpen_valuationSubring _)
        _ (pi_topologically_nilpotent v) hv.isUnit
    let f : v.w.adicCompletion H →+* W.test.carrier :=
      IsLocalization.Away.lift (S := v.w.adicCompletion H) (v.π : V) h.1
    exact ⟨f, fun a ↦ IsLocalization.Away.lift_eq v.π h.1 a,
      fun _ _ _ _ ↦ map_add f _ _, fun _ _ _ _ ↦ map_mul f _ _⟩

namespace LaurentData

private theorem zero (d : LaurentData T W B) : d.u 0 = 1 := by
  have h := d.add (rootIndex v.p 0) 0
  rw [add_zero, d.root] at h
  exact (T.punctured W).isUnit.mul_left_cancel (h.symm.trans (mul_one _).symm)

private theorem smul (d : LaurentData T W B) (n : ℕ) (i : exponents v.p) :
    d.u (n • i) = d.u i ^ n := by
  induction n with
  | zero => rw [zero_smul, d.zero, pow_zero]
  | succ n ih => rw [succ_nsmul, d.add, ih, pow_succ]

private theorem coeff_zero (d : LaurentData T W B) : d.coeff 0 = 0 :=
  (d.integral 0).trans (map_zero _)

private theorem coeff_one (d : LaurentData T W B) : d.coeff 1 = 1 :=
  (d.integral 1).trans (map_one _)

private theorem pow_plus {x : W.test.carrier} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n ∈ W.test.plus) : x ∈ W.test.plus :=
  W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨x ^ n, h⟩)))

private theorem product_order {a b : D.L} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord D (a * b) = ord D a + ord D b := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul (Valued.v.ne_zero_iff.mpr ha)
    (Valued.v.ne_zero_iff.mpr hb), Int.cast_add, neg_add, add_div]

private theorem integral_div_power {a b : D.L} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : ord D b = 1) {k : ℕ} (hk : ord D a = k) : Valued.v (a / b ^ k) ≤ 1 := by
  apply (integral_iff D _ (div_ne_zero ha (pow_ne_zero _ hb))).mpr
  rw [div_eq_mul_inv, product_order ha (inv_ne_zero (pow_ne_zero _ hb)), ord_inverse,
    ord_power, ht, hk, mul_one, add_neg_cancel]

private theorem integral_mul_power {a b : D.L} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : ord D b = 1) {k : ℕ} (hk : ord D a = -(k : ℚ)) : Valued.v (a * b ^ k) ≤ 1 := by
  apply (integral_iff D _ (mul_ne_zero ha (pow_ne_zero _ hb))).mpr
  rw [product_order ha (pow_ne_zero _ hb), ord_power, ht, hk, mul_one, neg_add_cancel]

private theorem nonneg_order (d : LaurentData T W B)
    {i : exponents v.p} {a : v.w.adicCompletion H} (ha : a ≠ 0) {k : ℕ}
    (hk : ord (baseField v) a = k) {m n : ℕ} (hn : n ≠ 0)
    (hi : 0 ≤ (n : ℚ) * i.val + m * k)
    (hr : ∃ b ∈ W.test.plus, W.toV v.π ^ n = T.root W 0 ^ m * b) :
    d.u i * d.coeff a ∈ W.test.plus := by
  obtain ⟨b, hb, he⟩ := hr
  have hp : v.π.val ≠ 0 := fun h ↦ WithZero.exp_ne_zero
    (v.uniformizer.symm.trans ((congrArg Valued.v h).trans (map_zero _)))
  have hv : Valued.v (a / v.π.val ^ k) ≤ 1 := by
    exact integral_div_power (D := baseField v) ha hp (ord_pi (baseField v)) hk
  let z : v.w.adicCompletionIntegers H := ⟨_, hv⟩
  have hc : d.coeff a = W.toV v.π ^ k * W.toV z := by
    have h : (v.π ^ k * z : v.w.adicCompletionIntegers H).val = a :=
      mul_div_cancel₀ _ (pow_ne_zero _ hp)
    exact (congrArg d.coeff h.symm).trans ((d.integral _).trans (by rw [map_mul, map_pow]))
  have hpos := d.pos (n • i + (m * k) • rootIndex v.p 0) (by
    simpa only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, rootIndex, pow_zero, inv_one,
      nsmul_eq_mul, mul_one, Nat.cast_mul] using hi)
  rw [d.add, d.smul, d.smul, d.root, pow_mul] at hpos
  apply pow_plus (W := W) hn
  rw [hc, mul_pow, mul_pow, ← pow_mul, mul_comm k n, pow_mul, he, mul_pow,
    ← mul_assoc, ← mul_assoc]
  exact W.test.plus.mul_mem (W.test.plus.mul_mem hpos (W.test.plus.pow_mem hb _))
    (W.test.plus.pow_mem (W.map_plus z) _)

private theorem neg_order (d : LaurentData T W B)
    {i : exponents v.p} {a : v.w.adicCompletion H} (ha : a ≠ 0) (ha' : allowed v B a)
    {k : ℕ} (hk : ord (baseField v) a = -(k : ℚ)) {m n : ℕ} (hn : n ≠ 0)
    (hi : 0 ≤ (n : ℚ) * i.val - m * k)
    (hr : ∃ b ∈ W.test.plus, T.root W 0 ^ m = W.toV v.π ^ n * b) :
    d.u i * d.coeff a ∈ W.test.plus := by
  obtain ⟨b, hb, he⟩ := hr
  have hp : v.π.val ≠ 0 := fun h ↦ WithZero.exp_ne_zero
    (v.uniformizer.symm.trans ((congrArg Valued.v h).trans (map_zero _)))
  have hv : Valued.v (a * v.π.val ^ k) ≤ 1 := by
    exact integral_mul_power (D := baseField v) ha hp (ord_pi (baseField v)) hk
  have hc : d.coeff a * W.toV v.π ^ k ∈ W.test.plus := by
    have h : allowed v B (v.π.val ^ k) :=
      fun _ _ _ ↦ (v.π ^ k : v.w.adicCompletionIntegers H).property
    have eq : d.coeff (v.π.val ^ k) = W.toV v.π ^ k :=
      (d.integral (v.π ^ k)).trans (map_pow _ _ _)
    rw [← eq, ← d.mul ha' h]
    exact (d.integral ⟨_, hv⟩).symm ▸ W.map_plus _
  let j := n • i - (m * k) • rootIndex v.p 0
  have hpos := d.pos j (by
    simpa only [j, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, rootIndex, pow_zero, inv_one,
      nsmul_eq_mul, mul_one, Nat.cast_mul] using hi)
  have h : d.u i ^ n = d.u j * ((W.toV v.π ^ n * b) ^ k) := by
    rw [← he, ← pow_mul, ← d.root, ← d.smul (m * k), ← d.add,
      show j + (m * k) • rootIndex v.p 0 = n • i from sub_add_cancel _ _, d.smul]
  apply pow_plus (W := W) hn
  have eq : (d.u i * d.coeff a) ^ n = d.u j * (b ^ k * (d.coeff a * W.toV v.π ^ k) ^ n) := by
    rw [mul_pow, h, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n k]
    rw [mul_assoc, mul_comm (W.toV v.π ^ (k * n)), mul_assoc, mul_comm (W.toV v.π ^ (k * n))]
  rw [eq]
  exact W.test.plus.mul_mem hpos
    (W.test.plus.mul_mem (W.test.plus.pow_mem hb _) (W.test.plus.pow_mem hc _))

private def EndBound (B : Band) (i : exponents v.p) (a : v.w.adicCompletion H) (c : ℚ) : Prop :=
  match B with
  | .integral N _ => c ≤ weight (baseField v) N i a
  | .mixed l r _ _ => c ≤ weight (baseField v) l i a ∧ c ≤ weight (baseField v) r i a

-- Use the left endpoint for coefficients of nonnegative order and the right
-- endpoint for negative order. Integral closedness removes the denominator power.
private theorem term_plus (d : LaurentData T W B) (i : exponents v.p) (a : v.w.adicCompletion H)
    (ha : a ≠ 0) (had : allowed v B a) (hw : EndBound (v := v) B i a 0) :
    d.u i * d.coeff a ∈ W.test.plus := by
  let z := -WithZero.log (Valued.v a)
  have hz : ord (baseField v) a = z := by
    simp only [ord, baseField, PNat.one_coe, Nat.cast_one, div_one, z, Int.cast_neg]
    rfl
  rcases le_or_gt 0 z with h | h
  · have hk : ord (baseField v) a = (z.toNat : ℚ) := by
      rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg h]
    cases B with
    | integral N hN =>
      apply d.nonneg_order ha hk (m := N) one_ne_zero
      · simpa only [EndBound, weight, hk, Nat.cast_one, one_mul] using hw
      · rw [pow_one]; exact d.fac
    | mixed l r hl hlr =>
      apply d.nonneg_order ha hk l.den_ne_zero _ d.fac.2.1
      have hw' : 0 ≤ i.val + l * ↑z.toNat := by simpa only [weight, hk] using hw.1
      rw [num_eq_mul_den hl.le]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) l.den) hw']
  · have hk : ord (baseField v) a = -((-z).toNat : ℚ) := by
      rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr h.le), Int.cast_neg, neg_neg]
    cases B with
    | integral N hN =>
      have ho := (integral_iff (baseField v) a ha).mp (had N hN rfl)
      rw [hz] at ho
      exact (h.not_ge (by exact_mod_cast ho)).elim
    | mixed l r hl hlr =>
      apply d.neg_order ha had hk r.den_ne_zero _ d.fac.2.2
      have hw' : 0 ≤ i.val + r * -↑(-z).toNat := by simpa only [weight, hk] using hw.2
      rw [num_eq_mul_den (hl.trans hlr).le]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) r.den) hw']

-- Subtracting n from every exponent divides the terms by t^n. A uniform weight
-- bound then puts every quotient in the bounded plus ring.
private theorem small (d : LaurentData T W B) (U : Set W.test.carrier) (hU : U ∈ nhds 0) :
    ∃ n : ℕ, ∀ (i : exponents v.p) (a : v.w.adicCompletion H), allowed v B a →
      (a ≠ 0 → EndBound (v := v) B i a n) → d.u i * d.coeff a ∈ U := by
  have hb := Huber.IsUniform.isBounded_powerBoundedSubring.subset W.test.le_powerBounded
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset (T.punctured W).isTopologicallyNilpotent hU
  refine ⟨n, fun i a had hw ↦ ?_⟩
  by_cases ha : a = 0
  · rw [ha, d.coeff_zero, mul_zero]
    exact mem_of_mem_nhds hU
  let j := i - n • rootIndex v.p 0
  have hj : EndBound (v := v) B j a 0 := by
    have h (r : ℚ) (hr : (n : ℚ) ≤ weight (baseField v) r i a) :
        0 ≤ weight (baseField v) r j a := by
      simp only [weight, j, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, nsmul_eq_mul,
        rootIndex, pow_zero, inv_one, mul_one] at hr ⊢
      linarith only [hr]
    cases B with
    | integral => exact h _ (hw ha)
    | mixed => exact ⟨h _ (hw ha).1, h _ (hw ha).2⟩
  apply hn
  refine ⟨_, Set.mem_singleton _, _, d.term_plus j a ha had hj, ?_⟩
  dsimp only
  rw [← mul_assoc, ← d.root, ← d.smul, ← d.add, add_comm,
    show j + n • rootIndex v.p 0 = i from sub_add_cancel _ _]

variable {Z : LaurentChart (baseField v) B}

private theorem permitted (Z : LaurentChart (baseField v) B) (x : Z.test.carrier)
    (i : exponents v.p) : allowed v B (Z.coeff x i) := by
  rintro N hN rfl
  exact (Z.expands x).1 i

private def term (d : LaurentData T W B) (Z : LaurentChart (baseField v) B)
    (x : Z.test.carrier) (i : exponents v.p) : W.test.carrier := d.u i * d.coeff (Z.coeff x i)

private theorem summable (d : LaurentData T W B) (Z : LaurentChart (baseField v) B)
    (x : Z.test.carrier) : Summable (d.term Z x) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  intro U hU
  obtain ⟨n, hn⟩ := d.small U hU
  have he := Z.expands x
  apply Filter.mem_map.mpr
  cases B with
  | integral N hN =>
    filter_upwards [(he.2 n).eventually_cofinite_notMem] with i hi
    exact hn i _ (permitted Z x i) fun ha ↦ le_of_not_ge (fun h ↦ hi ⟨ha, h⟩)
  | mixed l r hl hlr =>
    filter_upwards [(he.1 n).eventually_cofinite_notMem,
      (he.2 n).eventually_cofinite_notMem] with i hi hi'
    exact hn i _ (permitted Z x i) fun ha ↦
      ⟨le_of_not_ge (fun h ↦ hi ⟨ha, h⟩), le_of_not_ge (fun h ↦ hi' ⟨ha, h⟩)⟩

private theorem zero_term (d : LaurentData T W B) (i : exponents v.p) :
    d.u i * d.coeff (0 : (baseField v).L) = 0 :=
  (congrArg (d.u i * ·) d.coeff_zero).trans (mul_zero _)

private def eval (d : LaurentData T W B) (Z : LaurentChart (baseField v) B) :
    Z.test.carrier →+ W.test.carrier where
  toFun x := ∑' i, d.term Z x i
  map_zero' := by simp only [term, map_zero, Pi.zero_apply, d.zero_term, tsum_zero]
  map_add' x y := by
    rw [← (d.summable Z x).tsum_add (d.summable Z y)]
    exact tsum_congr fun i ↦ by
      simp only [term, map_add, Pi.add_apply]
      exact (congrArg (d.u i * ·) (d.sum (permitted Z x i) (permitted Z y i))).trans (mul_add _ _ _)

private theorem hasSum (d : LaurentData T W B) (Z : LaurentChart (baseField v) B)
    (x : Z.test.carrier) : HasSum (d.term Z x) (d.eval Z x) := (d.summable Z x).hasSum

private theorem continuous (d : LaurentData T W B) (Z : LaurentChart (baseField v) B) :
    Continuous (d.eval Z) := by
  apply continuous_of_continuousAt_zero (d.eval Z)
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
  obtain ⟨n, hn⟩ := d.small V (V.isOpen.mem_nhds V.zero_mem)
  apply (Z.topology _).mpr
  refine ⟨-(n : ℚ), fun x hx ↦ hV ?_⟩
  have h (i) : d.term Z x i ∈ V := by
    apply hn i _ (permitted Z x i)
    intro ha
    cases B with
    | integral => simpa only [EndBound, neg_neg] using hx i ha
    | mixed =>
      exact ⟨by simpa only [neg_neg] using hx.1 i ha, by simpa only [neg_neg] using hx.2 i ha⟩
  exact V.isClosed.mem_of_tendsto (d.hasSum Z x)
    (Filter.Eventually.of_forall fun _ ↦ V.sum_mem fun i _ ↦ h i)

private theorem gauss_plus (x : ChartPoint T A) {f : A.test.carrier} (hf : f ∈ A.test.plus)
    (q : MulRingNorm A.test.carrier) (hq : Continuous q) : q f ≤ 1 := by
  let t : A.test.carrier := T.root x.testOverV 0
  have ht := T.punctured x.testOverV
  have ht₀ : 0 < q t := lt_of_le_of_ne (apply_nonneg q _) ((ht.isUnit.map q).ne_zero).symm
  have hball : {b | q b < 1} ∈ nhds (0 : A.test.carrier) :=
    hq.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Iio_mem_nhds zero_lt_one)
  have ha := Huber.mem_powerBoundedSubring.mp (A.test.le_powerBounded hf)
  obtain ⟨m, hm⟩ := (Huber.isPowerBounded_iff.mp ha).exists_pow_mul_subset
    ht.isTopologicallyNilpotent hball
  by_contra! hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / q t ^ m) hx
  have hsmall : q (t ^ m * f ^ n) < 1 := hm (Set.mul_mem_mul (Set.mem_singleton _) ⟨n, rfl⟩)
  rw [map_mul, map_pow, map_pow, mul_comm] at hsmall
  exact ((div_lt_iff₀ (pow_pos ht₀ _)).mp hn).not_ge hsmall.le

private theorem plus (d : LaurentData T W B) (x : ChartPoint T Z)
    (f : Z.test.carrier) (hf : f ∈ Z.test.plus) : d.eval Z f ∈ W.test.plus := by
  have h (i) : d.term Z f i ∈ W.test.plus := by
    by_cases ha : Z.coeff f i = 0
    · simp only [term, ha, d.zero_term, Subring.zero_mem]
    apply d.term_plus _ _ ha (permitted Z f i)
    have bound (r : ℚ) (hr : match B with
        | .integral N _ => r = N
        | .mixed a b _ _ => r = a ∨ r = b) : 0 ≤ weight (baseField v) r i (Z.coeff f i) := by
      obtain ⟨q, hq, h⟩ := Z.gauss r (by cases B <;> exact hr)
      have hb := (h f 0).mp (by
        simpa only [Rat.cast_zero, Real.rpow_zero] using gauss_plus x hf q hq)
      simpa only [neg_zero] using hb i ha
    cases B with
    | integral N => exact bound N rfl
    | mixed l r => exact ⟨bound l (Or.inl rfl), bound r (Or.inr rfl)⟩
  exact (W.test.plus.toAddSubgroup.isClosed_of_isOpen W.test.isOpen_plus).mem_of_tendsto
    (d.hasSum Z f) (Filter.Eventually.of_forall fun _ ↦ W.test.plus.sum_mem fun i _ ↦ h i)

private theorem eval_mono (d : LaurentData T W B) {f : Z.test.carrier}
    {j : exponents v.p} {a : (baseField v).L}
    (hf : ∀ i, Z.coeff f i = if i = j then a else 0) :
    d.eval Z f = d.u j * d.coeff a := by
  have h (i : exponents v.p) (hi : i ≠ j) : d.term Z f i = 0 := by
    rw [term, hf, ite_eq_right hi]
    exact d.zero_term i
  rw [(d.hasSum Z f).unique (hasSum_single j h), term, hf, ite_eq_left rfl]

private theorem mul_mono (d : LaurentData T W B) {f : Z.test.carrier}
    {j : exponents v.p} {a : (baseField v).L}
    (hf : ∀ i, Z.coeff f i = if i = j then a else 0)
    (ha : allowed v B a) (g : Z.test.carrier) :
    d.eval Z (f * g) = d.eval Z f * d.eval Z g := by
  rw [d.eval_mono hf]
  apply (d.hasSum Z _).unique
  apply (Equiv.addRight j).hasSum_iff.mp
  have he : d.term Z (f * g) ∘ (Equiv.addRight j) =
      fun i ↦ (d.u j * d.coeff a) * d.term Z g i := by
    funext i
    simp only [Function.comp_apply, Equiv.coe_addRight, term, monomial_mul_coeff hf,
      add_sub_cancel_right]
    rw [add_comm i, d.add]
    exact (congrArg ((d.u j * d.u i) * ·) (d.mul ha (permitted Z g i))).trans
      (mul_mul_mul_comm _ _ _ _)
  rw [he]
  exact (d.hasSum Z g).mul_left _

-- Translation of indices handles a monomial factor. Density gives the general case.
private theorem eval_mul (d : LaurentData T W B) (Z : LaurentChart (baseField v) B)
    (f g : Z.test.carrier) : d.eval Z (f * g) = d.eval Z f * d.eval Z g := by
  classical
  have hc : IsClosed {y : Z.test.carrier | d.eval Z (y * g) = d.eval Z y * d.eval Z g} :=
    isClosed_eq ((d.continuous Z).comp (continuous_id.mul continuous_const))
      ((d.continuous Z).mul continuous_const)
  refine closure_minimal ?_ hc (Z.dense f)
  intro y hy
  have hf : (Function.support (Z.coeff y)).Finite := hy
  choose a ha using fun i ↦ exists_monomial Z i (Z.coeff y i) (permitted Z y i)
  have he : y = ∑ i ∈ hf.toFinset, a i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, ha, Finset.sum_ite_eq, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  rw [Set.mem_ofPred_eq, he, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ d.mul_mono (ha i) (permitted Z y i) g

private theorem chart_hom (d : LaurentData T W B) (x : ChartPoint T Z) :
    ∃ f : Z.test ⟶ W.test, f.toRingHom.comp x.toV = W.toV ∧
      ∀ i, f.toRingHom (T.root x.testOverV i) = T.root W i := by
  have hzero (i : exponents v.p) : i.val = 0 ↔ i = 0 :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  let F : Z.test.carrier →+* W.test.carrier :=
    { (d.eval Z) with
      map_one' := by
        have h : ∀ i, Z.coeff 1 i = if i = 0 then 1 else 0 := by
          intro i
          simp only [Z.one, hzero]
        exact (d.eval_mono h).trans ((congrArg₂ (· * ·) d.zero d.coeff_one).trans (mul_one _))
      map_mul' := d.eval_mul Z }
  have hc : F.comp x.toV = W.toV := by
    apply RingHom.ext
    intro b
    have h : ∀ i, Z.coeff (x.toV b) i = if i = 0 then
        algebraMap (v.w.adicCompletion H) (baseField v).L b else 0 := by
      intro i
      simp only [x.constants, hzero]
    exact (d.eval_mono h).trans ((congrArg₂ (· * ·) d.zero (d.integral b)).trans (one_mul _))
  have he : F.comp Z.test.algebraMapB = W.test.algebraMapB := by
    rw [← x.commutes, ← RingHom.comp_assoc, hc, W.commutes]
  refine ⟨⟨F, d.continuous Z, d.plus x, he⟩, hc, fun i ↦ ?_⟩
  have h : ∀ j, Z.coeff (T.root x.testOverV i) j = if j = rootIndex v.p i then 1 else 0 := by
    intro j
    simpa only [ChartPoint.testOverV, Subtype.val_inj] using x.roots i j
  exact (d.eval_mono h).trans ((congrArg₂ (· * ·) (d.root i) d.coeff_one).trans (mul_one _))

end LaurentData

end LaurentEvaluation

/-- Paper: Complete IV.1.4.2, p. 386. Universal property over the ground
field. It applies to every choice of the integral elements on the source. -/
theorem ChartPoint.factor_iff {A : LaurentChart (baseField v) B} (x : ChartPoint T A)
    (W : IntegralLocalTest M v.w) :
    Factors T W B ↔ Nonempty (IntegralLocalTest.Hom x.testOverV W) := by
  constructor
  · intro h
    obtain ⟨d⟩ := laurent_data h
    obtain ⟨f, hc, ht⟩ := d.chart_hom x
    exact ⟨⟨⟨f, x.map_of_roots W f hc ht⟩, hc⟩⟩
  · rintro ⟨φ⟩
    exact x.factors_of_hom W φ

/-- Paper: Complete IV.1.4.2, p. 386. Each completed rank-one residue
field of an integral local test belongs to a chart, with its given tower point. -/
theorem chart_cover (T : TowerParameter v M) (W : IntegralLocalTest M v.w)
    {ϖ : W.test.carrier} (hϖ : Huber.IsPseudoUniformizer ϖ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (z : RankOneSpectrum W.test ϖ ρ) :
    ∃ (B : Band) (A : LaurentChart (baseField v) B) (x : ChartPoint T A)
      (f : A.test ⟶ z.residueFieldTest hρ hρ'),
      B.contains (z.seminorm (T.root W 0)) (z.seminorm (W.toV v.π)) ∧
      x.pt.map f = W.pt.map (z.residueFieldTestHom hρ hρ') ∧
      f.toRingHom.comp x.toV = z.residueMap.comp W.toV := by
  clear hϖ
  let f := z.residueFieldTestHom hρ hρ'
  let Z : IntegralLocalTest M v.w :=
    { test := z.residueFieldTest hρ hρ'
      pt := W.pt.map f
      toV := f.toRingHom.comp W.toV
      continuous_toV := f.continuous_toRingHom.comp W.continuous_toV
      map_plus := fun a ↦ f.map_mem_plus _ (W.map_plus a)
      commutes := by rw [RingHom.comp_assoc, W.commutes, f.commutes] }
  let φ : IntegralLocalTest.Hom W Z := ⟨⟨f, rfl⟩, rfl⟩
  have ht := T.punctured W
  have hπV : IsTopologicallyNilpotent v.π :=
    tendsto_subtype_rng.mpr (pi_topologically_nilpotent v)
  have ht₀ : 0 < z.seminorm (T.root W 0) :=
    lt_of_le_of_ne (apply_nonneg z.seminorm _) ((ht.isUnit.map z.seminorm).ne_zero).symm
  obtain ⟨C, hC⟩ := exists_band ht₀
    (mul_seminorm_lt_one _ z.continuous_seminorm ht.isTopologicallyNilpotent)
    (apply_nonneg z.seminorm _) (mul_seminorm_lt_one _ z.continuous_seminorm
      (hπV.map W.continuous_toV))
  let t : z.CompletedResidueField := T.root Z 0
  let p : z.CompletedResidueField := Z.toV v.π
  have hf : f.toRingHom = z.residueMap := z.residueFieldTestHom_toRingHom hρ hρ'
  have ht' : ‖t‖ = z.seminorm (T.root W 0) := by
    have he : t = z.residueMap (T.root W 0) :=
      (map_root T φ 0).symm.trans (RingHom.congr_fun hf _)
    exact (congrArg (fun y : z.CompletedResidueField ↦ ‖y‖) he).trans (z.norm_residueMap _)
  have hp' : ‖p‖ = z.seminorm (W.toV v.π) := by
    have he : p = z.residueMap (W.toV v.π) := RingHom.congr_fun hf _
    exact (congrArg (fun y : z.CompletedResidueField ↦ ‖y‖) he).trans (z.norm_residueMap _)
  have hc' : C.contains ‖t‖ ‖p‖ := by rwa [ht', hp']
  have hfact : Factors T Z C := by
    cases C with
    | integral N hN =>
      have htn : 0 < ‖t ^ N‖ := by rw [norm_pow, ht']; exact pow_pos ht₀ _
      have hle : ‖p‖ ≤ ‖t ^ N‖ := by rw [norm_pow]; exact hc'.2.2.2.2
      exact ⟨p / t ^ N, quotient_norm_le_one htn hle,
        (mul_div_cancel₀ _ (norm_pos_iff.mp htn)).symm⟩
    | mixed a b ha hab =>
      have hpn : 0 < ‖p‖ := hc'.2.2.1
      have htt : 0 < ‖t ^ a.num.toNat‖ := by rw [norm_pow, ht']; exact pow_pos ht₀ _
      have hpp : 0 < ‖p ^ b.den‖ := by rw [norm_pow]; exact pow_pos hpn _
      refine ⟨(norm_pos_iff.mp hpn).isUnit, ⟨p ^ a.den / t ^ a.num.toNat, ?_, ?_⟩,
        ⟨t ^ b.num.toNat / p ^ b.den, ?_, ?_⟩⟩
      · exact quotient_norm_le_one htt (by rw [norm_pow, norm_pow]; exact hc'.2.2.2.1)
      · exact (mul_div_cancel₀ _ (norm_pos_iff.mp htt)).symm
      · exact quotient_norm_le_one hpp (by rw [norm_pow, norm_pow]; exact hc'.2.2.2.2)
      · exact (mul_div_cancel₀ _ (norm_pos_iff.mp hpp)).symm
  obtain ⟨A⟩ := laurentChart_nonempty (baseField v) C
  obtain ⟨x⟩ := chartPoint_nonempty T A
  obtain ⟨ψ⟩ := (x.factor_iff Z).mp hfact
  exact ⟨C, A, x, ψ.hom, hC, ψ.map_pt, ψ.comm_toV.trans
    (congrArg (fun g ↦ g.comp W.toV) hf)⟩

section MixedLocalization

private theorem integral_locally_extends (W : IntegralLocalTest M v.w) (hπ : IsUnit (W.toV v.π)) :
    ∃! Z : LocalTestOverX M v.w, Z.integral = W := by
  let V := (v.w.adicCompletionIntegers H).toSubring
  let : Algebra V (v.w.adicCompletion H) := Algebra.ofSubsemiring V
  have hV : IsOpen (V : Set (v.w.adicCompletion H)) := Valued.isOpen_valuationSubring _
  have hv : (v.π : v.w.adicCompletion H) ≠ 0 := by
    intro h
    have hu := v.uniformizer
    rw [h, map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  have : IsLocalization.Away (v.π : V) (v.w.adicCompletion H) :=
    V.isLocalizationAway_of_isOpen hV _ (pi_topologically_nilpotent v) hv.isUnit
  let f : v.w.adicCompletion H →+* W.test.carrier :=
    IsLocalization.Away.lift (S := v.w.adicCompletion H) (v.π : V) hπ
  have hf (b : V) : f b = W.toV b := IsLocalization.Away.lift_eq v.π hπ b
  have hcomp : f.comp (v.w.adicCompletionIntegers H).subtype = W.toV := RingHom.ext hf
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f
    have hm : Filter.map (fun b : V ↦ (b : v.w.adicCompletion H)) (nhds 0) = nhds 0 :=
      hV.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : V)
    rw [ContinuousAt, ← hm, Filter.tendsto_map'_iff]
    simpa only [Function.comp_def, hf, map_zero] using W.continuous_toV.tendsto 0
  let Z : LocalTestOverX M v.w :=
    { toTestOverX := W.toTestOverX
      toK := f
      continuous_toK := hcont
      toK_map_plus := fun b hb ↦ by
        rw [hf (⟨b, hb⟩ : V)]
        exact W.map_plus _
      toK_comp_algebraMapB := by
        ext b
        exact (hf (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).trans
          (RingHom.congr_fun W.commutes b) }
  have hZ : Z.integral = W := by
    cases W
    dsimp only [Z, LocalTestOverX.integral]
    congr
  refine ⟨Z, hZ, ?_⟩
  intro U hU
  have he := congrArg IntegralLocalTest.toTestOverX (hU.trans hZ.symm)
  cases U with
  | mk U g hg hp hc =>
    change U = W.toTestOverX at he
    subst U
    have hgf : g.comp (v.w.adicCompletionIntegers H).subtype = W.toV := by
      have hh := congrArg (fun S : IntegralLocalTest M v.w ↦
        (⟨S.test, S.toV⟩ : Σ R : UniformTateTest (𝓞 H),
          v.w.adicCompletionIntegers H →+* R.carrier)) hU
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    have hh : g = f := IsLocalization.ringHom_ext (Submonoid.powers (v.π : V))
      (hgf.trans hcomp.symm)
    cases hh
    rfl

end MixedLocalization

/-- Paper: Complete IV.1.4.2, p. 386. On every closed mixed annulus π
is invertible and the chart is a test over K. -/
theorem ChartPoint.mixed {a b : ℚ} {ha : 0 < a} {hab : a < b}
    {A : LaurentChart D (.mixed a b ha hab)} (x : ChartPoint T A) :
    ∃! W : LocalTestOverX M v.w, W.integral = x.testOverV :=
  integral_locally_extends x.testOverV (chart_pi_isUnit x)

/-- Paper: Complete IV.1.4.2, p. 386. Restricting coefficients also
restricts the chart's actual tower point. -/
theorem ChartPoint.restrict {C : Band} {Z : LaurentChart D C} (x : ChartPoint T A)
    (y : ChartPoint T Z) (f : A.test ⟶ Z.test)
    (hf : ∀ b, Z.coeff (f.toRingHom b) = A.coeff b) :
    x.pt.map f = y.pt ∧ f.toRingHom.comp x.toV = y.toV := by
  have hV : f.toRingHom.comp x.toV = y.toV := RingHom.ext fun b ↦ Z.ext fun i ↦ by
    rw [RingHom.comp_apply, congrFun (hf (x.toV b)) i, x.constants, y.constants]
  refine ⟨x.map_of_roots y.testOverV f hV fun i ↦ Z.ext fun j ↦ ?_, hV⟩
  exact (congrFun (hf _) j).trans ((x.roots i j).trans (y.roots i j).symm)

variable {N : ℕ}

section Reduction

variable {hN : 1 < N} {A₀ : LaurentChart (baseField v) (.integral N hN)}

private theorem pi_value_nonzero (v : ChartPlace H) : (v.π : v.w.adicCompletion H) ≠ 0 := by
  intro h
  have hv := v.uniformizer
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

private theorem residue_zero_iff_value_lt (b : v.w.adicCompletionIntegers H) :
    IsLocalRing.residue _ b = 0 ↔ Valued.v b.val < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨lt_of_le_of_ne b.property, ne_of_lt⟩

private theorem value_le_pi {a : v.w.adicCompletion H} (ha : Valued.v a < 1) :
    Valued.v a ≤ Valued.v (v.π : v.w.adicCompletion H) := by
  rw [v.uniformizer]
  by_cases hz : Valued.v a = 0
  · rw [hz]
    exact zero_le
  · apply (WithZero.log_le_iff_le_exp hz).mp
    rw [← WithZero.exp_zero] at ha
    have hh := (WithZero.log_lt_iff_lt_exp hz).mpr ha
    omega

/-- Reduce the integral Laurent coefficients before passing to the quotient by π. -/
private def integralReduction (Z : LaurentChart (baseField v) (.integral N hN)) :
    Z.test.carrier →+ (exponents v.p → IsLocalRing.ResidueField (v.w.adicCompletionIntegers H)) where
  toFun f i := IsLocalRing.residue _ ⟨Z.coeff f i, (Z.expands f).1 i⟩
  map_zero' := by
    funext i
    have he : (⟨Z.coeff 0 i, (Z.expands 0).1 i⟩ : v.w.adicCompletionIntegers H) = 0 :=
      Subtype.ext (congrFun (Z.coeff.map_zero) i)
    rw [he, map_zero, Pi.zero_apply]
  map_add' f g := by
    funext i
    have he : (⟨Z.coeff (f + g) i, (Z.expands (f + g)).1 i⟩ : v.w.adicCompletionIntegers H) =
        ⟨Z.coeff f i, (Z.expands f).1 i⟩ + ⟨Z.coeff g i, (Z.expands g).1 i⟩ :=
      Subtype.ext (congrFun (Z.coeff.map_add f g) i)
    rw [he, map_add]
    rfl

private theorem integralReduction_apply {f : A₀.test.carrier} {i : exponents v.p}
    (b : v.w.adicCompletionIntegers H) (hb : A₀.coeff f i = b.val) :
    integralReduction A₀ f i = IsLocalRing.residue _ b :=
  congrArg (IsLocalRing.residue _) (Subtype.ext hb)

private theorem ord_product {a b : D.L} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord D (a * b) = ord D a + ord D b := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul (Valued.v.ne_zero_iff.mpr ha)
    (Valued.v.ne_zero_iff.mpr hb), Int.cast_add, neg_add, add_div]

private theorem integralReduction_kernel (x : ChartPoint T A₀) (f : A₀.test.carrier) :
    integralReduction A₀ f = 0 ↔ f ∈ Ideal.span {x.toV v.π} := by
  let p : (baseField v).L := v.π.val
  have hp : p ≠ 0 := pi_value_nonzero v
  have hπ (i : exponents v.p) : A₀.coeff (x.toV v.π) i = if i = 0 then p else 0 := by
    have hid : algebraMap (v.w.adicCompletion H) (baseField v).L v.π = p := rfl
    rw [coeff_uniformizer, hid]
  let ν : Valuation (baseField v).L (WithZero (Multiplicative ℤ)) := Valued.v
  have hνp : ν p ≠ 0 := (map_ne_zero ν).mpr hp
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hf
    let a (i : exponents v.p) : (baseField v).L := A₀.coeff f i / p
    have ha (i : exponents v.p) : Valued.v (a i) ≤ 1 := by
      let b : v.w.adicCompletionIntegers H := ⟨A₀.coeff f i, (A₀.expands f).1 i⟩
      have hz : IsLocalRing.residue _ b = 0 :=
        ((integralReduction_apply b rfl).symm.trans (congrFun hf i))
      rw [show a i = A₀.coeff f i / p from rfl, map_div₀, div_le_one₀
        (pos_iff_ne_zero.mpr hνp)]
      exact value_le_pi ((residue_zero_iff_value_lt b).mp hz)
    have hw (i : exponents v.p) (hi : a i ≠ 0) :
        weight (baseField v) N i (A₀.coeff f i) = weight (baseField v) N i (a i) + N := by
      have he : A₀.coeff f i = a i * p := ((div_mul_cancel₀ _ hp).symm)
      have hlog : ord (baseField v) (a i * p) = ord (baseField v) (a i) + 1 := by
        exact (ord_product hi hp).trans (congrArg (ord (baseField v) (a i) + ·) (ord_pi _))
      rw [weight, weight, he, hlog]
      ring
    have hc : Converges (baseField v) N a := fun c ↦ ((A₀.expands f).2 (c + N)).subset
      (fun i hi ↦ ⟨fun h ↦ hi.1 (by rw [show a i = A₀.coeff f i / p from rfl, h, zero_div]),
        (hw i hi.1).trans_le (add_le_add_left hi.2 _)⟩)
    obtain ⟨g, hg, _⟩ := A₀.existsUnique_of_expands a ⟨ha, hc⟩
    refine ⟨g, A₀.ext fun i ↦ ?_⟩
    rw [monomial_mul_coeff hπ, sub_zero, congrFun hg]
    exact (mul_div_cancel₀ _ hp).symm
  · rintro ⟨g, rfl⟩
    funext i
    let b : v.w.adicCompletionIntegers H := ⟨A₀.coeff g i, (A₀.expands g).1 i⟩
    have hcoeff : A₀.coeff (x.toV v.π * g) i = (v.π * b).val := by
      rw [monomial_mul_coeff hπ, sub_zero]
      rfl
    have hπ₀ : IsLocalRing.residue _ v.π = 0 := (residue_zero_iff_value_lt _).mpr
      (v.uniformizer.trans_lt (WithZero.exp_lt_one_iff.mpr (by decide)))
    rw [integralReduction_apply _ hcoeff, map_mul, hπ₀, zero_mul]
    rfl

private theorem integralReduction_lift
    (a : exponents v.p → IsLocalRing.ResidueField (v.w.adicCompletionIntegers H))
    (ha : ∀ c : ℚ, Set.Finite {i | a i ≠ 0 ∧ i.val ≤ c}) :
    ∃ f : A₀.test.carrier, integralReduction A₀ f = a ∧
      ∀ i, A₀.coeff f i = 0 ↔ a i = 0 := by
  have hl (i : exponents v.p) : ∃ b : v.w.adicCompletionIntegers H,
      IsLocalRing.residue _ b = a i ∧ (b.val = 0 ↔ a i = 0) := by
    by_cases hi : a i = 0
    · exact ⟨0, (map_zero _).trans hi.symm, iff_of_true rfl hi⟩
    · obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (a i)
      refine ⟨b, hb, ⟨fun h ↦ ?_, fun h ↦ (hi h).elim⟩⟩
      exact hb.symm.trans (by rw [show b = 0 from Subtype.ext h, map_zero])
  choose b hb hz using hl
  let d (i : exponents v.p) : (baseField v).L := (b i).val
  have hc : Converges (baseField v) N d := fun c ↦ (ha c).subset fun i hi ↦ by
    have ho := (integral_iff (baseField v) _ hi.1).mp (b i).property
    exact ⟨mt (hz i).mpr hi.1, (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg N) ho)).trans hi.2⟩
  obtain ⟨f, hf, _⟩ := A₀.existsUnique_of_expands d ⟨fun i ↦ (b i).property, hc⟩
  exact ⟨f, funext fun i ↦ (integralReduction_apply (b i) (congrFun hf i)).trans (hb i),
    fun i ↦ (congrArg (· = 0) (congrFun hf i)).to_iff.trans (hz i)⟩

private theorem integralReduction_finite (f : A₀.test.carrier) (c : ℚ) :
    Set.Finite {i | integralReduction A₀ f i ≠ 0 ∧ i.val ≤ c} :=
  ((A₀.expands f).2 c).subset fun i hi ↦ by
    let b : v.w.adicCompletionIntegers H := ⟨A₀.coeff f i, (A₀.expands f).1 i⟩
    have hr : IsLocalRing.residue _ b ≠ 0 := (integralReduction_apply b rfl) ▸ hi.1
    have hv : Valued.v b.val = 1 :=
      b.property.antisymm (le_of_not_gt (mt (residue_zero_iff_value_lt b).mpr hr))
    have hz : A₀.coeff f i ≠ 0 := fun hz ↦ hr (by rw [show b = 0 from Subtype.ext hz, map_zero])
    have ho : ord (baseField v) (A₀.coeff f i) = 0 := by
      change -((WithZero.log (Valued.v b.val) : ℤ) : ℚ) / _ = 0
      simp only [hv, WithZero.log_one, Int.cast_zero, neg_zero, zero_div]
    exact ⟨hz, by simpa only [weight, ho, mul_zero, add_zero] using hi.2⟩

private theorem integral_chart_nilpotent_of_positive_support (f : A₀.test.carrier)
    (hf : ∀ i, A₀.coeff f i ≠ 0 → 0 < i.val) : IsTopologicallyNilpotent f := by
  have hw (i : exponents v.p) (hi : A₀.coeff f i ≠ 0) :
      0 < weight (baseField v) N i (A₀.coeff f i) :=
    add_pos_of_pos_of_nonneg (hf i hi) (mul_nonneg (Nat.cast_nonneg N)
      ((integral_iff _ _ hi).mp ((A₀.expands f).1 i)))
  have hmin : ∃ δ : ℚ, 0 < δ ∧ ∀ i, A₀.coeff f i ≠ 0 →
      δ ≤ weight (baseField v) N i (A₀.coeff f i) := by
    let w (i : exponents v.p) := weight (baseField v) N i (A₀.coeff f i)
    let S := {i | A₀.coeff f i ≠ 0 ∧ w i ≤ 1}
    by_cases hs : S.Nonempty
    · obtain ⟨j, hj, hmin⟩ := S.exists_min_image w ((A₀.expands f).2 1) hs
      refine ⟨_, hw j hj.1, fun i hi ↦ ?_⟩
      by_cases h : weight (baseField v) N i (A₀.coeff f i) ≤ 1
      · exact hmin i ⟨hi, h⟩
      · exact hj.2.trans (le_of_not_ge h)
    · exact ⟨1, zero_lt_one, fun i hi ↦ le_of_not_ge
        (fun h ↦ hs ⟨i, hi, h⟩)⟩
  obtain ⟨δ, hδ, hweights⟩ := hmin
  obtain ⟨q, _, hq⟩ := A₀.gauss N rfl
  have hp : 1 < (v.p : ℝ) := by exact_mod_cast v.prime.one_lt
  have hbound : BoundedAt (baseField v) N (-δ) (A₀.coeff f) := by
    rw [BoundedAt, neg_neg]
    exact hweights
  have hqf : q f < 1 := ((hq f (-δ)).mpr hbound).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hp (by exact_mod_cast neg_neg_of_pos hδ))
  intro U hU
  obtain ⟨c, hc⟩ := (A₀.topology U).mp hU
  have hp' : 0 < (v.p : ℝ) ^ (c : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hp) _
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg q _) hqf
  apply Filter.mem_map.mpr
  filter_upwards [hlim.eventually_le_const hp'] with n hn
  exact hc _ ((hq _ c).mp (by rwa [map_pow]))

/-- Shift the least surviving exponent to zero and normalize its coefficient.
The remaining terms have positive weight, so the geometric series gives a unit. -/
private theorem integralReduction_unit_lift {a : exponents v.p →
    IsLocalRing.ResidueField (v.w.adicCompletionIntegers H)} (ha₀ : a ≠ 0)
    (ha : ∀ c : ℚ, Set.Finite {i | a i ≠ 0 ∧ i.val ≤ c}) :
    ∃ f : A₀.test.carrier, integralReduction A₀ f = a ∧ IsUnit f := by
  obtain ⟨f, hf, hs⟩ := integralReduction_lift (A₀ := A₀) a ha
  obtain ⟨j₀, hj₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha₀ (funext h)
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ (fun i : exponents v.p ↦ i.val)
    (ha j₀.val) ⟨j₀, hj₀, le_rfl⟩
  let b : v.w.adicCompletionIntegers H := ⟨A₀.coeff f j, (A₀.expands f).1 j⟩
  have hr : IsLocalRing.residue _ b ≠ 0 :=
    ((integralReduction_apply b rfl).symm.trans (congrFun hf j)) ▸ hj.1
  have hv : Valued.v b.val = 1 :=
    b.property.antisymm (le_of_not_gt (mt (residue_zero_iff_value_lt b).mpr hr))
  let d : (baseField v).L := b.val
  have hd : d ≠ 0 := mt (hs j).mp hj.1
  obtain ⟨g, hg⟩ := exists_monomial A₀ (-j) d⁻¹ (fun _ _ _ ↦ by
    change Valued.v b.val⁻¹ ≤ 1
    rw [map_inv₀, hv, inv_one])
  have hcoeff (i : exponents v.p) :
      A₀.coeff (g * f - 1) i = d⁻¹ * A₀.coeff f (i + j) - (if i.val = 0 then 1 else 0) := by
    rw [show A₀.coeff (g * f - 1) i = A₀.coeff (g * f) i - A₀.coeff 1 i from
      congrFun (map_sub A₀.coeff _ _) i, monomial_mul_coeff hg, A₀.one, sub_neg_eq_add]
  have hs' (i : exponents v.p) (hi : i.val ≤ 0) : A₀.coeff (g * f - 1) i = 0 := by
    rw [hcoeff]
    rcases eq_or_lt_of_le hi with he | hlt
    · have hi₀ : i = 0 := Subtype.ext he
      rw [ite_eq_left he, hi₀, zero_add, ← show d = A₀.coeff f j from rfl,
        inv_mul_cancel₀ hd, sub_self]
    · have hij : (i + j).val < j.val := by
        simpa only [AddSubgroup.coe_add, zero_add] using add_lt_add_left hlt j.val
      have hzero : a (i + j) = 0 := by
        by_contra hn
        exact hij.not_ge (hmin _ ⟨hn, hij.le.trans hj.2⟩)
      rw [(hs _).mpr hzero, mul_zero, ite_eq_right hlt.ne, sub_zero]
  have hnil := integral_chart_nilpotent_of_positive_support (g * f - 1)
    (fun i hi ↦ lt_of_not_ge (mt (hs' i) hi))
  have hu := hnil.isUnit_one_add
  rw [add_comm 1, sub_add_cancel] at hu
  exact ⟨f, hf, isUnit_of_mul_isUnit_right hu⟩

end Reduction

/-- Paper: Complete IV.1.4.2, p. 386. The special fibre is the completed
perfection of k((t)), described by its full coefficient expansion. Over k
convergence means finitely many nonzero exponents below each bound. -/
theorem specialFibre {hN : 1 < N} {A : LaurentChart (baseField v) (.integral N hN)}
    (x : ChartPoint T A) :
    let k := IsLocalRing.ResidueField (v.w.adicCompletionIntegers H)
    let I := Ideal.span {x.toV v.π}
    let Q := A.test.carrier ⧸ I
    IsField Q ∧ ∃ coeff : Q →+ (exponents v.p → k),
      Function.Injective coeff ∧
      (∀ a, a ∈ Set.range coeff ↔ ∀ c : ℚ, Set.Finite {i | a i ≠ 0 ∧ i.val ≤ c}) ∧
      ∀ f i (b : v.w.adicCompletionIntegers H), A.coeff f i = b.val →
        coeff (Ideal.Quotient.mk I f) i = IsLocalRing.residue _ b := by
  dsimp only
  let I : Ideal A.test.carrier := Ideal.span {x.toV v.π}
  let coeff : (A.test.carrier ⧸ I) →+ _ :=
    QuotientAddGroup.lift I.toAddSubgroup (integralReduction A) (fun f hf ↦
      (integralReduction_kernel x f).mpr hf)
  have hc (f : A.test.carrier) : coeff (Ideal.Quotient.mk I f) = integralReduction A f := rfl
  have hinj : Function.Injective coeff := by
    apply (injective_iff_map_eq_zero coeff).mpr
    intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((integralReduction_kernel x f).mp hq)
  refine ⟨⟨?_, mul_comm, ?_⟩, coeff, hinj, ?_, fun f i b hb ↦ integralReduction_apply b hb⟩
  · refine ⟨1, 0, fun he ↦ ?_⟩
    have h := congrFun (congrArg coeff he) (0 : exponents v.p)
    have h1 : integralReduction A 1 0 = 1 := (integralReduction_apply 1 (by
      rw [A.one]; rfl)).trans (map_one _)
    rw [← map_one (Ideal.Quotient.mk I), hc, h1, map_zero] at h
    exact one_ne_zero h
  · intro q hq
    have ha₀ : coeff q ≠ 0 := fun h ↦ hq (hinj (h.trans (map_zero coeff).symm))
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨f, hf, hu⟩ := integralReduction_unit_lift ha₀ (integralReduction_finite g)
    have he : Ideal.Quotient.mk I f = Ideal.Quotient.mk I g := hinj hf
    rw [← he]
    exact (hu.map (Ideal.Quotient.mk I)).exists_right_inv
  · intro a
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact integralReduction_finite f
    · intro ha
      obtain ⟨f, hf, _⟩ := integralReduction_lift (A₀ := A) a ha
      exact ⟨Ideal.Quotient.mk I f, hf⟩

section SpecialPoint

variable {hN : 1 < N} {Z : LaurentChart D (.integral N hN)}

private def radiusTerm (i : exponents v.p) : ℝ := (v.p : ℝ) ^ (-(i.val : ℝ))

private theorem radiusTerm_pos (i : exponents v.p) : 0 < radiusTerm i :=
  Real.rpow_pos_of_pos (by exact_mod_cast v.prime.pos) _

private theorem radiusTerm_le {i j : exponents v.p} :
    radiusTerm i ≤ radiusTerm j ↔ j.val ≤ i.val := by
  rw [radiusTerm, radiusTerm, Real.rpow_le_rpow_left_iff (by exact_mod_cast v.prime.one_lt),
    neg_le_neg_iff, Rat.cast_le]

private theorem radiusTerm_add (i j : exponents v.p) :
    radiusTerm (i + j) = radiusTerm i * radiusTerm j := by
  rw [radiusTerm, AddSubgroup.coe_add, Rat.cast_add, neg_add,
    Real.rpow_add (by exact_mod_cast v.prime.pos)]
  rfl

private theorem unit_order {a : D.L} (ha : Valued.v a = 1) : ord D a = 0 := by
  rw [ord, ha, WithZero.log_one, Int.cast_zero, neg_zero, zero_div]

/-- The first nonzero term after coefficient reduction determines the radius. -/
private theorem exists_special_value (Z : LaurentChart D (.integral N hN)) (f : Z.test.carrier) :
    ∃ q : ℝ, (∀ i, Valued.v (Z.coeff f i) = 1 → radiusTerm i ≤ q) ∧
      (q = 0 ∨ ∃ i, Valued.v (Z.coeff f i) = 1 ∧ q = radiusTerm i) := by
  by_cases h : ∃ i, Valued.v (Z.coeff f i) = 1
  · obtain ⟨j, hj⟩ := h
    let S := {i | Valued.v (Z.coeff f i) = 1 ∧ i.val ≤ j.val}
    have hs : S.Finite := ((Z.expands f).2 j.val).subset fun i hi ↦ by
      have hu := hi.1
      refine ⟨fun hz ↦ ?_, ?_⟩
      · rw [hz, map_zero] at hu
        exact zero_ne_one hu
      · rw [weight, unit_order hu, mul_zero, add_zero]
        exact hi.2
    obtain ⟨i, hi, hm⟩ := S.exists_min_image Subtype.val hs ⟨j, hj, le_rfl⟩
    refine ⟨radiusTerm i, fun k hk ↦ radiusTerm_le.mpr ?_, Or.inr ⟨i, hi.1, rfl⟩⟩
    rcases le_total k.val j.val with h | h
    · exact hm k ⟨hk, h⟩
    · exact hi.2.trans h
  · exact ⟨0, fun i hi ↦ (h ⟨i, hi⟩).elim, Or.inl rfl⟩

private def specialValue (Z : LaurentChart D (.integral N hN)) (f : Z.test.carrier) : ℝ :=
  (exists_special_value Z f).choose

private theorem specialValue_bound (f : Z.test.carrier) (i : exponents v.p)
    (hi : Valued.v (Z.coeff f i) = 1) : radiusTerm i ≤ specialValue Z f :=
  (exists_special_value Z f).choose_spec.1 i hi

private theorem specialValue_cases (f : Z.test.carrier) :
    specialValue Z f = 0 ∨ ∃ i, Valued.v (Z.coeff f i) = 1 ∧ specialValue Z f = radiusTerm i :=
  (exists_special_value Z f).choose_spec.2

private theorem specialValue_nonneg (f : Z.test.carrier) : 0 ≤ specialValue Z f := by
  rcases specialValue_cases f with h | ⟨i, _, h⟩
  · exact h.ge
  · exact (radiusTerm_pos i).le.trans_eq h.symm

private theorem specialValue_le {f : Z.test.carrier} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Valued.v (Z.coeff f i) = 1 → radiusTerm i ≤ c) : specialValue Z f ≤ c := by
  rcases specialValue_cases f with h' | ⟨i, hi, h'⟩
  · exact h'.trans_le hc
  · exact h'.trans_le (h i hi)

private theorem special_sum_lt {ι : Type*} {f : ι → D.L} {b : D.L}
    (hs : HasSum f b) (hf : ∀ i, Valued.v (f i) < 1) : Valued.v b < 1 := by
  let ν := (Valued.v : Valuation D.L (WithZero (Multiplicative ℤ)))
  rw [← map_one ν]
  apply ν.restrict_lt_iff.mp
  refine (Valued.isClosed_ball D.L (ν.restrict 1)).mem_of_tendsto hs
    (Filter.Eventually.of_forall fun s ↦ ?_)
  apply ν.restrict_lt_iff.mpr
  rw [map_one]
  exact ν.map_sum_lt one_ne_zero fun i _ ↦ hf i

private theorem special_product_lt (f g : Z.test.carrier) (k j : exponents v.p)
    (h : Valued.v (Z.coeff f j) = 1 → Valued.v (Z.coeff g (k - j)) = 1 → False) :
    Valued.v (Z.coeff f j * Z.coeff g (k - j)) < 1 := by
  rw [map_mul]
  have hf := (Z.expands f).1 j
  have hg := (Z.expands g).1 (k - j)
  rcases hf.eq_or_lt with he | hl
  · rw [he, one_mul]
    exact lt_of_le_of_ne hg (h he)
  · exact (mul_le_of_le_one_right (zero_le) hg).trans_lt hl

/-- Only the two leading unit coefficients contribute to this convolution
coefficient after reduction, including for ramified coefficient fields. -/
private theorem special_leading_product (f g : Z.test.carrier) (i j : exponents v.p)
    (hi : Valued.v (Z.coeff f i) = 1) (hj : Valued.v (Z.coeff g j) = 1)
    (hfi : specialValue Z f = radiusTerm i) (hgj : specialValue Z g = radiusTerm j) :
    Valued.v (Z.coeff (f * g) (i + j)) = 1 := by
  classical
  let a (k : exponents v.p) := Z.coeff f k * Z.coeff g (i + j - k)
  have hai : Valued.v (a i) = 1 := by
    dsimp only [a]
    rw [add_sub_cancel_left, map_mul, hi, hj, one_mul]
  have hs : HasSum a (Z.coeff (f * g) (i + j)) := Z.convolution _ _ _
  have hlt := special_sum_lt (hs.sub (hasSum_ite_eq i (a i))) (fun k ↦ by
    by_cases hk : k = i
    · subst k
      simp only [ite_true, sub_self, map_zero, zero_lt_one]
    rw [ite_eq_right hk, sub_zero]
    apply special_product_lt f g (i + j) k
    intro h₁ h₂
    have hki := radiusTerm_le.mp ((specialValue_bound f k h₁).trans_eq hfi)
    have hjk := radiusTerm_le.mp ((specialValue_bound g _ h₂).trans_eq hgj)
    rw [AddSubgroup.coe_sub, AddSubgroup.coe_add] at hjk
    exact hk (Subtype.ext (by linarith)))
  have he := Valued.v.map_add_eq_of_lt_left (hlt.trans_eq hai.symm)
  rwa [add_comm (a i), sub_add_cancel, hai] at he

private theorem specialValue_mul (f g : Z.test.carrier) :
    specialValue Z (f * g) = specialValue Z f * specialValue Z g := by
  apply le_antisymm
  · refine specialValue_le (mul_nonneg (specialValue_nonneg f) (specialValue_nonneg g))
      fun k hk ↦ ?_
    by_contra h
    refine hk.not_lt (special_sum_lt (Z.convolution f g k) fun j ↦ special_product_lt f g k j
      fun hj hj' ↦ h ?_)
    have hm := mul_le_mul (specialValue_bound f j hj) (specialValue_bound g _ hj')
      (radiusTerm_pos _).le (specialValue_nonneg _)
    rwa [← radiusTerm_add, add_sub_cancel] at hm
  · rcases specialValue_cases f with hf | ⟨i, hi, hf⟩
    · rw [hf, zero_mul]; exact specialValue_nonneg _
    rcases specialValue_cases g with hg | ⟨j, hj, hg⟩
    · rw [hg, mul_zero]; exact specialValue_nonneg _
    rw [hf, hg, ← radiusTerm_add]
    exact specialValue_bound _ _ (special_leading_product f g i j hi hj hf hg)

private theorem specialValue_monomial {f : Z.test.carrier} {i : exponents v.p} {a : D.L}
    (hf : ∀ k, Z.coeff f k = if k = i then a else 0) (ha : Valued.v a = 1) :
    specialValue Z f = radiusTerm i := by
  refine le_antisymm (specialValue_le (radiusTerm_pos i).le fun k hk ↦ ?_)
    (specialValue_bound f i (by rw [hf, ite_eq_left rfl, ha]))
  by_cases h : k = i
  · rw [h]
  · rw [hf, ite_eq_right h, map_zero] at hk
    exact (zero_ne_one hk).elim

private def specialSeminorm (Z : LaurentChart D (.integral N hN)) : MulRingSeminorm Z.test.carrier :=
  { toFun := specialValue Z
    map_zero' := le_antisymm (specialValue_le le_rfl fun i hi ↦ by
      rw [map_zero, Pi.zero_apply, map_zero] at hi
      exact (zero_ne_one hi).elim) (specialValue_nonneg _)
    map_one' := by
      have h : ∀ i, Z.coeff 1 i = if i = 0 then 1 else 0 := fun i ↦ by
        have he : i.val = 0 ↔ i = 0 := ⟨fun e ↦ Subtype.ext e, fun e ↦ congrArg Subtype.val e⟩
        simp only [Z.one, he]
      rw [specialValue_monomial h (map_one _), radiusTerm, ZeroMemClass.coe_zero, Rat.cast_zero,
        neg_zero, Real.rpow_zero]
    map_mul' := specialValue_mul
    neg' := fun f ↦ by
      have h (g : Z.test.carrier) : specialValue Z (-g) ≤ specialValue Z g :=
        specialValue_le (specialValue_nonneg _) fun i hi ↦ specialValue_bound _ i (by
          rwa [map_neg, Pi.neg_apply, Valuation.map_neg] at hi)
      exact le_antisymm (h f) (by simpa only [neg_neg] using h (-f))
    add_le' := fun f g ↦ specialValue_le (add_nonneg (specialValue_nonneg _) (specialValue_nonneg _))
      fun i hi ↦ by
        rw [map_add, Pi.add_apply] at hi
        have h := hi.ge.trans (Valued.v.map_add _ _)
        rcases le_max_iff.mp h with h | h
        · exact (specialValue_bound f i (((Z.expands f).1 i).antisymm h)).trans
            (le_add_of_nonneg_right (specialValue_nonneg _))
        · exact (specialValue_bound g i (((Z.expands g).1 i).antisymm h)).trans
            (le_add_of_nonneg_left (specialValue_nonneg _)) }

private theorem special_continuous (Z : LaurentChart D (.integral N hN)) :
    Continuous (specialSeminorm Z) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hp : 1 < (v.p : ℝ) := by exact_mod_cast v.prime.one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  let U := {g : Z.test.carrier | specialSeminorm Z g < ε}
  have hU : U ∈ nhds (0 : Z.test.carrier) := by
    refine (Z.topology U).mpr ⟨-(n : ℚ), fun g hg ↦ ?_⟩
    have h : specialValue Z g ≤ ((v.p : ℝ)⁻¹) ^ n := by
      refine specialValue_le (by positivity) fun i hi ↦ ?_
      have hne : Z.coeff g i ≠ 0 := fun hz ↦ by
        rw [hz, map_zero] at hi
        exact zero_ne_one hi
      have hi' := hg i hne
      rw [weight, unit_order hi, mul_zero, add_zero, neg_neg] at hi'
      rw [radiusTerm, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
        Real.rpow_le_rpow_left_iff hp, neg_le_neg_iff]
      exact_mod_cast hi'
    exact h.trans_lt hn
  have hc : Continuous (fun g : Z.test.carrier ↦ g - f) := continuous_id.sub continuous_const
  have hpre : (fun g ↦ g - f) ⁻¹' U ∈ nhds f :=
    hc.continuousAt.preimage_mem_nhds (by rwa [sub_self])
  filter_upwards [hpre] with g hg
  rw [Real.dist_eq]
  exact (abs_sub_map_le_sub (specialSeminorm Z) g f).trans_lt hg

private theorem special_normalized (x : ChartPoint T Z) :
    specialSeminorm Z (T.root x.testOverV 0) = (v.p : ℝ)⁻¹ := by
  have h := specialValue_monomial (coeff_parameter (x := x)) (map_one _)
  exact h.trans (by simp only [radiusTerm, rootIndex, pow_zero, inv_one, Rat.cast_one,
    Real.rpow_neg_one])

private theorem special_plus (x : ChartPoint T Z) (f : Z.test.carrier) (hf : f ∈ Z.test.plus) :
    specialSeminorm Z f ≤ 1 := by
  let t : Z.test.carrier := T.root x.testOverV 0
  have ht : IsTopologicallyNilpotent t := (T.punctured x.testOverV).isTopologicallyNilpotent
  have hball : {b | specialSeminorm Z b < 1} ∈ nhds (0 : Z.test.carrier) :=
    (special_continuous Z).continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact Iio_mem_nhds zero_lt_one)
  have ha := Huber.mem_powerBoundedSubring.mp (Z.test.le_powerBounded hf)
  obtain ⟨m, hm⟩ := (Huber.isPowerBounded_iff.mp ha).exists_pow_mul_subset ht hball
  by_contra! hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ((v.p : ℝ)⁻¹) ^ m) hx
  have hsmall : specialSeminorm Z (t ^ m * f ^ n) < 1 :=
    hm (Set.mul_mem_mul (Set.mem_singleton _) ⟨n, rfl⟩)
  rw [map_mul, map_pow, map_pow, special_normalized x, mul_comm] at hsmall
  have hp : (0 : ℝ) < v.p := by exact_mod_cast v.prime.pos
  exact ((div_lt_iff₀ (by positivity)).mp hn).not_ge hsmall.le

private theorem special_pi (x : ChartPoint T Z) :
    specialSeminorm Z (x.toV v.π) = 0 := by
  have hp := ord_pi D
  refine le_antisymm (specialValue_le le_rfl fun i hi ↦ ?_) (specialValue_nonneg _)
  rw [coeff_uniformizer] at hi
  split at hi
  · exact (one_ne_zero (hp.symm.trans (unit_order hi))).elim
  · rw [map_zero] at hi
    exact (zero_ne_one hi).elim

private theorem special_constant (x : ChartPoint T Z)
    (z : RankOneSpectrum Z.test (T.root x.testOverV 0) (v.p : ℝ)⁻¹)
    {f : Z.test.carrier} {a : D.L} (hf : ∀ i, Z.coeff f i = if i = 0 then a else 0)
    (ha : Valued.v a = 1) : z.seminorm f = 1 := by
  have hle : z.seminorm f ≤ 1 := z.le_one_on_plus _ (mem_plus_of_bound
    (monomial_bound hf (by simp only [weight, unit_order ha, ZeroMemClass.coe_zero, mul_zero,
      add_zero, neg_zero, le_refl])))
  have hai : Valued.v a⁻¹ = 1 := by rw [map_inv₀, ha, inv_one]
  obtain ⟨g, hg⟩ := exists_monomial Z 0 a⁻¹ (fun _ _ _ ↦ hai.le)
  have hg' : z.seminorm g ≤ 1 := z.le_one_on_plus _ (mem_plus_of_bound
    (monomial_bound hg (by simp only [weight, unit_order hai, ZeroMemClass.coe_zero, mul_zero,
      add_zero, neg_zero, le_refl])))
  have ha₀ : a ≠ 0 := fun h ↦ by rw [h, map_zero] at ha; exact zero_ne_one ha
  have he : f * g = 1 := Z.ext fun i ↦ by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun e ↦ Subtype.ext e, fun e ↦ congrArg Subtype.val e⟩
    simp only [monomial_mul hf hg, mul_inv_cancel₀ ha₀, zero_add, Z.one, hi]
  exact hle.antisymm (by
    rw [← map_one z.seminorm, ← he, map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) hg')

private theorem special_nonunit (x : ChartPoint T Z)
    (z : RankOneSpectrum Z.test (T.root x.testOverV 0) (v.p : ℝ)⁻¹)
    (hz : z.seminorm (x.toV v.π) = 0) {f : Z.test.carrier} {a : D.L} {j : exponents v.p}
    (hf : ∀ i, Z.coeff f i = if i = j then a else 0) (ha : Valued.v a < 1) :
    z.seminorm f = 0 := by
  let p := algebraMap (v.w.adicCompletion H) D.L v.π
  have hp : p ≠ 0 := (map_ne_zero_iff _ (algebraMap (v.w.adicCompletion H) D.L).injective).mpr
    (pi_value_nonzero v)
  have hp' := Valued.v.ne_zero_iff.mpr hp
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ha (Units.mk0 _ hp')
  have hle : Valued.v (a ^ n / p) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pos_iff_ne_zero.mpr hp')]
    exact hn.le
  obtain ⟨g, hg⟩ := exists_monomial Z (n • j) (a ^ n / p) (fun _ _ _ ↦ hle)
  have hπ : ∀ i, Z.coeff (x.toV v.π) i = if i = 0 then p else 0 := coeff_uniformizer
  have he : f ^ n = x.toV v.π * g := Z.ext fun i ↦ by
    rw [monomial_pow hf, monomial_mul hπ hg, zero_add, mul_div_cancel₀ _ hp]
  have he' := congrArg z.seminorm he
  rw [map_pow, map_mul, hz, zero_mul] at he'
  exact eq_zero_of_pow_eq_zero he'

private theorem clear_exponent (i : exponents v.p) :
    ∃ n k l : ℕ, n ≠ 0 ∧ n • i + k • rootIndex v.p 0 = l • rootIndex v.p 0 := by
  obtain ⟨d, m, hm⟩ := (mem_exponents v.prime _).mp i.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  refine ⟨v.p ^ d, (-m).toNat, m.toNat, pow_ne_zero _ v.prime.ne_zero, Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex,
    pow_zero, inv_one, mul_one, Nat.cast_pow]
  rw [mul_comm _ i.val, hm]
  exact_mod_cast he

private theorem special_unit_monomial (x : ChartPoint T Z)
    (z : RankOneSpectrum Z.test (T.root x.testOverV 0) (v.p : ℝ)⁻¹)
    {f : Z.test.carrier} {a : D.L} {j : exponents v.p}
    (hf : ∀ i, Z.coeff f i = if i = j then a else 0) (ha : Valued.v a = 1) :
    z.seminorm f = radiusTerm j := by
  let t : Z.test.carrier := T.root x.testOverV 0
  obtain ⟨n, k, l, hn, he⟩ := clear_exponent j
  have han : Valued.v (a ^ n) = 1 := by rw [map_pow, ha, one_pow]
  obtain ⟨g, hg⟩ := exists_monomial Z 0 (a ^ n) (fun _ _ _ ↦ han.le)
  have ht : ∀ i, Z.coeff t i = if i = rootIndex v.p 0 then 1 else 0 := coeff_parameter
  have h : f ^ n * t ^ k = g * t ^ l := Z.ext fun i ↦ by
    rw [monomial_mul (monomial_pow hf n) (monomial_pow ht k),
      monomial_mul hg (monomial_pow ht l), he, zero_add, one_pow, one_pow]
  have hq := congrArg (specialSeminorm Z) h
  have hz := congrArg z.seminorm h
  have hgf : specialSeminorm Z g = 1 := (specialValue_monomial hg han).trans
    (by simp only [radiusTerm, ZeroMemClass.coe_zero, Rat.cast_zero, neg_zero, Real.rpow_zero])
  have hff : specialSeminorm Z f = radiusTerm j := specialValue_monomial hf ha
  have hqt : specialSeminorm Z t = (v.p : ℝ)⁻¹ := special_normalized x
  have hzt : z.seminorm t = (v.p : ℝ)⁻¹ := z.normalized
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, hqt, hgf, hff] at hq
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, hzt, special_constant x z hg han] at hz
  have hp : (0 : ℝ) < v.p := by exact_mod_cast v.prime.pos
  apply (pow_left_inj₀ (apply_nonneg _ _) (radiusTerm_pos _).le hn).mp
  exact mul_right_cancel₀ (pow_ne_zero k (inv_ne_zero hp.ne')) (hz.trans hq.symm)

private theorem special_finite (x : ChartPoint T Z)
    (z : RankOneSpectrum Z.test (T.root x.testOverV 0) (v.p : ℝ)⁻¹)
    (hz : z.seminorm (x.toV v.π) = 0) (f : Z.test.carrier)
    (hf : (Function.support (Z.coeff f)).Finite) : z.seminorm f = specialValue Z f := by
  classical
  choose g hg using fun i ↦ exists_monomial Z i (Z.coeff f i) (fun _ _ _ ↦ (Z.expands f).1 i)
  let s := hf.toFinset
  have he : f = ∑ i ∈ s, g i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hg, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  have hzero (i) (hi : Valued.v (Z.coeff f i) ≠ 1) : z.seminorm (g i) = 0 :=
    special_nonunit x z hz (hg i) (lt_of_le_of_ne ((Z.expands f).1 i) hi)
  rcases specialValue_cases f with h | ⟨j, hj, h⟩
  · have hmem : f ∈ z.kerIdeal := by
      rw [he]
      refine z.kerIdeal.sum_mem fun i _ ↦ (z.mem_kerIdeal_iff _).mpr (hzero i fun hi ↦ ?_)
      exact (radiusTerm_pos i).not_ge ((specialValue_bound f i hi).trans_eq h)
    exact ((z.mem_kerIdeal_iff _).mp hmem).trans h.symm
  have hj' : j ∈ s := hf.mem_toFinset.mpr (fun e ↦ by rw [e, map_zero] at hj; exact zero_ne_one hj)
  have hjg := special_unit_monomial x z (hg j) hj
  have hmax (k) (_ : k ∈ s) (hk : k ≠ j) : z.seminorm (g k) < z.seminorm (g j) := by
    rw [hjg]
    by_cases h₁ : Valued.v (Z.coeff f k) = 1
    · rw [special_unit_monomial x z (hg k) h₁]
      have hle := (specialValue_bound f k h₁).trans_eq h
      exact lt_of_le_of_ne hle fun e ↦ hk (Subtype.ext
        ((radiusTerm_le.mp e.ge).antisymm (radiusTerm_le.mp hle)))
    · rw [hzero k h₁]
      exact radiusTerm_pos _
  exact (congrArg z.seminorm he).trans ((z.isNonarchimedean.apply_sum_eq_of_lt g
    (map_neg_eq_map z.seminorm) hj' hmax).trans (hjg.trans h.symm))

end SpecialPoint

/-- Paper: Complete IV.1.4.2, p. 386. Exactly one rank-one point on U_N
kills π, normalized by |t| = p⁻¹. -/
theorem unique_special_point {hN : 1 < N} {A : LaurentChart D (.integral N hN)} (x : ChartPoint T A) :
    ∃! z : RankOneSpectrum A.test (T.root x.testOverV 0) (v.p : ℝ)⁻¹,
      z.seminorm (x.toV v.π) = 0 := by
  refine ⟨⟨specialSeminorm A, special_continuous A, special_plus x, special_normalized x⟩,
    special_pi x, fun z hz ↦ RankOneSpectrum.ext (MulRingSeminorm.ext fun f ↦ ?_)⟩
  exact closure_minimal (fun g hg ↦ special_finite x z hz g hg)
    (isClosed_eq z.continuous_seminorm (special_continuous A)) (A.dense f)

end LocalChart

section LogarithmZeros

private theorem exists_series_evaluation {R : Type u} [CommRing R] (S : UniformTateTest R)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ E : PowerSeries R →+* S.plus, (E PowerSeries.X).val = y ∧
      (∀ b, E (PowerSeries.C b) = S.plusRingHom b) ∧
      ∀ P, HasSum (fun n : ℕ ↦ S.algebraMapB (PowerSeries.coeff n P) * y ^ n) (E P).val := by
  let _ : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let z : S.plus := ⟨y, S.mem_plus_of_isTopologicallyNilpotent hy⟩
  have hz : PowerSeries.HasEval z := S.isTopologicallyNilpotent_plus hy
  have hφ : Continuous S.plusRingHom := continuous_of_discreteTopology
  refine ⟨PowerSeries.eval₂Hom hφ hz, ?_, fun b ↦ ?_, fun P ↦ ?_⟩
  · exact congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hφ hz) _).trans
      (PowerSeries.eval₂_X _ _))
  · exact (congrFun (PowerSeries.coe_eval₂Hom hφ hz) _).trans (PowerSeries.eval₂_C _ _ b)
  · have h := (PowerSeries.hasSum_eval₂ hφ hz P).map S.plus.subtype continuous_subtypeVal
    rw [← congrFun (PowerSeries.coe_eval₂Hom hφ hz) P] at h
    exact h

private theorem eval_prime_quadratic (W : LocalTestOverX M v.w) (y : W.test.carrier)
    (hy : IsTopologicallyNilpotent y) :
    ∃ b : W.test.plus, W.test.evalFormalEndo (M.action.act (v.p : 𝓞 F)) y hy =
      y * ((v.p : W.test.carrier) + y * b.val) := by
  let e := M.action.act (v.p : 𝓞 F)
  let P := e.toPowerSeries
  have hP₀ : P.constantCoeff = 0 := e.zero_constantCoeff
  have hP₁ : PowerSeries.coeff 1 P = (v.p : 𝓞 H) := by
    change PowerSeries.coeff 1 (M.action.act (v.p : 𝓞 F)).toPowerSeries = _
    rw [M.action.coeff_one_act, map_natCast]
  let Q := PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 2) P)
  have hPQ : P = PowerSeries.C (v.p : 𝓞 H) * PowerSeries.X + Q * PowerSeries.X ^ 2 := by
    have h₁ := PowerSeries.eq_shift_mul_X_add_const P
    rw [hP₀, map_zero, add_zero] at h₁
    have h₂ := PowerSeries.eq_shift_mul_X_add_const
      (PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) P))
    rw [PowerSeries.constantCoeff_mk, zero_add, hP₁] at h₂
    have hQ : PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1)
        (PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + 1) P))) = Q := by
      ext n
      simp only [Q, PowerSeries.coeff_mk, Nat.add_assoc, one_add_one_eq_two]
    rw [h₁, h₂, hQ]
    ring
  obtain ⟨E, hX, hC, hEval⟩ := exists_series_evaluation W.test y hy
  have hsum := (W.test.hasSum_evalFormalEndo e y hy).unique (hEval P)
  refine ⟨E Q, ?_⟩
  rw [hsum, hPQ, map_add, map_mul, map_mul, map_pow, hC, Subring.coe_add,
    Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, hX]
  change W.test.algebraMapB (v.p : 𝓞 H) * y + (E Q).val * y ^ 2 = _
  rw [map_natCast]
  ring

private theorem prime_nilpotent_plus (W : LocalTestOverX M v.w) :
    IsTopologicallyNilpotent (v.p : W.test.plus) := by
  have hv : Valued.v (algebraMap (𝓞 H) (v.w.adicCompletion H) (v.p : 𝓞 H)) < 1 :=
    (v.w.valuedAdicCompletion_eq_valuation (K := H) (v.p : 𝓞 H)).trans_lt
      ((v.w.valuation_lt_one_iff_mem (K := H) _).mpr v.above)
  have hn : IsTopologicallyNilpotent
      (algebraMap (𝓞 H) (v.w.adicCompletion H) (v.p : 𝓞 H)) :=
    Valued.tendsto_zero_pow_of_v_lt_one hv
  have he : IsTopologicallyNilpotent (v.p : W.test.carrier) := by
    simpa only [map_natCast] using hn.map W.continuous_toK
  exact tendsto_subtype_rng.mpr he

/-- The quadratic expansion of [p] puts its j-th iterate in (p, h)^(j+1).
Both generators are topologically nilpotent in the plus ring. -/
private theorem prime_iterates_tend_to_zero (W : LocalTestOverX M v.w) :
    Filter.Tendsto (fun j : ℕ ↦ ((pUnit F v.p v.prime ^ j) • W.pt).coord 1)
      Filter.atTop (nhds 0) := by
  let x (j : ℕ) := (pUnit F v.p v.prime ^ j) • W.pt
  let y (j : ℕ) : W.test.plus := ⟨(x j).coord 1,
    W.test.mem_plus_of_isTopologicallyNilpotent ((x j).isTopologicallyNilpotent 1)⟩
  let p : W.test.plus := (v.p : W.test.plus)
  have hp : IsTopologicallyNilpotent p := prime_nilpotent_plus W
  have hy₀ : IsTopologicallyNilpotent (y 0) :=
    W.test.isTopologicallyNilpotent_plus ((x 0).isTopologicallyNilpotent 1)
  let I : Ideal W.test.plus := Ideal.span {p} ⊔ Ideal.span {y 0}
  have hpI : p ∈ I := (show Ideal.span {p} ≤ I from le_sup_left) (Ideal.subset_span rfl)
  have hy (j : ℕ) : y j ∈ I ^ (j + 1) := by
    induction j with
    | zero => simpa only [zero_add, pow_one] using
        (show Ideal.span {y 0} ≤ I from le_sup_right) (Ideal.subset_span rfl)
    | succ j ih =>
      have hscalar : algebraMap (𝓞 F) F (v.p : 𝓞 F) = (1 : ℕ+) * (pUnit F v.p v.prime : F) := by
        simp only [map_natCast, PNat.val_ofNat, Nat.cast_one, one_mul, pUnit, Units.val_mk0]
      have hx : x (j + 1) = pUnit F v.p v.prime • x j := by
        simp only [x, pow_succ', mul_smul]
      have he : (x (j + 1)).coord 1 =
          W.test.evalFormalEndo (M.action.act (v.p : 𝓞 F)) ((x j).coord 1)
            ((x j).isTopologicallyNilpotent 1) := by
        rw [hx]
        simpa only [one_mul] using scalarAct_coord_of_mul_eq M W.test _ _ hscalar 1
      obtain ⟨b, hb⟩ := eval_prime_quadratic W _ ((x j).isTopologicallyNilpotent 1)
      have hrec : y (j + 1) = y j * (p + y j * b) := Subtype.ext (he.trans hb)
      rw [hrec, pow_succ]
      exact Ideal.mul_mem_mul ih
        (I.add_mem hpI (I.mul_mem_right b (Ideal.pow_le_self (by omega) ih)))
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  have hlim : Filter.Tendsto y Filter.atTop (nhds 0) := by
    refine (IsLinearTopology.hasBasis_ideal (R := W.test.plus)).tendsto_right_iff.mpr fun J hJ ↦ ?_
    obtain ⟨m, hm⟩ := (hp.eventually_mem hJ).exists
    obtain ⟨n, hn⟩ := (hy₀.eventually_mem hJ).exists
    have hIJ : I ^ (m + n) ≤ J := Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le
      (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem])
      (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]))
    filter_upwards [Filter.eventually_ge_atTop (m + n)] with j hj
    exact hIJ (Ideal.pow_le_pow_right (show m + n ≤ j + 1 by omega) (hy j))
  exact (continuous_subtypeVal.tendsto (0 : W.test.plus)).comp hlim

private theorem bounded_range_of_null_sequence {R : Type u} [CommRing R] (S : UniformTateTest R)
    {f : ℕ → S.carrier} (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Huber.IsBounded (Set.range f) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (hf.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem))
  have hs := Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded
  have hfinite : Set.Finite (f '' Set.Iio n) := (Set.finite_Iio n).image f
  refine ((Huber.isBounded_finite hfinite).union hs).subset ?_
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k n with h | h
  · exact Or.inl ⟨k, h, rfl⟩
  · exact Or.inr (hn k h)

private theorem log_tail_bound (W : LocalTestOverX M v.w) (u : W.test.carrierˣ)
    (hunil : IsTopologicallyNilpotent (u : W.test.carrier)) :
    ∃ m : ℕ, ∀ n : ℕ, (u : W.test.carrier) ^ m *
      (W.toH (PowerSeries.coeff (n + 2) (idealLog c)) * (u : W.test.carrier) ^ (n + 1))
        ∈ W.test.plus := by
  let a (n : ℕ) := W.toH (PowerSeries.coeff n (idealLog c))
  let d (n : ℕ) := a (n + 2) * (u : W.test.carrier) ^ (n + 1)
  have hlim : Filter.Tendsto d Filter.atTop (nhds 0) := by
    have hs := idealLog_summable_on_localTest W _ hunil
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop] at hs
    have hh := hs.comp (Filter.tendsto_add_atTop_nat 2)
    have h := hh.const_mul (↑u⁻¹ : W.test.carrier)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change (↑u⁻¹ : W.test.carrier) * (a (n + 2) * (u : W.test.carrier) ^ (n + 2)) = d n
    calc
      _ = a (n + 2) * ((↑u⁻¹ * (u : W.test.carrier)) * (u : W.test.carrier) ^ (n + 1)) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ']
        ac_rfl
      _ = d n := by rw [Units.inv_mul, one_mul]
  have hnbhd := W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem
  obtain ⟨m, hm⟩ := (bounded_range_of_null_sequence W.test hlim).exists_pow_mul_subset hunil hnbhd
  exact ⟨m, fun n ↦ hm (Set.mul_mem_mul rfl ⟨n, rfl⟩)⟩

private theorem log_tail_sum (W : LocalTestOverX M v.w)
    (u : W.test.carrierˣ) (hunil : IsTopologicallyNilpotent (u : W.test.carrier))
    (m : ℕ) (d : ℕ → W.test.carrier)
    (hm : ∀ n, (u : W.test.carrier) ^ m * d n ∈ W.test.plus)
    (z : W.test.carrier) (hj : z ∈ W.test.plus) :
    let w := (u : W.test.carrier) ^ (m + 1) * z
    let b (n : ℕ) := ((u : W.test.carrier) ^ m * d n) * z * w ^ n
    Summable b ∧ (∑' n, b n) ∈ W.test.plus := by
  let w := (u : W.test.carrier) ^ (m + 1) * z
  have hup := W.test.mem_plus_of_isTopologicallyNilpotent hunil
  have hwplus : w ∈ W.test.plus := W.test.plus.mul_mem (W.test.plus.pow_mem hup _) hj
  have hwnil : IsTopologicallyNilpotent w := by
    change IsTopologicallyNilpotent ((u : W.test.carrier) ^ (m + 1) * z)
    rw [mul_comm]
    exact (Huber.mem_powerBoundedSubring.mp (W.test.le_powerBounded hj)).isTopologicallyNilpotent_mul
      (hunil.pow (Nat.succ_ne_zero m))
  let b (n : ℕ) := ((u : W.test.carrier) ^ m * d n) * z * w ^ n
  have hbp (n : ℕ) : b n ∈ W.test.plus := W.test.plus.mul_mem
    (W.test.plus.mul_mem (hm n) hj)
    (W.test.plus.pow_mem hwplus _)
  have hsum : Summable b := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    have h := (Huber.IsUniform.isBounded_powerBoundedSubring.subset
      W.test.le_powerBounded).tendsto_mul hwnil (Filter.Eventually.of_forall fun n ↦
        W.test.plus.mul_mem (hm n) hj)
    exact h.congr fun n ↦ mul_comm _ _
  have htsum : (∑' n, b n) ∈ W.test.plus :=
    (W.test.plus.toAddSubgroup.isClosed_of_isOpen W.test.isOpen_plus).mem_of_tendsto
      hsum.hasSum (Filter.Eventually.of_forall fun s ↦ W.test.plus.sum_mem fun n _ ↦ hbp n)
  exact ⟨hsum, htsum⟩

private theorem log_tail_of_zero (W : LocalTestOverX M v.w)
    {y : W.test.carrier} (hy : IsTopologicallyNilpotent y) (hz : evalIdealLog W y = 0) :
    HasSum (fun n : ℕ ↦ W.toH (PowerSeries.coeff (n + 2) (idealLog c)) * y ^ (n + 2)) (-y) := by
  have hh := evalIdealLog_hasSum W y hy
  rw [hz] at hh
  have hh' := (hasSum_nat_add_iff' 2).mpr hh
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff, idealLog_linear,
    map_zero, zero_mul, map_one, pow_one, one_mul, sub_zero, zero_sub] using hh'

private theorem zero_of_mul_nilpotent {R : Type u} [CommRing R] (S : UniformTateTest R)
    (hfield : IsField S.carrier) {u a y : S.carrier} (hu : IsTopologicallyNilpotent u)
    (ha : a ∈ S.plus) (heq : y * u * a = -y) : y = 0 := by
  have : IsDomain S.carrier := hfield.isDomain
  by_contra hne
  have hinv : u * a = -1 := by
    apply mul_left_cancel₀ hne
    rwa [← mul_assoc, mul_neg_one]
  let u₀ : S.plus := ⟨u, S.mem_plus_of_isTopologicallyNilpotent hu⟩
  have huu : IsUnit u₀ := isUnit_iff_exists_inv.mpr
    ⟨-⟨a, ha⟩, Subtype.ext (by
      change u * -a = 1
      rw [mul_neg, hinv, neg_neg])⟩
  exact S.plus.not_isUnit_of_isTopologicallyNilpotent
    (Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded) hu huu

/-- Near zero the logarithm is y times a factor of the form 1 + u·b,
where u is a pseudouniformizer and b lies in the plus ring. -/
private theorem eventually_zero_of_evalIdealLog_eq_zero (W : LocalTestOverX M v.w)
    (hfield : IsField W.test.carrier)
    (y : ℕ → W.test.carrier) (hy : ∀ j, IsTopologicallyNilpotent (y j))
    (hy' : Filter.Tendsto y Filter.atTop (nhds 0)) :
    ∀ᶠ j in Filter.atTop, evalIdealLog W (y j) = 0 → y j = 0 := by
  obtain ⟨π, hπ⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := W.test.carrier)
  let u := hπ.isUnit.unit
  have hu : (u : W.test.carrier) = π := hπ.isUnit.unit_spec
  have hunil : IsTopologicallyNilpotent (u : W.test.carrier) := hu ▸ hπ.isTopologicallyNilpotent
  let a (n : ℕ) := W.toH (PowerSeries.coeff n (idealLog c))
  let d (n : ℕ) := a (n + 2) * (u : W.test.carrier) ^ (n + 1)
  have hnbhd := W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem
  obtain ⟨m, hm⟩ := log_tail_bound W u hunil
  let U := u ^ (m + 2)
  have hyz : Filter.Tendsto (fun j ↦ (↑U⁻¹ : W.test.carrier) * y j) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hy'.const_mul (↑U⁻¹ : W.test.carrier)
  filter_upwards [hyz.eventually_mem hnbhd] with j hj hz
  let z := (↑U⁻¹ : W.test.carrier) * y j
  let w := (u : W.test.carrier) ^ (m + 1) * z
  have hyw : y j = (u : W.test.carrier) * w := by
    dsimp only [w]
    rw [← mul_assoc, ← pow_succ', ← Units.val_pow_eq_pow_val]
    change y j = (U : W.test.carrier) * (↑U⁻¹ * y j)
    rw [← mul_assoc, Units.mul_inv, one_mul]
  let b (n : ℕ) := ((u : W.test.carrier) ^ m * d n) * z * w ^ n
  obtain ⟨hsum, htsum⟩ : Summable b ∧ (∑' n, b n) ∈ W.test.plus :=
    log_tail_sum W u hunil m d hm z hj
  have htail := log_tail_of_zero W (hy j) hz
  have hbterm (n : ℕ) : (y j * (u : W.test.carrier)) * b n =
      a (n + 2) * (y j) ^ (n + 2) := by
    have hpow : (y j) ^ (n + 1) = (u : W.test.carrier) ^ (n + 1) * w ^ n * w := by
      rw [hyw, mul_pow, pow_succ w, mul_assoc]
    calc
      _ = y j * (a (n + 2) * ((u : W.test.carrier) ^ (n + 1) * w ^ n * w)) := by
        dsimp only [b, d, w]
        rw [pow_succ (u : W.test.carrier) m]
        ring
      _ = _ := by rw [← hpow, pow_succ' (y j) (n + 1), ← mul_left_comm]
  have heq : (y j * (u : W.test.carrier)) * (∑' n, b n) = -y j := by
    have hh : HasSum (fun n ↦ a (n + 2) * (y j) ^ (n + 2))
        ((y j * (u : W.test.carrier)) * (∑' n, b n)) := by
      simpa only [hbterm] using hsum.hasSum.mul_left (y j * (u : W.test.carrier))
    exact hh.unique htail
  exact zero_of_mul_nilpotent W.test hfield hunil htsum heq

end LogarithmZeros

/-- Paper: Complete IV.1.4.2, p. 386. Over a field a vanishing logarithm
forces a p-power multiple of h to vanish. -/
theorem torsion_of_log_zero (v : ChartPlace H) (W : LocalTestOverX M v.w)
    (hfield : IsField W.test.carrier) (hz : evalIdealLog W (W.pt.coord 1) = 0) :
    ∃ j : ℕ, ((pUnit F v.p v.prime ^ j) • W.pt).coord 1 = 0 := by
  let y (j : ℕ) := ((pUnit F v.p v.prime ^ j) • W.pt).coord 1
  obtain ⟨j, hj⟩ := (eventually_zero_of_evalIdealLog_eq_zero W hfield y
    (fun j ↦ ((pUnit F v.p v.prime ^ j) • W.pt).isTopologicallyNilpotent 1)
    (prime_iterates_tend_to_zero W)).exists
  refine ⟨j, hj ?_⟩
  change evalIdealLog W (((pUnit F v.p v.prime ^ j) • W.pt).coord 1) = 0
  rw [evalIdealLog_coord_scalar, hz, mul_zero]

section DivisionAlgebraicity

private theorem exists_primitive_series {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] {P : PowerSeries V} (hP : P ≠ 0) :
    ∃ d : V, ∃ Q : PowerSeries V, d ≠ 0 ∧ Q.map (IsLocalRing.residue V) ≠ 0 ∧
      P = PowerSeries.C d * Q := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  let occurs (m : ℕ) := ∃ i : ℕ, ∃ u : Vˣ, PowerSeries.coeff i P = (u : V) * π ^ m
  have hoccurs : ∃ m, occurs m := by
    have hn : ∃ i, PowerSeries.coeff i P ≠ 0 := by
      by_contra! he
      exact hP (PowerSeries.ext fun n ↦ (he n).trans (map_zero _).symm)
    obtain ⟨i, hi⟩ := hn
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπ
    exact ⟨m, i, u, hu⟩
  classical
  let m := Nat.find hoccurs
  have hd : π ^ m ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have hdvd (i : ℕ) : π ^ m ∣ PowerSeries.coeff i P := by
    by_cases h : PowerSeries.coeff i P = 0
    · rw [h]
      exact dvd_zero _
    · obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h hπ
      rw [hu, mul_comm]
      exact dvd_mul_of_dvd_left (pow_dvd_pow π (Nat.find_min' hoccurs ⟨i, u, hu⟩)) _
  choose b hb using hdvd
  refine ⟨π ^ m, PowerSeries.mk b, hd, ?_, PowerSeries.ext fun i ↦ ?_⟩
  · obtain ⟨i, u, hu⟩ := Nat.find_spec hoccurs
    have he : b i = (u : V) := mul_left_cancel₀ hd (by rw [← hb i, hu, mul_comm])
    intro hQ
    have hi := congrArg (PowerSeries.coeff i) hQ
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, he, map_zero] at hi
    exact (u.isUnit.map (IsLocalRing.residue V)).ne_zero hi
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact hb i

private theorem integral_of_series_eval_zero {V K L : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Field K] [CommRing L] [Algebra K L]
    (ι : V →+* K) (hι : Function.Injective ι) (E : PowerSeries V →+* L)
    (hE : ∀ b, E (PowerSeries.C b) = algebraMap K L (ι b))
    {P : PowerSeries V} (hP : P ≠ 0) (hz : E P = 0) :
    IsIntegral K (E PowerSeries.X) := by
  obtain ⟨d, Q, hd, hQ, he⟩ := exists_primitive_series hP
  obtain ⟨f, U, hf⟩ := PowerSeries.exists_isWeierstrassFactorization hQ
  have hunit : IsUnit (E (PowerSeries.C d)) := by
    rw [hE]
    exact ((map_ne_zero_iff ι hι).mpr hd).isUnit.map (algebraMap K L)
  have hU : IsUnit (E U) := hf.isUnit.map E
  have hz' : E (f : PowerSeries V) = 0 := by
    rw [he, hf.eq_mul, map_mul, map_mul] at hz
    have h := hunit.mul_left_cancel (hz.trans (mul_zero _).symm)
    exact hU.mul_right_cancel (h.trans (zero_mul _).symm)
  refine ⟨f.map ι, hf.isDistinguishedAt.monic.map _, ?_⟩
  have hp : E (f : PowerSeries V) = f.eval₂ ((algebraMap K L).comp ι) (E PowerSeries.X) := by
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext hE
  rw [Polynomial.eval₂_map, ← hp]
  exact hz'

end DivisionAlgebraicity

/-- Paper: Complete Lemma IV.1.4.2.1, p. 386. At a logarithm zero all
division coordinates are algebraic over K, including the ones away from p. -/
theorem log_zero_algebraic (v : ChartPlace H) (W : LocalTestOverX M v.w)
    (hfield : IsField W.test.carrier) (hz : evalIdealLog W (W.pt.coord 1) = 0) (n : ℕ+) :
    letI := W.toK.toAlgebra
    IsIntegral (v.w.adicCompletion H) (W.pt.coord n) := by
  let V := v.w.adicCompletionIntegers H
  let K := v.w.adicCompletion H
  let : Algebra K W.test.carrier := W.toK.toAlgebra
  obtain ⟨j, hj⟩ := torsion_of_log_zero v W hfield hz
  let d : 𝓞 F := (n : 𝓞 F) * (v.p : 𝓞 F) ^ j
  have hd : algebraMap (𝓞 F) F d = (n : F) * ((pUnit F v.p v.prime ^ j : Fˣ) : F) := by
    simp only [d, map_mul, map_pow, map_natCast, Units.val_pow_eq_pow_val, pUnit,
      Units.val_mk0]
  have hzero := (scalarAct_coord_of_mul_eq M W.test W.pt _ hd 1).symm.trans hj
  let y := W.pt.coord n
  have hy := W.pt.isTopologicallyNilpotent n
  let a := M.action.act d
  have ha : W.test.evalFormalEndo a y hy = 0 := by simpa only [mul_one] using hzero
  let P := localDiscMap v.w a.toPowerSeries
  have hP : P ≠ 0 := by
    intro he
    have h := congrArg (PowerSeries.coeff 1) he
    have h' : (algebraMap (𝓞 H) V ((n : 𝓞 H) * (v.p : 𝓞 H) ^ j)) = 0 := by
      simpa only [P, localDiscMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        PowerSeries.coeff_map, a, M.action.coeff_one_act, d, map_mul, map_pow, map_natCast, map_zero] using h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr n.pos.ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr v.prime.ne_zero))) (by simpa only [map_mul, map_pow,
        map_natCast] using h')
  let S : UniformTateTest V :=
    { W.test with
      algebraMapB := W.toK.comp V.subtype
      map_mem_plus := fun b ↦ W.toK_map_plus b b.property }
  obtain ⟨E, hX, hC, hEval⟩ := exists_series_evaluation S y hy
  let E' : PowerSeries V →+* W.test.carrier := S.plus.subtype.comp E
  have hE' (b : V) : E' (PowerSeries.C b) = algebraMap K W.test.carrier (V.subtype b) :=
    congrArg Subtype.val (hC b)
  have hsum := W.test.hasSum_evalFormalEndo a y hy
  have hEP : E' P = 0 := by
    have hf (k : ℕ) : S.algebraMapB (PowerSeries.coeff k P) =
        W.test.algebraMapB (PowerSeries.coeff k a.toPowerSeries) := by
      simp only [P, localDiscMap, PowerSeries.coeff_map]
      exact RingHom.congr_fun W.toK_comp_algebraMapB _
    have hchange := hEval P
    simp only [hf] at hchange
    exact (hchange.unique hsum).trans ha
  have hi := integral_of_series_eval_zero (V := V) (K := K) V.subtype Subtype.coe_injective
    E' hE' hP hEP
  rw [show E' PowerSeries.X = W.pt.coord n from hX] at hi
  exact hi

section TorsionLift

variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]

/-- A positive-degree distinguished polynomial has a root in its disc.
The coefficient estimate is the root bound of Tau Ceti, PowerSeries/RootBound. -/
private theorem distinguished_root {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : s ≠ 0)
    {f : PowerSeries L} (hd : TauCeti.PowerSeries.IsDistinguished r s f)
    (hf : f.IsRestricted r) : ∃ x : L, ‖x‖ ≤ r ∧ f.evalAt x = 0 := by
  obtain ⟨e, P, he, hm, heq⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq
    hd.coeff_ne_zero.isUnit hr hf
  have hP := TauCeti.PowerSeries.IsDistinguished.of_isUnit_mul
    (g := (P : PowerSeries L)) (heq.symm ▸ hd) hr he
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (fun h ↦ hs (hm.natDegree_eq.symm.trans
    (Polynomial.natDegree_eq_of_degree_eq_some h)))
  obtain ⟨i, hi, hxi⟩ := hm.monic.exists_apply_pow_le_apply_coeff_of_eval_eq_zero norm_nonneg
    norm_mul_le (MulHomClass.isPowMul normHom) IsUltrametricDist.isNonarchimedean_norm hx
  rw [hm.natDegree_eq] at hi hxi
  have hcoeff : ‖P.coeff i‖ * r ^ i ≤ r ^ s := by
    have h := PowerSeries.le_gaussNorm norm r (P : PowerSeries L) hP.hasGaussNorm i
    rw [← hP.norm_coeff_mul_pow_eq, Polynomial.coeff_coe, Polynomial.coeff_coe,
      ← hm.natDegree_eq, Polynomial.coeff_natDegree, hm.monic, norm_one, one_mul] at h
    rwa [hm.natDegree_eq] at h
  have hxr : ‖x‖ ≤ r := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le (Nat.sub_ne_zero_of_lt hi)).mp
    apply (mul_le_mul_iff_left₀ (pow_pos hr i)).mp
    rw [← pow_add, Nat.sub_add_cancel hi.le]
    exact (mul_le_mul_of_nonneg_right hxi (pow_nonneg hr.le i)).trans hcoeff
  refine ⟨x, hxr, ?_⟩
  have her : (e : PowerSeries L).IsRestricted r := e.property
  rw [← heq, her.evalAt_mul (TauCeti.PowerSeries.isRestricted_polynomial P) hxr,
    PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval, hx, mul_zero]

/-- Choose a closed disc of radius less than one on which a unit coefficient
dominates the constant term. Preparation then gives a positive-degree factor. -/
private theorem small_series_root (a : ℕ → L) (ha : ∀ i, ‖a i‖ ≤ 1) (h₀ : ‖a 0‖ < 1)
    (h₁ : ∃ i, ‖a i‖ = 1) :
    ∃ x : L, ‖x‖ < 1 ∧ HasSum (fun i ↦ a i * x ^ i) 0 := by
  obtain ⟨i, hi⟩ := h₁
  have hc : Continuous (fun r : ℝ ↦ r ^ i) := continuous_id.pow i
  have hnear : ∀ᶠ r : ℝ in nhds 1, ‖a 0‖ < r ^ i :=
    (hc.tendsto 1).eventually (lt_mem_nhds (by simpa only [one_pow] using h₀))
  have hpos : ∀ᶠ r : ℝ in nhds 1, 0 < r := Ioi_mem_nhds zero_lt_one
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, hr, hr', hri⟩ := (hlt.and ((hpos.and hnear).filter_mono nhdsWithin_le_nhds)).exists
  let P := PowerSeries.mk a
  have hP : P ≠ 0 := by
    intro h
    have hh : a i = 0 := (PowerSeries.coeff_mk i a).symm.trans
      ((congrArg (PowerSeries.coeff i) h).trans (map_zero _))
    rw [hh, norm_zero] at hi
    exact zero_ne_one hi
  have hres : P.IsRestricted r := by
    rw [PowerSeries.isRestricted_iff']
    simp only [P, PowerSeries.coeff_mk]
    exact squeeze_zero (fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _))
      (fun j ↦ mul_le_of_le_one_left (pow_nonneg hr'.le _) (ha j))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr'.le hr)
  obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished hr' hres hP
  have hs₀ : s ≠ 0 := by
    intro h
    have hle := PowerSeries.le_gaussNorm norm r P hs.hasGaussNorm i
    rw [← hs.norm_coeff_mul_pow_eq, h, pow_zero, mul_one] at hle
    simp only [P, PowerSeries.coeff_mk, hi, one_mul] at hle
    exact hri.not_ge hle
  obtain ⟨x, hx, he⟩ := distinguished_root hr' hs₀ hs hres
  refine ⟨x, hx.trans_lt hr, ?_⟩
  have h := hres.hasSum_evalAt hx
  rw [he] at h
  simpa only [P, PowerSeries.coeff_mk, smul_eq_mul] using h

/-- Cofinal indices p·n! allow arbitrary division without selecting a separate
prime-to-p inverse for every coordinate. -/
private theorem compatible_divisions {E : Type*} (d : ℕ → E → E)
    (h1 : ∀ x, d 1 x = x) (hm : ∀ n m x, d (n * m) x = d n (d m x))
    (hs : ∀ n, 0 < n → Function.Surjective (d n)) (p : ℕ) (hp : 0 < p) (x : E) :
    ∃ y : ℕ+ → E, (∀ n m : ℕ+, y n = d m.val (y (n * m))) ∧ y 1 = d p x ∧ y ⟨p, hp⟩ = x := by
  choose u hu using fun (n : ℕ) (e : E) ↦ hs (n + 1) (Nat.succ_pos n) e
  let z := Nat.rec (motive := fun _ ↦ E) x u
  have step (n : ℕ) : d (n + 1) (z (n + 1)) = z n := hu n (z n)
  let a (n : ℕ) := p * n.factorial
  have ha (n : ℕ+) : (n : ℕ) ∣ a n := dvd_mul_of_dvd_right (Nat.dvd_factorial n.pos le_rfl) _
  let y (n : ℕ+) := d (a n / n) (z n)
  have hy (n : ℕ+) (k : ℕ) (hk : n.val ≤ k) (m : ℕ) (he : n.val * m = a k) :
      y n = d m (z k) := by
    induction k, hk using Nat.le_induction generalizing m with
    | base =>
      have h : a n / n.val = m := by rw [← he, Nat.mul_div_cancel_left _ n.pos]
      exact congrArg (fun t ↦ d t (z n)) h
    | succ k hk ih =>
      have e : a (k + 1) = a k * (k + 1) := by
        dsimp only [a]
        rw [Nat.factorial_succ]
        ac_rfl
      have hd : n.val ∣ a k := dvd_mul_of_dvd_right (Nat.dvd_factorial n.pos hk) _
      obtain ⟨q, hq⟩ := hd
      have hm' : m = q * (k + 1) := Nat.eq_of_mul_eq_mul_left n.pos (by
        rw [he, e, hq, mul_assoc])
      rw [hm', hm, step, ih q hq.symm]
  have hbase (n : ℕ+) (m : ℕ) (he : n.val * m = p) : y n = d m x := by
    have h : a n / n.val = m * n.val.factorial := by
      dsimp only [a]
      rw [← he, mul_assoc, Nat.mul_div_cancel_left _ n.pos]
    have hf (k : ℕ) : d k.factorial (z k) = x := by
      induction k with
      | zero => exact h1 x
      | succ k ih =>
        rw [Nat.factorial_succ, mul_comm, hm, step, ih]
    dsimp only [y]
    rw [h, hm, hf]
  refine ⟨y, fun n m ↦ ?_, hbase 1 p (one_mul p), (hbase ⟨p, hp⟩ 1 (mul_one p)).trans (h1 x)⟩
  have h := hy n (n * m).val (Nat.le_mul_of_pos_right _ m.pos)
    (m.val * (a (n * m).val / (n * m).val)) (by
      rw [← mul_assoc, ← PNat.mul_coe, Nat.mul_div_cancel' (ha (n * m))])
  rw [hm] at h
  exact h

private theorem nil_norm_lt_one {x : L} (hx : IsTopologicallyNilpotent x) : ‖x‖ < 1 := by
  obtain ⟨n, hn⟩ := (hx.eventually_mem (Metric.ball_mem_nhds (0 : L) zero_lt_one)).exists
  rw [Metric.mem_ball, dist_zero_right, norm_pow] at hn
  exact lt_of_not_ge fun h ↦ hn.not_ge (one_le_pow₀ h)

private def divisionAction (M : IntegralModel c) (S : UniformTateTest (𝓞 H)) (n : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    {y : S.carrier // IsTopologicallyNilpotent y} :=
  ⟨S.evalFormalEndo (M.action.act (n : 𝓞 F)) x.val x.property,
    S.evalFormalEndo_isTopologicallyNilpotent _ _ _⟩

private theorem division_mul (S : UniformTateTest (𝓞 H)) (n m : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    divisionAction M S (n * m) x = divisionAction M S n (divisionAction M S m x) := by
  apply Subtype.ext
  dsimp only [divisionAction]
  rw [Nat.cast_mul, M.action.act_mul, S.evalFormalEndo_comp]

private theorem division_surjective (M : IntegralModel c)
    (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0) (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (n : ℕ) (hn : ∃ i, ‖φ (PowerSeries.coeff i (M.action.act (n : 𝓞 F)).toPowerSeries)‖ = 1) :
    Function.Surjective (divisionAction M (normedFieldTest L π hπ hπ' φ hφ) n) := by
  let S := normedFieldTest L π hπ hπ' φ hφ
  let e := M.action.act (n : 𝓞 F)
  let b (i : ℕ) := φ (PowerSeries.coeff i e.toPowerSeries)
  have h0 : b 0 = 0 := by
    dsimp only [b]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      e.zero_constantCoeff, map_zero]
  intro y
  let t : L := y.val
  let a (i : ℕ) : L := if i = 0 then -t else b i
  have hy : ‖t‖ < 1 := nil_norm_lt_one (x := t) y.property
  have ha : ‖a 0‖ < 1 := by simpa only [a, ite_true, norm_neg] using hy
  have hb (i) : ‖a i‖ ≤ 1 := by
    by_cases h : i = 0
    · subst i; exact ha.le
    · simp only [a, ite_eq_right h]; exact hφ _
  obtain ⟨j, hj⟩ : ∃ j, ‖b j‖ = 1 := hn
  have hj' : j ≠ 0 := fun h ↦ by rw [h, h0, norm_zero] at hj; exact zero_ne_one hj
  obtain ⟨x, hx, hs⟩ := small_series_root a hb ha ⟨j, by simp only [a, ite_eq_right hj', hj]⟩
  have hx' : IsTopologicallyNilpotent x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  refine ⟨⟨x, hx'⟩, Subtype.ext ?_⟩
  have ht : HasSum (fun i ↦ b i * x ^ i) t := by
    rw [← hasSum_nat_add_iff' 1] at hs ⊢
    simpa only [a, Finset.sum_range_one, Nat.succ_ne_zero, ite_false, ite_true,
      pow_zero, mul_one, zero_sub, neg_neg, h0, sub_zero] using hs
  exact (S.hasSum_evalFormalEndo e x hx').unique ht

/-- Solving [p](X)/X = 0 produces a nonzero torsion point since the constant
coefficient of this quotient is p. -/
private theorem division_first (M : IntegralModel c) (p : ℕ)
    (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0) (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (hp : ‖(p : L)‖ < 1) (hp' : (p : L) ≠ 0)
    (hunit : ∃ j, ‖φ (PowerSeries.coeff j (M.action.act (p : 𝓞 F)).toPowerSeries)‖ = 1) :
    let S := normedFieldTest L π hπ hπ' φ hφ
    ∃ x : {y : S.carrier // IsTopologicallyNilpotent y},
      x.val ≠ 0 ∧ (divisionAction M S p x).val = 0 := by
  intro S
  let e := M.action.act (p : 𝓞 F)
  let b (i : ℕ) := φ (PowerSeries.coeff i e.toPowerSeries)
  have h0 : b 0 = 0 := by
    dsimp only [b]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, e.zero_constantCoeff, map_zero]
  have h1 : b 1 = (p : L) := by
    dsimp only [b, e]
    rw [M.action.coeff_one_act, map_natCast, map_natCast]
  obtain ⟨j, hj⟩ : ∃ j, ‖b j‖ = 1 := hunit
  cases j with
  | zero => rw [h0, norm_zero] at hj; exact (zero_ne_one hj).elim
  | succ j =>
    obtain ⟨x, hx, hs⟩ := small_series_root (fun i ↦ b (i + 1)) (fun _ ↦ hφ _)
      (by simpa only [zero_add, h1] using hp) ⟨j, hj⟩
    have hx' : IsTopologicallyNilpotent x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
    refine ⟨⟨x, hx'⟩, ?_, (S.hasSum_evalFormalEndo e x hx').unique ?_⟩
    · intro h
      have hz : x = 0 := h
      have hsum := hs.unique (hasSum_single 0 fun i hi ↦ by rw [hz, zero_pow hi, mul_zero])
      rw [pow_zero, mul_one, zero_add, h1] at hsum
      exact hp' hsum.symm
    · have he : HasSum (fun i ↦ b (i + 1) * x ^ (i + 1)) 0 := by
        simpa only [pow_succ, ← mul_assoc, zero_mul] using hs.mul_right x
      have hh := HasSum.zero_add (f := fun i ↦ b i * x ^ i) he
      rw [h0, zero_mul, zero_add] at hh
      exact hh

private theorem p_unit_coefficient (v : ChartPlace H) (M : IntegralModel c) :
    ∃ j, ‖algebraMap (𝓞 H) (v.w.adicCompletion H)
      (PowerSeries.coeff j (M.action.act (v.p : 𝓞 F)).toPowerSeries)‖ = 1 := by
  let q := v.w.under (𝓞 F)
  obtain ⟨s⟩ := localGround_nonempty g (v := q) (w := v.w) ⟨rfl⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (q.adicCompletionIntegers F)
  obtain ⟨r, u, _, _, _, hu, he⟩ := divisionStep_height v M q s ϖ hϖ
  let j := v.p ^ r
  have hj : 0 < j := pow_pos v.prime.pos _
  let b := PowerSeries.coeff j (divisionStep v M)
  have hb : IsLocalRing.residue _ b = PowerSeries.coeff 1 u := by
    rw [← PowerSeries.coeff_map, he, PowerSeries.coeff_subst_X_pow hj.ne', ite_eq_left dvd_rfl,
      Nat.div_self hj, Algebra.algebraMap_self_apply]
  have hv : Valued.v b.val = 1 := b.property.antisymm (le_of_not_gt fun h ↦
    hu.ne_zero (hb.symm.trans ((LocalChart.residue_zero_iff_value_lt b).mpr h)))
  refine ⟨j, Valued.toNormedField.norm_eq_one_iff.mpr ?_⟩
  dsimp only [b, divisionStep, localDiscMap] at hv
  rw [PowerSeries.coeff_map] at hv
  exact hv

private theorem norm_prime_to_p (v : ChartPlace H) (m : ℕ) (hm : ¬ v.p ∣ m) :
    ‖algebraMap (𝓞 H) (v.w.adicCompletion H) m‖ = 1 := by
  have hchar : residueChar v.w = v.p := by
    have hp : (v.p : 𝓞 H ⧸ v.w.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.w.asIdeal)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr v.above
    exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime v.w) v.prime).mp
      ((CharP.cast_eq_zero_iff _ (residueChar v.w) v.p).mp hp)
  apply Valued.toNormedField.norm_eq_one_iff.mpr
  refine le_antisymm (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) m).property
    (le_of_not_gt fun h ↦ hm ?_)
  have hl := (v.w.valuedAdicCompletion_eq_valuation (K := H) (m : 𝓞 H)).symm.trans_lt h
  have hh := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((v.w.valuation_lt_one_iff_mem (K := H) _).mp hl)
  rw [map_natCast] at hh
  rwa [← hchar, ← CharP.cast_eq_zero_iff (𝓞 H ⧸ v.w.asIdeal) (residueChar v.w)]

private theorem all_divisions (v : ChartPlace H) (M : IntegralModel c)
    (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0) (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (hφ' : ∀ b, ‖φ b‖ = ‖algebraMap (𝓞 H) (v.w.adicCompletion H) b‖)
    (m : ℕ) (hm : 0 < m) :
    Function.Surjective (divisionAction M (normedFieldTest L π hπ hπ' φ hφ) m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hd : v.p ∣ m
    · obtain ⟨k, rfl⟩ := hd
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hm; omega)
      have hs := ih k (by simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right v.prime.one_lt hk) hk
      have hp := division_surjective M π hπ hπ' φ hφ v.p (by
        obtain ⟨j, hj⟩ := p_unit_coefficient v M
        exact ⟨j, (hφ' _).trans hj⟩)
      intro y
      obtain ⟨z, rfl⟩ := hp y
      obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, division_mul _ _ _ _⟩
    · apply division_surjective
      exact ⟨1, by rw [M.action.coeff_one_act, map_natCast, hφ', norm_prime_to_p v m hd]⟩

private theorem torsion_over_closure (v : ChartPlace H) (M : IntegralModel c)
    (ι : v.w.adicCompletion H →+* L) (hi : ∀ a, ‖ι a‖ = ‖a‖) :
    ∃ W : LocalTestOverX M v.w, IsField W.test.carrier ∧ W.pt.coord 1 = 0 ∧
      IsUnit (W.pt.coord ⟨v.p, v.prime.pos⟩) := by
  let φ := ι.comp (algebraMap (𝓞 H) (v.w.adicCompletion H))
  have hφ' (b) : ‖φ b‖ = ‖algebraMap (𝓞 H) (v.w.adicCompletion H) b‖ := hi _
  have hφ (b) : ‖φ b‖ ≤ 1 := (hφ' _).trans_le (Valued.toNormedField.norm_le_one_iff.mpr
    (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b).property)
  have hp : ‖(v.p : L)‖ < 1 := by
    rw [← map_natCast φ, hφ']
    exact Valued.toNormedField.norm_lt_one_iff.mpr
      ((v.w.valuedAdicCompletion_eq_valuation (K := H) (v.p : 𝓞 H)).trans_lt
        ((v.w.valuation_lt_one_iff_mem (K := H) _).mpr v.above))
  have hp' : (v.p : L) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero_iff _ ι.injective).mpr (Nat.cast_ne_zero.mpr v.prime.ne_zero)
  let S := normedFieldTest L _ hp hp' φ hφ
  obtain ⟨x, hx, hx'⟩ := division_first M v.p _ hp hp' φ hφ hp hp' (by
    obtain ⟨j, hj⟩ := p_unit_coefficient v M
    exact ⟨j, (hφ' _).trans hj⟩)
  have h1 (y) : divisionAction M S 1 y = y := by
    apply Subtype.ext
    dsimp only [divisionAction]
    rw [Nat.cast_one, M.action.act_one, S.evalFormalEndo_id]
  obtain ⟨y, hy, hy₀, hyp⟩ := compatible_divisions (divisionAction M S) h1 (division_mul S)
    (all_divisions v M _ hp hp' φ hφ hφ') v.p v.prime.pos x
  have hu : IsUnit (y ⟨v.p, v.prime.pos⟩).val := by
    rw [hyp]
    exact (isUnit_iff_ne_zero (G₀ := L)).mpr hx
  let pt : PuncturedTowerPoint M.action S :=
    ⟨fun n ↦ (y n).val, fun n ↦ (y n).property, fun n m ↦ congrArg Subtype.val (hy n m),
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self ⟨v.p, v.prime.pos⟩)) hu⟩
  have hc : Continuous ι := (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, ← map_sub, hi, dist_eq_norm]).continuous
  exact ⟨⟨⟨S, pt⟩, ι, hc, fun b hb ↦ (hi b).trans_le
    (Valued.toNormedField.norm_le_one_iff.mpr hb), rfl⟩,
    Field.toIsField L, (congrArg Subtype.val hy₀).trans hx', hu⟩

private theorem complete_closure {K : Type u} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (E : Type u) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
      (_ : IsAlgClosed E) (ι : K →+* E), ∀ a, ‖ι a‖ = ‖a‖ := by
  let A := AlgebraicClosure K
  let : NormedField A := spectralNorm.normedField K A
  let : NormedAlgebra K A := spectralNorm.normedAlgebra K A
  have : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := K) (L := A))
  let E := UniformSpace.Completion A
  let ι := (algebraMap A E).comp (algebraMap K A)
  have hi (a) : ‖ι a‖ = ‖a‖ := by rw [RingHom.comp_apply, norm_algebraMap', norm_algebraMap']
  have : CharZero E := (RingHom.charZero_iff ι.injective).mp inferInstance
  let : NontriviallyNormedField E :=
    { (inferInstance : NormedField E) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
        exact ⟨ι x, hx.trans_eq (hi x).symm⟩ }
  have : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed E := IsAlgClosed.of_denseRange (K := A) UniformSpace.Completion.denseRange_coe
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ι, hi⟩

end TorsionLift

/-- Paper: Complete IV.1.4.1–2, pp. 385–386. On the actual puncture h
and its logarithm can vanish while a later division coordinate and t are units. -/
theorem torsion_point (T : TowerParameter v M) :
    ∃ W : LocalTestOverX M v.w, IsField W.test.carrier ∧ W.pt.coord 1 = 0 ∧
      evalIdealLog W (W.pt.coord 1) = 0 ∧ IsUnit (W.pt.coord ⟨v.p, v.prime.pos⟩) ∧
      IsUnit (T.root W.integral 0) := by
  let : NontriviallyNormedField (v.w.adicCompletion H) :=
    Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
  obtain ⟨L, _, _, _, _, ι, hi⟩ := complete_closure (K := v.w.adicCompletion H)
  obtain ⟨W, hf, hz, hu⟩ := torsion_over_closure v M ι hi
  refine ⟨W, hf, hz, ?_, hu, (T.punctured W.integral).isUnit⟩
  apply (evalIdealLog_hasSum W _ (W.pt.isTopologicallyNilpotent 1)).unique
  have he : ∀ k : ℕ, W.toH (PowerSeries.coeff k (idealLog c)) * W.pt.coord 1 ^ k = 0 := by
    intro k
    cases k with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff,
        map_zero, zero_mul]
    | succ k => rw [hz, zero_pow (Nat.succ_ne_zero _), mul_zero]
  simp only [he]
  exact hasSum_zero

/-- Paper: Complete IV.1.4.2, p. 386. Fixed horizontal identification of
the given equivariant cover Y with the pullback of P_H. -/
structure HorizontalComparison (M : IntegralModel c) where
  Y : EquivariantFiniteEtaleCover M
  P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ
  e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P

namespace HorizontalComparison

variable (C : HorizontalComparison M) (v : ChartPlace H)

/-- Paper: Complete Lemma IV.1.4.2.1, p. 386. Isomorphisms on all mixed
tests, including tests meeting logarithm zeros, in the algebra direction. -/
@[expose] def MixedFamily :=
  ∀ W : LocalTestOverX M v.w,
    letI : Algebra H W.test.carrier := W.instAlgebraH
    (W.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[W.test.carrier] (C.Y.cover.alg W.toTestOverX).obj

/-- Paper: Complete Lemma IV.1.4.2.1, p. 386. An extension is natural for
all restrictions and agrees with the chosen family-test isomorphism. -/
structure ExtendsLog (f : C.MixedFamily v) : Prop where
  natural : ∀ {W Z : LocalTestOverX M v.w} (φ : LocalTestOverX.Hom W Z)
      (b : W.test.carrier) (r : C.P.V.unop.obj),
    letI : Algebra H W.test.carrier := W.instAlgebraH
    letI : Algebra H Z.test.carrier := Z.instAlgebraH
    C.Y.cover.pullbackMap φ.toHom (f W (b ⊗ₜ[H] r)) = f Z (φ.hom.toRingHom b ⊗ₜ[H] r)
  agreement : ∀ W (h : IsUnit (evalIdealLog W (W.pt.coord 1))),
    f W = invertibleLogIsoOnLocalTest M v.w v.p v.prime v.above C.Y C.P C.e W h

/-! ### Extension on the mixed puncture

Use cofinal Laurent charts with at least one point off the log zeros.
On each chart the isomorphism functor is represented by a finite étale
algebra. The prescribed graph on residue fields is closed where the
log has a positive lower bound, by evaluation on a bounded product.
Gauss displacements in the chosen tower stay on the chart and avoid the
zeros. The diagonal argument in `Torsion.extend_graph` then gives a clopen
extension, and `Torsion.partial_section` recovers an algebra section.
Uniqueness on charts supplies compatibility on all mixed tests. -/

section MixedDescent

open LocalChart Filter
open scoped nonZeroDivisors

-- Take a sufficiently small nonzero power of p in the completed algebraic closure.
-- Surjectivity of all division maps lifts it to the tower, while local injectivity
-- of the logarithm ensures that the resulting point is in the comparison locus.
private theorem mixed_logPoint (M : IntegralModel c) :
    Nonempty (InvertibleLogTest M v.w) := by
  let : NontriviallyNormedField (v.w.adicCompletion H) :=
    Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
  obtain ⟨L, _, _, _, _, ι, hi⟩ := complete_closure (K := v.w.adicCompletion H)
  let φ := ι.comp (algebraMap (𝓞 H) (v.w.adicCompletion H))
  have hφ' (b) : ‖φ b‖ = ‖algebraMap (𝓞 H) (v.w.adicCompletion H) b‖ := hi _
  have hφ (b) : ‖φ b‖ ≤ 1 := (hφ' _).trans_le (Valued.toNormedField.norm_le_one_iff.mpr
    (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b).property)
  have hp : ‖(v.p : L)‖ < 1 := by
    rw [← map_natCast φ, hφ']
    exact Valued.toNormedField.norm_lt_one_iff.mpr
      ((v.w.valuedAdicCompletion_eq_valuation (K := H) (v.p : 𝓞 H)).trans_lt
        ((v.w.valuation_lt_one_iff_mem (K := H) _).mpr v.above))
  have hp' : (v.p : L) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero_iff _ ι.injective).mpr (Nat.cast_ne_zero.mpr v.prime.ne_zero)
  let S := normedFieldTest L _ hp hp' φ hφ
  have h1 (y) : divisionAction M S 1 y = y := by
    apply Subtype.ext
    dsimp only [divisionAction]
    rw [Nat.cast_one, M.action.act_one, S.evalFormalEndo_id]

  have point (x : L) (hx : IsTopologicallyNilpotent x) (hne : x ≠ 0) :
      ∃ pt : PuncturedTowerPoint M.action S, pt.coord 1 = x := by
    obtain ⟨y, hy, _, hyp⟩ := compatible_divisions (divisionAction M S) h1 (division_mul S)
      (all_divisions v M _ hp hp' φ hφ hφ') 1 zero_lt_one ⟨x, hx⟩
    have hu : IsUnit (y 1).val := by
      rw [show y 1 = _ from hyp]
      exact (isUnit_iff_ne_zero (G₀ := L)).mpr hne
    exact ⟨⟨fun n ↦ (y n).val, fun n ↦ (y n).property, fun n m ↦ congrArg Subtype.val (hy n m),
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self 1)) hu⟩,
      congrArg Subtype.val hyp⟩
  have hc : Continuous ι := (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, ← map_sub, hi, dist_eq_norm]).continuous
  let W (pt : PuncturedTowerPoint M.action S) : LocalTestOverX M v.w :=
    ⟨⟨S, pt⟩, ι, hc, fun b hb ↦ (hi b).trans_le (Valued.toNormedField.norm_le_one_iff.mpr hb), rfl⟩
  have ht : IsTopologicallyNilpotent (v.p : L) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  obtain ⟨pt, _⟩ := point _ ht hp'
  let a (n : ℕ) := (v.p : L) ^ (n + 1)
  have ha (n) : IsTopologicallyNilpotent (a n) :=
    (isTopologicallyNilpotent_pow_iff (Nat.succ_ne_zero _)).mpr ht
  obtain ⟨n, hn⟩ := (eventually_zero_of_evalIdealLog_eq_zero (W pt) (Field.toIsField L)
    a ha (ht.comp (tendsto_add_atTop_nat 1))).exists
  obtain ⟨q, hq⟩ := point _ (ha n) (pow_ne_zero _ hp')
  refine ⟨W q, inferInstanceAs (Nontrivial L), ?_⟩
  rw [show (W q).pt.coord 1 = a n from hq]
  exact (isUnit_iff_ne_zero (G₀ := L)).mpr (fun e ↦ pow_ne_zero _ hp' (hn e))

variable {v}
variable {T : TowerParameter v M}

private theorem mixed_ratio {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a b : S.carrier) (ha : IsTopologicallyNilpotent a) (hb : IsUnit b) :
    ∀ᶠ n : ℕ in atTop, ∃ c ∈ S.plus, a ^ n = b * c := by
  obtain ⟨u, hu⟩ := hb.exists_right_inv
  have h : Tendsto (fun n : ℕ ↦ u * a ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := u)).mul ha
  filter_upwards [h.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with n hn
  exact ⟨_, hn, by rw [← mul_assoc, hu, one_mul]⟩

private def mixed_band (n : ℕ) (hn : 1 < n) : Band :=
  let h : (1 : ℚ) < n := by exact_mod_cast hn
  .mixed (n : ℚ)⁻¹ n (inv_pos.mpr (zero_lt_one.trans h)) ((inv_lt_one_of_one_lt₀ h).trans h)

-- The same exponent works for both ratios, even on a test with zero carrier.
private theorem mixed_bound (T : TowerParameter v M) (W : LocalTestOverX M v.w) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 < n, Factors T W.integral (mixed_band n hn) := by
  have hp : IsUnit (W.integral.toV v.π) := (pi_value_nonzero v).isUnit.map W.toK
  have hπ : IsTopologicallyNilpotent (W.integral.toV v.π) :=
    (pi_topologically_nilpotent v).map W.continuous_toK
  have ht := T.punctured W.integral
  filter_upwards [mixed_ratio W.test _ _ hπ ht.isUnit,
    mixed_ratio W.test _ _ ht.isTopologicallyNilpotent hp] with n h₁ h₂ hn
  have hn' := Nat.zero_lt_of_lt hn
  simp only [mixed_band, Factors, Rat.inv_natCast_num_of_pos hn', Rat.inv_natCast_den_of_pos hn',
    Int.toNat_one, Rat.den_natCast, Rat.num_natCast, Int.toNat_natCast, pow_one]
  exact ⟨hp, h₁, h₂⟩

private theorem mixed_clearIndex (j : exponents v.p) :
    ∃ d k l : ℕ, j + k • rootIndex v.p d = l • rootIndex v.p d := by
  obtain ⟨d, m, hm⟩ := (mem_exponents v.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (v.p : ℚ) ≠ 0 := by exact_mod_cast v.prime.ne_zero
  refine ⟨d, (-m).toNat, m.toNat, Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((v.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

variable {a b : ℚ}

-- The form with integral coefficients avoids choosing a field map on the
-- underlying integral test until after transport along the chart equality.
private def mixed_dense (T : TowerParameter v M) (W : IntegralLocalTest M v.w) : Prop :=
  ∀ R : Subring W.test.carrier, IsClosed (R : Set W.test.carrier) →
    (∀ b, W.toV b ∈ R) →
    (∀ b : v.w.adicCompletionIntegers H, b.val ≠ 0 → ∃ z ∈ R, W.toV b * z = 1) →
    (∀ n a b (w : W.test.carrier), w * T.root W n ^ a = T.root W n ^ b → w ∈ R) →
    ∀ w, w ∈ R

private theorem mixed_generate {ha : 0 < a} {hab : a < b}
    {Z : LaurentChart (baseField v) (.mixed a b ha hab)} (x : ChartPoint T Z) :
    mixed_dense T x.testOverV := by
  classical
  intro R hR hc hi hr a
  have hmono (j : exponents v.p) (y : Z.test.carrier)
      (hy : ∀ i, Z.coeff y i = if i = j then 1 else 0) : y ∈ R := by
    obtain ⟨d, k, l, he⟩ := mixed_clearIndex j
    let t : Z.test.carrier := T.root x.testOverV d
    have ht (i) : Z.coeff t i = if i = rootIndex v.p d then 1 else 0 := by
      simpa only [Subtype.val_inj] using! x.roots d i
    apply hr d k l y
    change y * t ^ k = t ^ l
    refine Z.ext fun i ↦ ?_
    simp only [monomial_mul hy (monomial_pow ht k), monomial_pow ht l, he, one_pow, one_mul]
  have hcoeff (j : exponents v.p) (c : v.w.adicCompletion H) (y : Z.test.carrier)
      (hy : ∀ i, Z.coeff y i = if i = j then c else 0) : y ∈ R := by
    have hb (u : v.w.adicCompletionIntegers H) (i) :
        Z.coeff (x.toV u) i = if i = 0 then u.val else 0 := by
      have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      simpa only [hi] using! x.constants u i
    by_cases h : Valued.v c ≤ 1
    · obtain ⟨z, hz⟩ := exists_monomial Z j 1 (fun _ _ h ↦ by cases h)
      let u : v.w.adicCompletionIntegers H := ⟨c, h⟩
      have he : y = z * x.toV u := Z.ext fun i ↦ by
        rw [hy, monomial_mul hz (hb u), add_zero]
        exact congrArg (fun d : (baseField v).L ↦ if i = j then d else 0) (one_mul u.val).symm
      rw [he]
      exact R.mul_mem (hmono j z hz) (hc u)
    have hn : c ≠ 0 := fun e ↦ h (by rw [e, map_zero]; exact zero_le_one)
    let u : v.w.adicCompletionIntegers H := ⟨c⁻¹, by
      show Valued.v c⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)⟩
    have hm := hmono j (y * x.toV u) (fun i ↦ by
      rw [monomial_mul hy (hb u), add_zero]
      exact congrArg (fun d : v.w.adicCompletion H ↦ if i = j then d else 0) (mul_inv_cancel₀ hn))
    obtain ⟨z, hz, he⟩ := hi u (inv_ne_zero hn)
    have hmem := R.mul_mem hm hz
    let z' : Z.test.carrier := z
    change (y * x.toV u) * z' ∈ R at hmem
    rwa [mul_assoc, show x.toV u * z' = 1 from he, mul_one] at hmem
  refine closure_minimal ?_ hR (Z.dense a)
  intro y hy
  have hfin : (Function.support (Z.coeff y)).Finite := hy
  choose z hz using fun i ↦ exists_monomial Z i (Z.coeff y i) (fun _ _ h ↦ by cases h)
  let s := hfin.toFinset
  have he : y = ∑ i ∈ s, z i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  rw [he]
  exact R.sum_mem fun i _ ↦ hcoeff i _ _ (hz i)

-- Use the cofinal family [1/n, n], requiring a map to some nonzero
-- log-unit test so that a comparison on this chart can be detected there.
private def mixed_chart (T : TowerParameter v M) (U : LocalTestOverX M v.w) : Prop :=
  (∃ (n : ℕ) (hn : 1 < n) (A : LaurentChart (baseField v) (mixed_band n hn))
    (x : ChartPoint T A), U.integral = x.testOverV) ∧
  ∃ L : InvertibleLogTest M v.w, Nonempty (LocalTestOverX.Hom U L.toLocalTestOverX)

private theorem mixed_factor {ha : 0 < a} {hab : a < b}
    {Z : LaurentChart (baseField v) (.mixed a b ha hab)} (x : ChartPoint T Z)
    {U Q : LocalTestOverX M v.w}
    (he : U.integral = x.testOverV) (hf : Factors T Q.integral (.mixed a b ha hab)) :
    Nonempty (LocalTestOverX.Hom U Q) := by
  have h : Nonempty (IntegralLocalTest.Hom U.integral Q.integral) := by
    rw [he]
    exact (x.factor_iff _).mp hf
  obtain ⟨f⟩ := h
  refine ⟨f.toHom, ?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors (v.w.adicCompletionIntegers H))
  exact f.comm_toV

-- Enlarge one annulus to contain both tests and the log-unit point.
private theorem mixed_common (T : TowerParameter v M) (P Q : LocalTestOverX M v.w) :
    ∃ U, mixed_chart T U ∧ Nonempty (LocalTestOverX.Hom U P) ∧ Nonempty (LocalTestOverX.Hom U Q) := by
  obtain ⟨L⟩ := mixed_logPoint v M
  obtain ⟨n, hn, hp, hq, hl⟩ := ((eventually_gt_atTop 1).and ((mixed_bound T P).and
    ((mixed_bound T Q).and (mixed_bound T L.toLocalTestOverX)))).exists
  obtain ⟨A⟩ := laurentChart_nonempty (baseField v) (mixed_band n hn)
  obtain ⟨x⟩ := chartPoint_nonempty T A
  obtain ⟨U, he, _⟩ := x.mixed
  exact ⟨U, ⟨⟨n, hn, A, x, he⟩, L, mixed_factor x he (hl hn)⟩,
    mixed_factor x he (hp hn), mixed_factor x he (hq hn)⟩

private theorem mixed_unit (T : TowerParameter v M) (W : IntegralLocalTest M v.w) (d : ℕ) :
    IsUnit (T.root W d) := by
  induction d with
  | zero => exact (T.punctured W).isUnit
  | succ d ih => rw [← T.root_pow W d] at ih; exact (isUnit_pow_iff v.prime.ne_zero).mp ih

private def mixed_coords {U : LocalTestOverX M v.w} (hu : mixed_chart T U) :
    Torsion.Coordinates U.test.carrier (v.w.adicCompletion H) where
  c := U.toK
  t := T.root U.integral
  p := v.p
  step := T.root_pow U.integral
  pos := v.prime.pos
  unit := mixed_unit T U.integral
  dense := by
    have hd : mixed_dense T U.integral := by
      obtain ⟨n, hn, A, x, he⟩ := hu.1
      rw [he]
      exact mixed_generate x
    intro R hR hc hr
    refine hd R hR (fun u ↦ hc u.val) (fun u h ↦ ⟨_, hc u.val⁻¹, ?_⟩) hr
    exact (map_mul U.toK u.val u.val⁻¹).symm.trans
      ((congrArg U.toK (mul_inv_cancel₀ h)).trans (map_one _))

private theorem mixed_root {U Q : LocalTestOverX M v.w} (T : TowerParameter v M)
    (f : LocalTestOverX.Hom U Q) (n : ℕ) :
    f.hom.toRingHom (T.root U.integral n) = T.root Q.integral n :=
  map_root T (W := U.integral) (Z := Q.integral) ⟨f.toHom, congrArg (fun p ↦ RingHom.comp p (v.w.adicCompletionIntegers H).subtype)
    f.comm_toK⟩ n

private theorem mixed_hom {U Q : LocalTestOverX M v.w} (hu : mixed_chart T U)
    (f g : LocalTestOverX.Hom U Q) : f = g := by
  apply LocalTestOverX.Hom.ext
  apply UniformTateTest.Hom.ext
  apply RingHom.ext
  refine (mixed_coords hu).dense (f.hom.toRingHom.eqLocus g.hom.toRingHom)
    (isClosed_eq f.hom.continuous_toRingHom g.hom.continuous_toRingHom)
    (fun z ↦ RingHom.congr_fun (f.comm_toK.trans g.comm_toK.symm) z) ?_
  intro n a b w hw
  let z : Q.test.carrier := T.root Q.integral n
  have h (i : LocalTestOverX.Hom U Q) : i.hom.toRingHom w * z ^ a = z ^ b := by
    have hi : i.hom.toRingHom ((mixed_coords hu).t n) = z := mixed_root T i n
    have e := congrArg i.hom.toRingHom hw
    rwa [map_mul, map_pow, map_pow, hi] at e
  exact ((mixed_unit T Q.integral n).pow a).mul_left_inj.mp ((h f).trans (h g).symm)

end MixedDescent

section MixedGluing

open Masullo.PartIV.Chapter1.Torsion LocalChart

variable {v} {T : TowerParameter v M}
variable {U W Z : LocalTestOverX M v.w}

private theorem mixed_scalarExtension_ext {R S A B : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R S] [Algebra R A] [Algebra S B]
    {f g : (S ⊗[R] A) ≃ₐ[S] B} (h : ∀ a, f (1 ⊗ₜ[R] a) = g (1 ⊗ₜ[R] a)) : f = g := by
  refine AlgEquiv.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
  · intro b a
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private def mixed_coverBaseChange (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    (V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) ≃ₐ[V.test.carrier] (Y.alg V).obj :=
  AlgEquiv.ofBijective (baseChangeHom M f (Y.pullbackMap f) (Y.pullbackMap_algebraMap f))
    (Y.isBaseChange f)

private theorem mixed_coverBaseChange_tmul (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V)
    (b : V.test.carrier) (x : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    mixed_coverBaseChange Y f (b ⊗ₜ[U.test.carrier] x) =
      algebraMap V.test.carrier (Y.alg V).obj b * Y.pullbackMap f x := rfl

private theorem mixed_coverBaseChange_one (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V)
    (x : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    mixed_coverBaseChange Y f ((1 : V.test.carrier) ⊗ₜ[U.test.carrier] x) = Y.pullbackMap f x := by
  exact (mixed_coverBaseChange_tmul Y f 1 x).trans
    (by rw [map_one, one_mul])

private theorem mixed_cover_comp_apply (Y : FiniteEtaleCover M) {U V W : TestOverX M}
    (f : U ⟶ V) (g : V ⟶ W) (x : (Y.alg U).obj) :
    Y.pullbackMap (f ≫ g) x = Y.pullbackMap g (Y.pullbackMap f x) :=
  RingHom.congr_fun (Y.pullbackMap_comp f g) x

private theorem mixed_cover_scalar_apply (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (f : U ⟶ V) (b : U.test.carrier) :
    Y.pullbackMap f (algebraMap U.test.carrier (Y.alg U).obj b) =
      algebraMap V.test.carrier (Y.alg V).obj (f.hom.toRingHom b) :=
  RingHom.congr_fun (Y.pullbackMap_algebraMap f) b

-- Base change on both sides of a comparison along a mixed test map.
private def mixed_pull (f : LocalTestOverX.Hom W Z)
    (e : letI := W.instAlgebraH
         (W.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) :
    letI := Z.instAlgebraH
    (Z.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[Z.test.carrier]
      (C.Y.cover.alg Z.toTestOverX).obj := by
  let := W.instAlgebraH
  let := Z.instAlgebraH
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower H W.test.carrier Z.test.carrier :=
    IsScalarTower.of_algebraMap_eq fun b ↦
      (RingHom.congr_fun f.comm_toK (algebraMap H (v.w.adicCompletion H) b)).symm
  exact (Algebra.TensorProduct.cancelBaseChange H W.test.carrier Z.test.carrier
    Z.test.carrier C.P.V.unop.obj).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Z.test.carrier ≃ₐ[Z.test.carrier] Z.test.carrier)
        e).trans (mixed_coverBaseChange C.Y.cover f.toHom))

private theorem mixed_one (f : LocalTestOverX.Hom W Z)
    (e : letI := W.instAlgebraH
         (W.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) (r : C.P.V.unop.obj) :
    letI := W.instAlgebraH
    letI := Z.instAlgebraH
    mixed_pull C f e (1 ⊗ₜ[H] r) =
      C.Y.cover.pullbackMap f.toHom (e (1 ⊗ₜ[H] r)) :=
  mixed_coverBaseChange_one C.Y.cover f.toHom _

-- The condition on a single chart uses only the already prescribed
-- comparisons on log-unit tests over it.
private def mixed_good (W : LocalTestOverX M v.w)
    (e : letI := W.instAlgebraH
         (W.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) : Prop :=
  ∀ (Z : LocalTestOverX M v.w) (f : LocalTestOverX.Hom W Z)
    (h : IsUnit (evalIdealLog Z (Z.pt.coord 1))),
    mixed_pull C f e = invertibleLogIsoOnLocalTest M v.w v.p v.prime v.above C.Y C.P C.e Z h

private def mixed_join (f : LocalTestOverX.Hom U W) (g : LocalTestOverX.Hom W Z) :
    LocalTestOverX.Hom U Z := by
  let i : U.toTestOverX ⟶ W.toTestOverX := f.toHom
  let j : W.toTestOverX ⟶ Z.toTestOverX := g.toHom
  refine ⟨i ≫ j, ?_⟩
  exact (RingHom.comp_assoc U.toK f.hom.toRingHom g.hom.toRingHom).trans
    ((congrArg g.hom.toRingHom.comp f.comm_toK).trans g.comm_toK)

private theorem mixed_comp (f : LocalTestOverX.Hom U W) (g : LocalTestOverX.Hom W Z) (e) :
    mixed_pull C g (mixed_pull C f e) = mixed_pull C (W := U) (Z := Z) (mixed_join f g) e := by
  let := Z.instAlgebraH
  refine mixed_scalarExtension_ext fun r ↦ ?_
  rw [mixed_one, mixed_one, mixed_one]
  exact (mixed_cover_comp_apply C.Y.cover f.toHom g.toHom _).symm

private theorem mixed_good_pull (f : LocalTestOverX.Hom W Z) {e} (he : mixed_good C W e) :
    mixed_good C Z (mixed_pull C f e) := by
  intro P g h
  rw [mixed_comp]
  exact he P (mixed_join f g) h

-- Represent two isomorphisms by sections of the same finite étale algebra.
-- Their equality after scalar extension can be tested on pure tensors.
private theorem mixed_isoPoints {R E D : Type u} [CommRing R] [CommRing E] [CommRing D]
    [Algebra R E] [Algebra R D] [Module.Finite R E] [Algebra.Etale R E]
    [Module.Finite R D] [Algebra.Etale R D] (θ η : E ≃ₐ[R] D) :
    ∃ (I : Type u) (_ : CommRing I) (_ : Algebra R I), Module.Finite R I ∧ Algebra.Etale R I ∧
      ∃ s t : I →ₐ[R] R, ∀ (S : Type u) [CommRing S] [Algebra R S],
        (∀ i, algebraMap R S (s i) = algebraMap R S (t i)) ↔
          ∀ x, (1 : S) ⊗ₜ[R] θ x = (1 : S) ⊗ₜ[R] η x := by
  obtain ⟨I, cI, aI, hI, eI, rep, nat⟩ := finiteEtale_isom_representable (R := R) E D
  let point (e : E ≃ₐ[R] D) := (rep R).symm
    (((Algebra.TensorProduct.lid R E).trans e).trans (Algebra.TensorProduct.lid R D).symm)
  refine ⟨I, cI, aI, hI, eI, point θ, point η, ?_⟩
  intro S _ _
  let φ := Algebra.ofId R S
  have h (e : E ≃ₐ[R] D) (x : E) :
      rep S (φ.comp (point e)) (1 ⊗ₜ[R] x) = (1 : S) ⊗ₜ[R] e x := by
    rw [← nat]
    simp only [point, Equiv.apply_symm_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.lid_tmul,
      one_smul]
    change Algebra.TensorProduct.map φ (AlgHom.id R D) ((1 : R) ⊗ₜ[R] e x) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  constructor
  · intro he x
    rw [← h θ, ← h η, show φ.comp (point θ) = φ.comp (point η) from AlgHom.ext he]
  · intro he
    have hh : φ.comp (point θ) = φ.comp (point η) :=
      (rep S).injective (mixed_scalarExtension_ext (fun x ↦ (h θ x).trans ((he x).trans (h η x).symm)))
    exact DFunLike.congr_fun hh

-- An idempotent on a domain that becomes one in a nonzero algebra is one.
-- Apply this to the equalizer of the two sections of the isomorphism scheme.
open Algebra.FormallyUnramified in
private theorem mixed_rigid {R E D S : Type u} [CommRing R] [IsDomain R]
    [CommRing E] [CommRing D] [CommRing S] [Nontrivial S] [Algebra R S]
    [Algebra R E] [Algebra R D] [Module.Finite R E] [Algebra.Etale R E]
    [Module.Finite R D] [Algebra.Etale R D] (θ η : E ≃ₐ[R] D)
    (h : ∀ x, (1 : S) ⊗ₜ[R] θ x = (1 : S) ⊗ₜ[R] η x) : θ = η := by
  obtain ⟨I, cI, aI, hI, eI, s, t, eq⟩ := mixed_isoPoints θ η
  let r := Algebra.ofId R S
  have he : r.comp s = r.comp t := AlgHom.ext ((eq S).mpr h)
  have hid : r (equalizerIdempotent s t) = 1 := by
    rw [map_equalizerIdempotent, he, equalizerIdempotent_self]
  have hst : s = t := by
    apply equalizerIdempotent_eq_one_iff.mp
    refine (IsIdempotentElem.iff_eq_zero_or_one.mp
      (isIdempotentElem_equalizerIdempotent s t)).resolve_left fun hz ↦ ?_
    rw [hz, map_zero] at hid
    exact zero_ne_one hid
  refine AlgEquiv.ext fun x ↦ ?_
  have hh := congrArg (Algebra.TensorProduct.lid R D) ((eq R).mp (by rw [hst]; exact fun _ ↦ rfl) x)
  simpa only [Algebra.TensorProduct.lid_tmul, one_smul] using hh

private theorem mixed_tmul (f : LocalTestOverX.Hom W Z)
    (e : letI := W.instAlgebraH
         (W.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj)
    (b : W.test.carrier) (r : C.P.V.unop.obj) :
    letI := W.instAlgebraH
    letI := Z.instAlgebraH
    C.Y.cover.pullbackMap f.toHom (e (b ⊗ₜ[H] r)) =
      mixed_pull C f e (f.hom.toRingHom b ⊗ₜ[H] r) := by
  let := W.instAlgebraH
  let := Z.instAlgebraH
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, Algebra.smul_def, map_mul,
    mixed_cover_scalar_apply, ← mixed_one]
  symm
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, Algebra.smul_def]

private theorem mixed_unique (hu : mixed_chart T U) {e d}
    (he : mixed_good C U e) (hd : mixed_good C U d) : e = d := by
  obtain ⟨L, ⟨f⟩⟩ := hu.2
  have h := (he _ f L.isUnit_log_h).trans (hd _ f L.isUnit_log_h).symm
  have : IsDomain U.test.carrier := by
    obtain ⟨n, hn, A, x, hx⟩ := hu.1
    suffices IsDomain U.integral.test.carrier from this
    rw [hx]
    exact A.domain
  let := U.instAlgebraH
  let := L.toLocalTestOverX.instAlgebraH
  let := f.hom.toRingHom.toAlgebra
  have : Nontrivial L.toLocalTestOverX.test.carrier := L.nontrivial
  apply mixed_rigid (S := L.toLocalTestOverX.test.carrier)
  intro x
  apply (mixed_coverBaseChange C.Y.cover f.toHom).injective
  rw [mixed_coverBaseChange_one, mixed_coverBaseChange_one]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b r =>
    exact (mixed_tmul C f e b r).trans
      ((AlgEquiv.congr_fun h _).trans (mixed_tmul C f d b r).symm)

private theorem mixed_family_pull {d : C.MixedFamily v} (hd : C.ExtendsLog v d)
    (f : LocalTestOverX.Hom W Z) : mixed_pull C f (d W) = d Z := by
  let := Z.instAlgebraH
  refine mixed_scalarExtension_ext fun r ↦ ?_
  have h := hd.natural f 1 r
  rw [map_one] at h
  exact (mixed_one C f (d W) r).trans h

private theorem mixed_family_good {d : C.MixedFamily v} (hd : C.ExtendsLog v d)
    (W : LocalTestOverX M v.w) : mixed_good C W (d W) :=
  fun Z f h ↦ (mixed_family_pull C hd f).trans (hd.agreement Z h)

-- Unconditional uniqueness on all mixed tests, including those supported
-- entirely on logarithm zeros.
private theorem mixed_family_unique {d e : C.MixedFamily v}
    (hd : C.ExtendsLog v d) (he : C.ExtendsLog v e) : d = e := by
  obtain ⟨T⟩ := towerParameter_nonempty v M
  funext W
  obtain ⟨U, hu, ⟨i⟩, _⟩ := mixed_common T W W
  have h := mixed_unique C hu (mixed_family_good C hd U) (mixed_family_good C he U)
  exact (mixed_family_pull C hd i).symm.trans
    ((congrArg (mixed_pull C i) h).trans (mixed_family_pull C he i))

private theorem mixed_independent
    (h : ∀ U, mixed_chart T U → ∃ e, mixed_good C U e)
    (hu : mixed_chart T U) (hw : mixed_chart T W)
    (f : LocalTestOverX.Hom U Z) (g : LocalTestOverX.Hom W Z)
    {e d} (he : mixed_good C U e) (hd : mixed_good C W d) :
    mixed_pull C f e = mixed_pull C g d := by
  obtain ⟨P, hp, ⟨i⟩, ⟨j⟩⟩ := mixed_common T U W
  obtain ⟨a, ha⟩ := h P hp
  have hi := mixed_unique C hu he (mixed_good_pull C i ha)
  have hj := mixed_unique C hw hd (mixed_good_pull C j ha)
  rw [hi, hj, mixed_comp, mixed_comp, mixed_hom (Q := Z) hp (mixed_join i f) (mixed_join j g)]

private theorem mixed_value
    (h : ∀ U, mixed_chart T U → ∃ e, mixed_good C U e) (W : LocalTestOverX M v.w) :
    ∃ e, mixed_good C W e ∧ ∀ U, mixed_chart T U → ∀ (f : LocalTestOverX.Hom U W) (d),
      mixed_good C U d → mixed_pull C f d = e := by
  obtain ⟨U, hu, ⟨f⟩, _⟩ := mixed_common T W W
  obtain ⟨d, hd⟩ := h U hu
  exact ⟨mixed_pull C f d, mixed_good_pull C f hd,
    fun _ hz g _ hg ↦ mixed_independent C h hz hu g f hg hd⟩

private theorem mixed_reduce
    (h : ∀ U, mixed_chart T U → ∃ e, mixed_good C U e) :
    ∃! f, C.ExtendsLog v f := by
  choose e he using mixed_value C h
  have hext : C.ExtendsLog v e := by
    constructor
    · intro W Z f b r
      obtain ⟨U, hu, ⟨i⟩, _⟩ := mixed_common T W W
      obtain ⟨d, hd⟩ := h U hu
      have hh : mixed_pull C f (e W) = e Z := by
        rw [← (he W).2 U hu i d hd, mixed_comp]
        exact (he Z).2 U hu (mixed_join i f) d hd
      exact (mixed_tmul C f (e W) b r).trans (AlgEquiv.congr_fun hh _)
    · intro W hw
      let := W.instAlgebraH
      let i : LocalTestOverX.Hom W W := 𝟙 W
      refine Eq.trans ?_ ((he W).1 W i hw)
      refine mixed_scalarExtension_ext fun r ↦ ?_
      rw [mixed_one]
      exact (RingHom.congr_fun (C.Y.cover.pullbackMap_id W.toTestOverX) _).symm
  exact ⟨e, hext, fun _ hd ↦ mixed_family_unique C hd hext⟩

variable {t : U.test.carrier} {ρ : ℝ}

private def changeTest (U : LocalTestOverX M v.w) {A : UniformTateTest (𝓞 H)}
    (f : U.test ⟶ A) (pt : PuncturedTowerPoint M.action A) : LocalTestOverX M v.w where
  test := A
  pt := pt
  toK := f.toRingHom.comp U.toK
  continuous_toK := f.continuous_toRingHom.comp U.continuous_toK
  toK_map_plus b hb := f.map_mem_plus _ (U.toK_map_plus b hb)
  toK_comp_algebraMapB := by
    rw [RingHom.comp_assoc, U.toK_comp_algebraMapB, f.commutes]

-- Choose the map to the residue field with its underlying ring map explicit.
private def resTestHom (x : RankOneSpectrum U.test t ρ) (h : 0 < ρ) (h' : ρ < 1) :
    U.test ⟶ x.residueFieldTest h h' where
  toRingHom := x.residueMap
  continuous_toRingHom := x.continuous_residueMap
  map_mem_plus a ha := (x.norm_residueMap a).trans_le (x.le_one_on_plus a ha)
  commutes := rfl

private def resLocal (x : RankOneSpectrum U.test t ρ) (h : 0 < ρ) (h' : ρ < 1) :
    LocalTestOverX M v.w :=
  let i := resTestHom (U := U) x h h'
  changeTest U i (U.pt.map i)

private def resLocalHom (x : RankOneSpectrum U.test t ρ) (h : 0 < ρ) (h' : ρ < 1) :
    LocalTestOverX.Hom U (resLocal (U := U) x h h') :=
  ⟨⟨resTestHom (U := U) x h h', rfl⟩, rfl⟩

-- Pull a field point back to the chart and compare the two completed residue fields.
private theorem resFactor (f : LocalTestOverX.Hom U Z)
    (q : RankOneSpectrum Z.test (f.hom.toRingHom t) ρ) (h : 0 < ρ) (h' : ρ < 1) :
    ∃ (x : RankOneSpectrum U.test t ρ)
      (m : LocalTestOverX.Hom (resLocal (U := U) x h h') (resLocal (U := Z) q h h'))
      (k : x.CompletedResidueField →+* q.CompletedResidueField),
      m.hom.toRingHom = k ∧ Isometry k ∧
        ∀ a, k (x.residueMap a) = q.residueMap (f.hom.toRingHom a) := by
  let s : MulRingSeminorm U.test.carrier :=
    { toFun := fun b ↦ q.seminorm (f.hom.toRingHom b)
      map_zero' := by rw [map_zero, map_zero]
      add_le' := fun b c ↦ by rw [map_add]; exact map_add_le_add _ _ _
      neg' := fun b ↦ by rw [map_neg]; exact map_neg_eq_map _ _
      map_one' := by rw [map_one, map_one]
      map_mul' := fun b c ↦ by rw [map_mul, map_mul] }
  let x : RankOneSpectrum U.test t ρ :=
    ⟨s, q.continuous_seminorm.comp f.hom.continuous_toRingHom,
      fun a ha ↦ q.le_one_on_plus _ (f.hom.map_mem_plus a ha), q.normalized⟩
  obtain ⟨k, hk, he⟩ := Torsion.extendResidue x (q.residueMap.comp f.hom.toRingHom)
    (fun a ↦ q.norm_residueMap _)
  let φ : x.residueFieldTest h h' ⟶ q.residueFieldTest h h' :=
    { toRingHom := k
      continuous_toRingHom := hk.continuous
      map_mem_plus := fun a ha ↦ (hk.norm_map_of_map_zero (map_zero k) a).trans_le ha
      commutes := RingHom.ext fun b ↦ (he _).trans
        (congrArg q.residueMap (RingHom.congr_fun f.hom.commutes b)) }
  refine ⟨x, ⟨⟨φ, PuncturedTowerPoint.ext (funext fun n ↦ ?_)⟩, RingHom.ext fun a ↦ ?_⟩,
    k, rfl, hk, he⟩
  · exact (he _).trans (congrArg q.residueMap (congrArg (fun p ↦ p.coord n) f.map_pt))
  · exact (he _).trans (congrArg q.residueMap (RingHom.congr_fun f.comm_toK a))

private theorem pullLog (f : LocalTestOverX.Hom W Z)
    (hw : IsUnit (evalIdealLog W (W.pt.coord 1))) (hz : IsUnit (evalIdealLog Z (Z.pt.coord 1)))
    (hn : Nontrivial Z.test.carrier) :
    mixed_pull C f (invertibleLogIsoOnLocalTest M v.w v.p v.prime v.above C.Y C.P C.e W hw) =
      invertibleLogIsoOnLocalTest M v.w v.p v.prime v.above C.Y C.P C.e Z hz := by
  let X : InvertibleLogTest M v.w := ⟨W, f.hom.toRingHom.domain_nontrivial, hw⟩
  let Y : InvertibleLogTest M v.w := ⟨Z, hn, hz⟩
  rw [invertibleLogIsoOnLocalTest_eq M v.w v.p v.prime v.above C.Y C.P C.e X,
      invertibleLogIsoOnLocalTest_eq M v.w v.p v.prime v.above C.Y C.P C.e Y]
  let := Z.instAlgebraH
  refine mixed_scalarExtension_ext fun r ↦ ?_
  have he := invertibleLogIso_natural M v.w v.p v.prime v.above C.Y C.P C.e
    (W₁ := X) (W₂ := Y) f 1 r
  rw [map_one] at he
  exact (mixed_one C f _ r).trans he

private theorem resExt {z : Z.test.carrier} (ht : Huber.IsPseudoUniformizer z)
    (h : 0 < ρ) (h' : ρ < 1)
    (e d : letI := Z.instAlgebraH
      (Z.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[Z.test.carrier] (C.Y.cover.alg Z.toTestOverX).obj)
    (he : ∀ q : RankOneSpectrum Z.test z ρ,
      mixed_pull C (resLocalHom (U := Z) q h h') e =
        mixed_pull C (resLocalHom (U := Z) q h h') d) : e = d := by
  let := Z.instAlgebraH
  obtain ⟨I, cI, aI, hI, eI, s, r, eq⟩ := mixed_isoPoints e d
  have hsr : s = r := by
    refine RankOneSpectrum.section_ext_rankOne (S := Z.test) ht h h' s r fun q ↦ ?_
    let := q.residueMap.toAlgebra
    let f := resLocalHom (U := Z) q h h'
    apply (eq q.CompletedResidueField).mpr
    intro x
    apply (mixed_coverBaseChange C.Y.cover f.toHom).injective
    refine (mixed_coverBaseChange_one C.Y.cover f.toHom (e x)).trans
      (Eq.trans ?_ (mixed_coverBaseChange_one C.Y.cover f.toHom (d x)).symm)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b a =>
      exact (mixed_tmul C f e b a).trans
        ((AlgEquiv.congr_fun (he q) _).trans (mixed_tmul C f d b a).symm)
  refine AlgEquiv.ext fun x ↦ ?_
  have hh := congrArg (Algebra.TensorProduct.lid Z.test.carrier _) ((eq Z.test.carrier).mp
    (by rw [hsr]; exact fun _ ↦ rfl) x)
  simpa only [Algebra.TensorProduct.lid_tmul, one_smul] using hh

private theorem mapLog (f : LocalTestOverX.Hom W Z) :
    f.hom.toRingHom (evalIdealLog W (W.pt.coord 1)) = evalIdealLog Z (Z.pt.coord 1) := by
  have he : f.hom.toRingHom (W.pt.coord 1) = Z.pt.coord 1 :=
    congrArg (fun p ↦ p.coord 1) f.map_pt
  rw [evalIdealLog_map f _ (W.pt.isTopologicallyNilpotent 1), he]

private theorem resGood (hu : mixed_chart T U) (ht : Huber.IsPseudoUniformizer t)
    (h : 0 < ρ) (h' : ρ < 1) (e)
    (he : ∀ x : RankOneSpectrum U.test t ρ,
      let X := resLocal (U := U) x h h'
      ∀ hx : IsUnit (evalIdealLog X (X.pt.coord 1)),
      mixed_pull C (resLocalHom (U := U) x h h') e =
        invertibleLogIsoOnLocalTest M v.w v.p v.prime v.above C.Y C.P C.e X hx) :
    mixed_good C U e := by
  intro Z f hz
  refine resExt C (Z := Z) (ht.map f.hom.continuous_toRingHom) h h' _ _ fun q ↦ ?_
  obtain ⟨x, k, _⟩ := resFactor f q h h'
  let X := resLocal (U := U) x h h'
  let Q := resLocal (U := Z) q h h'
  let j := resLocalHom (U := Z) q h h'
  let i := resLocalHom (U := U) x h h'
  have hn : Nontrivial Q.test.carrier := inferInstanceAs (Nontrivial q.CompletedResidueField)
  have hq : IsUnit (evalIdealLog Q (Q.pt.coord 1)) :=
    (mapLog j) ▸ hz.map j.hom.toRingHom
  have hx : IsUnit (evalIdealLog X (X.pt.coord 1)) := by
    have hf : IsField X.test.carrier := Field.toIsField x.CompletedResidueField
    let := hf.toField
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hq.ne_zero ?_
    rw [← mapLog k, h0, map_zero]
  rw [mixed_comp, mixed_hom (Q := Q) hu (mixed_join f j) (mixed_join i k),
    ← mixed_comp, he x hx, pullLog C k hx hq hn, pullLog C j hz hq hn]

-- The isomorphism scheme over a mixed chart, before any scalar extension.
private structure ChartRep (U : LocalTestOverX M v.w) where
  alg : CommAlgCat.FiniteEtale.{u} U.test.carrier
  classify : ∀ (S : Type u) [CommRing S] [Algebra U.test.carrier S],
    letI := U.instAlgebraH
    (alg.obj →ₐ[U.test.carrier] S) ≃
      ((S ⊗[U.test.carrier] (U.test.carrier ⊗[H] C.P.V.unop.obj)) ≃ₐ[S]
        (S ⊗[U.test.carrier] (C.Y.cover.alg U.toTestOverX).obj))
  natural : ∀ {S V : Type u} [CommRing S] [CommRing V]
    [Algebra U.test.carrier S] [Algebra U.test.carrier V]
    (φ : S →ₐ[U.test.carrier] V) (x : alg.obj →ₐ[U.test.carrier] S) (s : C.P.V.unop.obj),
    letI := U.instAlgebraH
    Algebra.TensorProduct.map φ (AlgHom.id _ (C.Y.cover.alg U.toTestOverX).obj)
        (classify S x (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[H] s))) =
      classify V (φ.comp x) (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[H] s))

private theorem chartRep_exists (U : LocalTestOverX M v.w) : Nonempty (ChartRep C U) := by
  let := U.instAlgebraH
  obtain ⟨I, cI, aI, hI, eI, rep, nat⟩ := finiteEtale_isom_representable
    (R := U.test.carrier) (U.test.carrier ⊗[H] C.P.V.unop.obj) (C.Y.cover.alg U.toTestOverX).obj
  exact ⟨⟨CommAlgCat.FiniteEtale.of U.test.carrier I, rep, fun φ x s ↦ nat φ x (1 ⊗ₜ[H] s)⟩⟩

private def chartDecode (J : ChartRep C U) (f : LocalTestOverX.Hom U Z) :
    letI := Z.instAlgebraH
    letI := f.hom.toRingHom.toAlgebra
    (J.alg.obj →ₐ[U.test.carrier] Z.test.carrier) ≃
      ((Z.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[Z.test.carrier] (C.Y.cover.alg Z.toTestOverX).obj) := by
  let := U.instAlgebraH
  let := Z.instAlgebraH
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower H U.test.carrier Z.test.carrier :=
    IsScalarTower.of_algebraMap_eq fun b ↦
      (RingHom.congr_fun f.comm_toK (algebraMap H (v.w.adicCompletion H) b)).symm
  exact (J.classify Z.test.carrier).trans (AlgEquiv.equivCongr
    (Algebra.TensorProduct.cancelBaseChange H U.test.carrier Z.test.carrier
      Z.test.carrier C.P.V.unop.obj) (mixed_coverBaseChange C.Y.cover f.toHom))

private def chartGlobal (J : ChartRep C U) (s : J.alg.obj →ₐ[U.test.carrier] U.test.carrier) :
    letI := U.instAlgebraH
    (U.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U.toTestOverX).obj := by
  let := U.instAlgebraH
  exact ((Algebra.TensorProduct.lid U.test.carrier _).symm.trans
    (J.classify U.test.carrier s)).trans (Algebra.TensorProduct.lid U.test.carrier _)

private theorem chartGlobal_tensor (J : ChartRep C U) (s : J.alg.obj →ₐ[U.test.carrier] U.test.carrier)
    (S : Type u) [CommRing S] [Algebra U.test.carrier S] (r : C.P.V.unop.obj) :
    letI := U.instAlgebraH
    J.classify S ((Algebra.ofId U.test.carrier S).comp s)
      (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[H] r)) =
      (1 : S) ⊗ₜ[U.test.carrier] chartGlobal C J s (1 ⊗ₜ[H] r) := by
  let := U.instAlgebraH
  rw [← J.natural]
  let e := Algebra.TensorProduct.lid U.test.carrier (C.Y.cover.alg U.toTestOverX).obj
  have he : J.classify U.test.carrier s (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[H] r)) =
      (1 : U.test.carrier) ⊗ₜ[U.test.carrier] chartGlobal C J s (1 ⊗ₜ[H] r) :=
    (e.symm_apply_apply _).symm
  rw [he, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

private theorem chartGlobal_pull (J : ChartRep C U) (s : J.alg.obj →ₐ[U.test.carrier] U.test.carrier)
    (f : LocalTestOverX.Hom U Z) :
    letI := f.hom.toRingHom.toAlgebra
    mixed_pull C f (chartGlobal C J s) =
      chartDecode C J f ((Algebra.ofId U.test.carrier Z.test.carrier).comp s) := by
  let := U.instAlgebraH
  let := Z.instAlgebraH
  let := f.hom.toRingHom.toAlgebra
  refine mixed_scalarExtension_ext fun r ↦ ?_
  rw [mixed_one]
  exact (mixed_coverBaseChange_one C.Y.cover f.toHom _).symm.trans
    (congrArg (mixed_coverBaseChange C.Y.cover f.toHom)
      (chartGlobal_tensor C J s Z.test.carrier r).symm)

private def logValue (J : ChartRep C U) (f : LocalTestOverX.Hom U W)
    (hw : IsUnit (evalIdealLog W (W.pt.coord 1))) :
    letI := f.hom.toRingHom.toAlgebra
    J.alg.obj →ₐ[U.test.carrier] W.test.carrier :=
  (chartDecode C J f).symm
    (invertibleLogIsoOnLocalTest M v.w v.p v.prime v.above C.Y C.P C.e W hw)

-- The partial section is evaluated only at residue fields with invertible log.
private def logPoint (J : ChartRep C U) (x : RankOneSpectrum U.test t ρ)
    (h : 0 < ρ) (h' : ρ < 1)
    (hx : let X := resLocal (U := U) x h h'; IsUnit (evalIdealLog X (X.pt.coord 1))) :
    letI := x.residueMap.toAlgebra
    J.alg.obj →ₐ[U.test.carrier] x.CompletedResidueField :=
  logValue C J (resLocalHom (U := U) x h h') hx

open Filter Topology

private def logDomain (U : LocalTestOverX M v.w) {t : U.test.carrier}
    (h : 0 < ρ) (h' : ρ < 1) (x : RankOneSpectrum U.test t ρ) : Prop :=
  let X := resLocal (U := U) x h h'
  IsUnit (evalIdealLog X (X.pt.coord 1))

private theorem logDomain_iff (h : 0 < ρ) (h' : ρ < 1) (x : RankOneSpectrum U.test t ρ) :
    logDomain U h h' x ↔ x.seminorm (evalIdealLog U (U.pt.coord 1)) ≠ 0 := by
  let i := resLocalHom (U := U) x h h'
  let X := resLocal (U := U) x h h'
  have hf : IsField X.test.carrier := Field.toIsField x.CompletedResidueField
  let := hf.toField
  have hn (a : U.test.carrier) : IsUnit (i.hom.toRingHom a) ↔ x.seminorm a ≠ 0 := by
    rw [isUnit_iff_ne_zero, ← x.norm_residueMap, norm_ne_zero_iff]
    exact Iff.rfl
  exact (iff_of_eq (congrArg IsUnit (mapLog i).symm)).trans (hn _)

private theorem logDomain_nonempty (hu : mixed_chart T U) (ht : Huber.IsPseudoUniformizer t)
    (h : 0 < ρ) (h' : ρ < 1) : ∃ x : RankOneSpectrum U.test t ρ, logDomain U h h' x := by
  obtain ⟨L, ⟨φ⟩⟩ := hu.2
  have : Nontrivial L.toLocalTestOverX.test.carrier := L.nontrivial
  let a := evalIdealLog U (U.pt.coord 1)
  have ha : a ≠ 0 := fun ha ↦ L.isUnit_log_h.ne_zero
    ((mapLog φ).symm.trans ((congrArg φ.hom.toRingHom ha).trans (map_zero _)))
  obtain ⟨_, hn, _, _, _, _, hz, _⟩ :=
    normalizedSpectralNorm_spec U.test t ht.isUnit ht.isTopologicallyNilpotent ρ h h'
  by_contra he
  apply ha
  apply (hz a).mp
  refine le_antisymm ?_ (hn a)
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨x, rfl⟩
  exact (not_ne_iff.mp fun hne ↦ he ⟨x, (logDomain_iff (U := U) h h' x).mpr hne⟩).le

private def logGraph (J : ChartRep C U) (t : U.test.carrier) (h : 0 < ρ) (h' : ρ < 1) :
    Set (RankOneSpectrumOver U.test t ρ J.alg.obj) :=
  {y | ∃ (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x),
    x.liftPoint (logPoint C J x h h' hx) = y}

private theorem logGraph_fibre (J : ChartRep C U) (h : 0 < ρ) (h' : ρ < 1)
    (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x)
    (y : RankOneSpectrumOver U.test t ρ J.alg.obj) (hy : Torsion.overPoint y x) :
    x.liftPoint (logPoint C J x h h' hx) = y ↔ y ∈ logGraph C J t h h' := by
  refine ⟨fun he ↦ ⟨x, hx, he⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  have he := Torsion.over_lift z (logPoint C J z h h' hz)
  have : z = x := RankOneSpectrum.ext (MulRingSeminorm.ext fun a ↦ (he a).symm.trans (hy a))
  subst z
  rfl

private def testMap (f : LocalTestOverX.Hom U W) (g : LocalTestOverX.Hom W Z) :
    letI := f.hom.toRingHom.toAlgebra
    letI := (mixed_join f g).hom.toRingHom.toAlgebra
    W.test.carrier →ₐ[U.test.carrier] Z.test.carrier :=
  letI := f.hom.toRingHom.toAlgebra
  letI := (mixed_join f g).hom.toRingHom.toAlgebra
  { g.hom.toRingHom with commutes' := fun _ ↦ rfl }

private theorem decode_comp (J : ChartRep C U)
    (f : LocalTestOverX.Hom U W) (g : LocalTestOverX.Hom W Z)
    (a : letI := f.hom.toRingHom.toAlgebra; J.alg.obj →ₐ[U.test.carrier] W.test.carrier) :
    letI := W.instAlgebraH
    letI := Z.instAlgebraH
    letI := f.hom.toRingHom.toAlgebra
    letI := (mixed_join f g).hom.toRingHom.toAlgebra
    mixed_pull C g (chartDecode C J f a) =
      chartDecode C J (mixed_join f g) ((testMap f g).comp a) := by
  let := U.instAlgebraH
  let := W.instAlgebraH
  let := Z.instAlgebraH
  let := f.hom.toRingHom.toAlgebra
  let := (mixed_join f g).hom.toRingHom.toAlgebra
  refine mixed_scalarExtension_ext fun r ↦ ?_
  rw [mixed_one]
  suffices ∀ b : W.test.carrier ⊗[U.test.carrier] (C.Y.cover.alg U.toTestOverX).obj,
      C.Y.cover.pullbackMap g.toHom (mixed_coverBaseChange C.Y.cover f.toHom b) =
        mixed_coverBaseChange C.Y.cover (mixed_join f g).toHom
          (Algebra.TensorProduct.map (testMap f g) (AlgHom.id _ _) b) by
    have h := this (J.classify W.test.carrier a (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[H] r)))
    rw [J.natural] at h
    exact h
  intro b
  induction b using TensorProduct.inductionOn with
  | tmul b e =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, mixed_coverBaseChange_tmul,
      mixed_coverBaseChange_tmul, map_mul, mixed_cover_scalar_apply]
    exact congrArg (fun z ↦ algebraMap _ _ (g.hom.toRingHom b) * z)
      (mixed_cover_comp_apply C.Y.cover f.toHom g.toHom e).symm
  | add b d hb hd => simp only [map_add, hb, hd]

private theorem logValue_map (J : ChartRep C U) (f : LocalTestOverX.Hom U W)
    (g : LocalTestOverX.Hom W Z)
    (hw : IsUnit (evalIdealLog W (W.pt.coord 1)))
    (hz : IsUnit (evalIdealLog Z (Z.pt.coord 1))) (hn : Nontrivial Z.test.carrier) (b : J.alg.obj) :
    g.hom.toRingHom (logValue C J f hw b) = logValue C J (mixed_join f g) hz b := by
  let := f.hom.toRingHom.toAlgebra
  let := (mixed_join f g).hom.toRingHom.toAlgebra
  suffices (testMap f g).comp (logValue C J f hw) = logValue C J (mixed_join f g) hz by
    exact DFunLike.congr_fun this b
  apply (chartDecode C J (mixed_join f g)).injective
  rw [← decode_comp, logValue, logValue, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact pullLog C g hw hz hn

private theorem logValue_res (hu : mixed_chart T U) (J : ChartRep C U)
    (f : LocalTestOverX.Hom U W) (hw : IsUnit (evalIdealLog W (W.pt.coord 1)))
    (h : 0 < ρ) (h' : ρ < 1) (q : RankOneSpectrum W.test (f.hom.toRingHom t) ρ) :
    ∃ (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x)
      (k : x.CompletedResidueField →+* q.CompletedResidueField), Isometry k ∧
      (∀ a, k (x.residueMap a) = q.residueMap (f.hom.toRingHom a)) ∧
      ∀ b : J.alg.obj, k (logPoint C J x h h' hx b) = q.residueMap (logValue C J f hw b) := by
  obtain ⟨x, m, k, hm, hk, he⟩ := resFactor f q h h'
  let X := resLocal (U := U) x h h'
  let Q := resLocal (U := W) q h h'
  let i := resLocalHom (U := U) x h h'
  let j := resLocalHom (U := W) q h h'
  have hn : Nontrivial Q.test.carrier := inferInstanceAs (Nontrivial q.CompletedResidueField)
  have hq : IsUnit (evalIdealLog Q (Q.pt.coord 1)) :=
    (mapLog j) ▸ hw.map j.hom.toRingHom
  have hx : IsUnit (evalIdealLog X (X.pt.coord 1)) := by
    have hf : IsField X.test.carrier := Field.toIsField x.CompletedResidueField
    let := hf.toField
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hq.ne_zero ?_
    rw [← mapLog m, h0, map_zero]
  refine ⟨x, hx, k, hk, he, fun b ↦ ?_⟩
  have h1 := logValue_map C J i m hx hq hn b
  rw [hm, mixed_hom (Q := Q) hu (mixed_join i m) (mixed_join f j)] at h1
  exact h1.trans (logValue_map C J f j hw hq hn b).symm

private theorem logGraph_image (hu : mixed_chart T U) (J : ChartRep C U)
    (f : LocalTestOverX.Hom U W) (hw : IsUnit (evalIdealLog W (W.pt.coord 1)))
    (h : 0 < ρ) (h' : ρ < 1) (q : RankOneSpectrum W.test (f.hom.toRingHom t) ρ) :
    ∃ y ∈ logGraph C J t h h',
      (∀ b, y.seminorm b = q.seminorm (logValue C J f hw b)) ∧
      ∀ a, y.seminorm (algebraMap U.test.carrier J.alg.obj a) =
        q.seminorm (f.hom.toRingHom a) := by
  obtain ⟨x, hx, k, hk, he, hm⟩ := logValue_res C hu J f hw h h' q
  let s := logPoint C J x h h' hx
  refine ⟨x.liftPoint s, ⟨x, hx, rfl⟩, fun b ↦ ?_, fun a ↦ ?_⟩
  · rw [x.liftPoint_seminorm, ← hk.norm_map_of_map_zero (map_zero k), hm, q.norm_residueMap]
  · rw [over_lift x s a, ← x.norm_residueMap, ← hk.norm_map_of_map_zero (map_zero k),
      he, q.norm_residueMap]

-- The residue-field sections come from a single test on each closed
-- subdomain with a positive lower bound for the absolute value of the log.
private theorem logGraph_closed (hu : mixed_chart T U) (J : ChartRep C U)
    (ht : Huber.IsPseudoUniformizer t) (h : 0 < ρ) (h' : ρ < 1) (δ : ℝ) (hδ : 0 < δ) :
    IsClosed {y | y ∈ logGraph C J t h h' ∧
      δ ≤ y.seminorm (algebraMap U.test.carrier J.alg.obj (evalIdealLog U (U.pt.coord 1)))} := by
  let a := evalIdealLog U (U.pt.coord 1)
  obtain ⟨A, f, ha, hf⟩ := bounded_product ht h h' a hδ
  let W := changeTest U f (U.pt.map f)
  let i : LocalTestOverX.Hom U W := ⟨⟨f, rfl⟩, rfl⟩
  have hw : IsUnit (evalIdealLog W (W.pt.coord 1)) := (mapLog i) ▸ ha
  let X := RankOneSpectrum W.test (i.hom.toRingHom t) ρ
  have : CompactSpace X := RankOneSpectrum.compactSpace_rankOneSpectrum
    (ht.map f.continuous_toRingHom) h h'
  let Y := RankOneSpectrumOver U.test t ρ J.alg.obj
  have : T2Space Y := by
    let i : Y → J.alg.obj → ℝ := fun y b ↦ y.seminorm b
    have hi : Topology.IsInducing i := ⟨rfl⟩
    have hinj : Function.Injective i := fun _ _ e ↦ RankOneSpectrumOver.ext (DFunLike.coe_injective e)
    exact (⟨hi, hinj⟩ : Topology.IsEmbedding i).t2Space
  choose π hπ hv hb using logGraph_image C hu J i hw (t := t) h h'
  have hc : Continuous π := by
    refine continuous_induced_rng.mpr (continuous_pi fun b ↦ ?_)
    exact ((continuous_apply (logValue C J i hw b)).comp continuous_induced_dom).congr
      fun q ↦ (hv q b).symm
  let b := algebraMap U.test.carrier J.alg.obj a
  have hY : Continuous (fun y : Y ↦ y.seminorm b) := (continuous_apply b).comp continuous_induced_dom
  suffices {y | y ∈ logGraph C J t h h' ∧ δ ≤ y.seminorm b} =
      Set.range π ∩ {y | δ ≤ y.seminorm b} by
    rw [this]
    exact (isCompact_range hc).isClosed.inter (isClosed_le continuous_const hY)
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hle⟩
    have hxa := over_lift x (logPoint C J x h h' hx) a
    obtain ⟨q, hq⟩ := hf x (hle.trans_eq hxa)
    have ho : overPoint (π q) x := fun z ↦ (hb q z).trans (hq z)
    exact ⟨⟨q, ((logGraph_fibre C J h h' x hx _ ho).mpr (hπ q)).symm⟩, hle⟩
  · rintro ⟨⟨q, rfl⟩, hle⟩
    exact ⟨hπ q, hle⟩

-- A logarithm zero has algebraic division coordinates. Under a Gauss
-- motion each of them must therefore be unchanged. Naturality of the
-- tower evaluation then forces the radius to be zero.
private theorem mixed_avoids (hu : mixed_chart T U) (J : ChartRep C U)
    (h : 0 < ρ) (h' : ρ < 1) :
    Avoids U.test (mixed_coords hu) ρ J.alg.obj (evalIdealLog U (U.pt.coord 1)) := by
  intro K _ _ _ f g y x hf hg m hr hz
  let ι := algebraMap U.test.carrier J.alg.obj
  let D := mixed_coords hu
  have hc := cont_base (D := D) hf
  have ht : ‖f (ι (D.t 0))‖ = ‖g (D.t 0)‖ :=
    ((hf _).trans y.normalized).trans ((hg _).trans x.normalized).symm
  have hg' (a) (ha : a ∈ U.test.plus) : ‖g a‖ ≤ 1 := (hg _).trans_le (x.le_one_on_plus a ha)
  have hn : ‖g (D.t 0)‖ = ρ := (hg _).trans x.normalized
  let A := normedFieldTest K (g (D.t 0)) (hn.trans_lt h')
    (norm_pos_iff.mp (h.trans_eq hn.symm)) (g.comp U.test.algebraMapB)
    (fun b ↦ hg' _ (U.test.map_mem_plus b))
  let i : U.test ⟶ A := ⟨g, m.cont, hg', rfl⟩
  have hbase : g.comp U.toK = (f.comp ι).comp U.toK := RingHom.ext m.base
  let j : U.test ⟶ A :=
    { toRingHom := f.comp ι
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ (hf _).trans_le (y.le_one_on_plus a ha)
      commutes := by
        show (f.comp ι).comp U.test.algebraMapB = g.comp U.test.algebraMapB
        rw [← U.toK_comp_algebraMapB, ← RingHom.comp_assoc, ← hbase, RingHom.comp_assoc] }
  let W := changeTest U i (U.pt.map i)
  let p : LocalTestOverX.Hom U W := ⟨⟨i, rfl⟩, rfl⟩
  have hzero : evalIdealLog W (W.pt.coord 1) = 0 := (mapLog p).symm.trans hz
  have hp : U.pt.map j = W.pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ ?_)
    exact (m.integral hc ht (U.pt.coord n)
      (log_zero_algebraic v W (Field.toIsField K) hzero n)).symm
  let q : LocalTestOverX.Hom U W := ⟨⟨j, hp⟩, hbase.symm⟩
  have he : g (D.t 0) = f (ι (D.t 0)) := (mixed_root T p 0).trans (mixed_root T q 0).symm
  exact (norm_pos_iff.mp hr) (sub_eq_zero.mpr he)

-- Multiplication of the zeroth root by a unit of the plus ring preserves
-- both rational inequalities of the band.
private theorem mixed_change_factors {W Z : IntegralLocalTest M v.w}
    {l r : ℚ} {hl : 0 < l} {hlr : l < r} (i : W.test ⟶ Z.test)
    (hp : i.toRingHom (W.toV v.π) = Z.toV v.π)
    {u z : Z.test.carrier} (hu : u ∈ Z.test.plus) (hz : z ∈ Z.test.plus)
    (h₁ : i.toRingHom (T.root W 0) = T.root Z 0 * u)
    (h₂ : T.root Z 0 = i.toRingHom (T.root W 0) * z)
    (hf : Factors T W (.mixed l r hl hlr)) : Factors T Z (.mixed l r hl hlr) := by
  obtain ⟨hπ, ⟨a, ha, h⟩, ⟨b, hb, h'⟩⟩ := hf
  refine ⟨hp ▸ hπ.map i.toRingHom, ⟨u ^ l.num.toNat * i.toRingHom a,
    Z.test.plus.mul_mem (Z.test.plus.pow_mem hu _) (i.map_mem_plus _ ha), ?_⟩,
    ⟨i.toRingHom b * z ^ r.num.toNat,
      Z.test.plus.mul_mem (i.map_mem_plus _ hb) (Z.test.plus.pow_mem hz _), ?_⟩⟩
  · rw [← hp, ← map_pow, h, map_mul, map_pow, h₁, mul_pow, mul_assoc]
  · rw [h₂, mul_pow, ← map_pow, h', map_mul, map_pow, hp, mul_assoc]

-- Realize the new tower by a second map out of the same chart.
private theorem mixed_lift (hu : mixed_chart T U) {A : UniformTateTest (𝓞 H)}
    (i : U.test ⟶ A) (b : ℕ → A.carrier)
    (hb : ∀ n, b (n + 1) ^ v.p = b n) (hb₀ : IsUnit (b 0)) (ht : IsTopologicallyNilpotent (b 0))
    {u z : A.carrier} (h₁ : u ∈ A.plus) (h₂ : z ∈ A.plus)
    (he : i.toRingHom (T.root U.integral 0) = b 0 * u)
    (he' : b 0 = i.toRingHom (T.root U.integral 0) * z) :
    ∃ j : U.test ⟶ A, (∀ n, j.toRingHom (T.root U.integral n) = b n) ∧
      ∀ c, j.toRingHom (U.toK c) = i.toRingHom (U.toK c) := by
  have hn (n) : IsTopologicallyNilpotent (b n) := by
    induction n with
    | zero => exact ht
    | succ n ih => exact (isTopologicallyNilpotent_pow_iff v.prime.ne_zero).mp (hb n ▸ ih)
  let φ := i.toRingHom.comp U.integral.toV
  have hc : φ.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = A.algebraMapB := by
    exact RingHom.ext fun z ↦ (congrArg i.toRingHom (RingHom.congr_fun U.integral.commutes z)).trans
      (RingHom.congr_fun i.commutes z)
  obtain ⟨pt, hpt⟩ := lift_test_roots T A φ
    (i.continuous_toRingHom.comp U.integral.continuous_toV)
    (fun a ↦ i.map_mem_plus _ (U.integral.map_plus a)) hc b hb₀ hn hb
  let W := changeTest U i pt
  have ht' (n) : T.root W.integral n = b n := hpt n
  obtain ⟨n, hn', A', x, hx⟩ := hu.1
  have hf : Factors T U.integral (mixed_band n hn') := by rw [hx]; exact chart_factors x
  have hf' : Factors T W.integral (mixed_band n hn') := by
    refine mixed_change_factors (T := T) (W := U.integral) (Z := W.integral)
      i rfl h₁ h₂ ?_ ?_ hf
    · exact he.trans (congrArg (· * u) (ht' 0).symm)
    · exact (ht' 0).trans he'
  obtain ⟨j⟩ := mixed_factor x hx hf'
  exact ⟨j.hom, fun m ↦ (mixed_root T j m).trans (ht' m), RingHom.congr_fun j.comm_toK⟩

-- Normalize the displaced tower by the same zeroth norm as the original point.
private theorem mixed_movable (hu : mixed_chart T U) (J : ChartRep C U)
    (h : 0 < ρ) (h' : ρ < 1) : Movable U.test (mixed_coords hu) ρ J.alg.obj := by
  intro y r hr hr'
  let D := mixed_coords hu
  let ι := algebraMap U.test.carrier J.alg.obj
  have hn (n : ℕ) : y.seminorm n ≤ 1 := by
    rw [← map_natCast ι]
    exact y.le_one_on_plus _ (natCast_mem U.test.plus n)
  have hy : y.seminorm (ι (D.t 0)) = ρ := y.normalized
  obtain ⟨K, _, _, _, f, b, hf, hb, h₀, hd, hg⟩ :=
    gaussTower y.seminorm hn D.pos (fun n ↦ ι (D.t n)) (fun n ↦ by rw [← map_pow, D.step])
      (h.trans_eq hy.symm) (hy.trans_lt h') r hr.le (hr'.le.trans_eq hy.symm)
  let a := f (ι (D.t 0))
  have ha : ‖a‖ = ρ := (hf _).trans hy
  have he : ‖b 0‖ = ρ := h₀.trans hy
  have ha' : 0 < ‖a‖ := h.trans_eq ha.symm
  have he' : 0 < ‖b 0‖ := h.trans_eq he.symm
  let e := f.comp ι
  have hep (a) (ha : a ∈ U.test.plus) : ‖e a‖ ≤ 1 :=
    (hf _).trans_le (y.le_one_on_plus a ha)
  let A := normedFieldTest K (b 0) (he.trans_lt h') (norm_pos_iff.mp he')
    (e.comp U.test.algebraMapB) (fun b ↦ hep _ (U.test.map_mem_plus b))
  let i : U.test ⟶ A := ⟨e, cont_base (K := K) (D := D) hf, hep, rfl⟩
  obtain ⟨j, hj, hc⟩ := mixed_lift hu i b hb (norm_pos_iff.mp he').isUnit
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (he.trans_lt h')) (u := a / b 0) (z := b 0 / a)
    (quotient_norm_le_one he' (ha.trans he.symm).le)
    (quotient_norm_le_one ha' (he.trans ha.symm).le)
    (mul_div_cancel₀ a (norm_pos_iff.mp he')).symm (mul_div_cancel₀ (b 0) (norm_pos_iff.mp ha')).symm
  let g : U.test.carrier →+* K := j.toRingHom
  have hgt (n) : g (D.t n) = b n := hj n
  let s : MulRingSeminorm U.test.carrier :=
    { toFun := fun z ↦ ‖g z‖
      map_zero' := by rw [map_zero, norm_zero]
      map_one' := by rw [map_one, norm_one]
      add_le' := fun a b ↦ by rw [map_add]; exact norm_add_le _ _
      neg' := fun a ↦ by rw [map_neg, norm_neg]
      map_mul' := fun a b ↦ by rw [map_mul, norm_mul] }
  have cg : Continuous g := j.continuous_toRingHom
  let x : RankOneSpectrum U.test (D.t 0) ρ :=
    ⟨s, continuous_norm.comp cg, j.map_mem_plus, (congrArg (fun z : K ↦ ‖z‖) (hgt 0)).trans he⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, f, g, x, hf, fun _ ↦ rfl,
    ⟨hc, cg, fun n ↦ ?_⟩, ?_⟩
  · rw [hgt]
    exact hg n
  · rw [hgt]
    exact hd

-- Extend the partial section on this chart, then read back the
-- isomorphism using the representing finite étale algebra.
private theorem mixed_extend (hu : mixed_chart T U) (J : ChartRep C U)
    (h : 0 < ρ) (h' : ρ < 1) : ∃ e, mixed_good C U e := by
  let D := mixed_coords hu
  let t := D.t 0
  have ht : Huber.IsPseudoUniformizer t := T.punctured U.integral
  let a := evalIdealLog U (U.pt.coord 1)
  have hg : PartialGraph U.test D ρ J.alg.obj a (logGraph C J t h h') := by
    refine ⟨logGraph_closed C hu J ht h h', fun x hx ↦ ?_⟩
    have hx' := (logDomain_iff (U := U) h h' x).mpr hx
    exact ⟨logPoint C J x h h' hx', logGraph_fibre C J h h' x hx'⟩
  obtain ⟨V, hV, he⟩ := extend_graph ht h h' hg (mixed_movable C hu J h h')
    (mixed_avoids C hu J h h')
  have : IsDomain U.test.carrier := by
    obtain ⟨n, hn, A, x, hx⟩ := hu.1
    suffices IsDomain U.integral.test.carrier from this
    rw [hx]
    exact A.domain
  have hv (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x)
      (y : RankOneSpectrumOver U.test t ρ J.alg.obj) (hy : overPoint y x) :
      x.liftPoint (logPoint C J x h h' hx) = y ↔ y ∈ V :=
    (logGraph_fibre C J h h' x hx y hy).trans
      (he y (fun h0 ↦ (logDomain_iff (U := U) h h' x).mp hx ((hy _).symm.trans h0))).symm
  obtain ⟨s, hs⟩ := partial_section ht h h' (logDomain U h h')
    (logDomain_nonempty hu ht h h') (fun x hx ↦ logPoint C J x h h' hx) _ hV hv
  refine ⟨chartGlobal C J s, resGood C hu ht h h' _ ?_⟩
  intro x X hx
  let f := resLocalHom (U := U) x h h'
  let := f.hom.toRingHom.toAlgebra
  refine (chartGlobal_pull C J s f).trans ?_
  apply (chartDecode C J f).eq_symm_apply.mp
  exact AlgHom.ext (hs x hx)

end MixedGluing

/-- Paper: Complete Lemma IV.1.4.2.1 (iv:tors), p. 386. The isomorphism
constructed by successive multiples in IV.1.3.2 extends uniquely over the
entire mixed-characteristic puncture at w. -/
theorem existsUnique_mixedIso : ∃! f, C.ExtendsLog v f := by
  obtain ⟨T⟩ := towerParameter_nonempty v M
  apply mixed_reduce C (T := T)
  intro U hu
  obtain ⟨J⟩ := chartRep_exists C U
  exact mixed_extend C hu J (ρ := 1/2) (by norm_num) (by norm_num)

/-- The unique extension of the fixed specialization isomorphism. -/
@[expose] def mixedIso : C.MixedFamily v := (C.existsUnique_mixedIso v).exists.choose

theorem mixedIso_spec : C.ExtendsLog v (C.mixedIso v) :=
  (C.existsUnique_mixedIso v).exists.choose_spec

/-- Paper: Complete Lemma IV.1.4.2.1, p. 386. On nonempty invertible-log tests
the extension is literally the isomorphism of IV.1.3.2. -/
theorem mixedIso_on_log (W : InvertibleLogTest M v.w) :
    C.mixedIso v W.toLocalTestOverX =
      invertibleLogIso M v.w v.p v.prime v.above C.Y C.P C.e W :=
  ((C.mixedIso_spec v).agreement _ W.isUnit_log_h).trans
    (invertibleLogIsoOnLocalTest_eq M v.w v.p v.prime v.above C.Y C.P C.e W)

section MixedEquivariance

private def coefficientAction (a : Fˣ) : C.P.V.unop.obj ≃ₐ[H] C.P.V.unop.obj :=
  let E := C.P.V.unop
  let i := (C.P.ρAut a).asIso.unop
  { i.hom.hom.hom with
    invFun := i.inv.hom.hom
    left_inv := fun x ↦ congrArg (fun f : E ⟶ E ↦ f.hom x) i.hom_inv_id
    right_inv := fun x ↦ congrArg (fun f : E ⟶ E ↦ f.hom x) i.inv_hom_id }

private def translatedLocalHom (a : Fˣ) {W Z : LocalTestOverX M v.w}
    (φ : LocalTestOverX.Hom W Z) : LocalTestOverX.Hom (W.scalarAct a) (Z.scalarAct a) :=
  ⟨scalarEndoMap M a φ.toHom, φ.comm_toK⟩

private def tensorCoefficientTwist {K R E : Type*} [CommRing K] [CommRing R] [CommRing E]
    [Algebra K R] [Algebra K E] (e : E ≃ₐ[K] E) : R ⊗[K] E ≃ₐ[R] R ⊗[K] E :=
  Algebra.TensorProduct.congr (AlgEquiv.refl (R := R)) e

private theorem algEquiv_ext_tmul {K R E S : Type*}
    [CommRing K] [CommRing R] [CommRing E] [CommRing S]
    [Algebra K R] [Algebra K E] [Algebra R S] {f g : R ⊗[K] E ≃ₐ[R] S}
    (h : ∀ b r, f (b ⊗ₜ[K] r) = g (b ⊗ₜ[K] r)) : f = g := by
  apply AlgEquiv.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b r => exact h b r
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The scalar action on the test is compensated by the inverse action on coefficients. -/
private def translatedMixedIso (a : Fˣ) : C.MixedFamily v := fun W ↦ by
  let : Algebra H W.test.carrier := W.instAlgebraH
  let : Algebra W.test.carrier (C.Y.cover.alg (W.scalarAct a).toTestOverX).obj :=
    inferInstanceAs (Algebra (W.scalarAct a).test.carrier
      (C.Y.cover.alg (W.scalarAct a).toTestOverX).obj)
  let θ : (W.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[W.test.carrier]
      (C.Y.cover.alg (W.scalarAct a).toTestOverX).obj := C.mixedIso v (W.scalarAct a)
  exact ((tensorCoefficientTwist (R := W.test.carrier) (C.coefficientAction a).symm).trans θ).trans
    (C.Y.act a W.toTestOverX)

private theorem translatedMixedIso_tmul (a : Fˣ) (W : LocalTestOverX M v.w)
    (b : W.test.carrier) (r : C.P.V.unop.obj) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    letI : Algebra H (W.scalarAct a).test.carrier := (W.scalarAct a).instAlgebraH
    C.translatedMixedIso v a W (b ⊗ₜ[H] r) =
      C.Y.act a W.toTestOverX
        (C.mixedIso v (W.scalarAct a) (b ⊗ₜ[H] (C.coefficientAction a).symm r)) := rfl

private theorem translatedMixedIso_extends (a : Fˣ) : C.ExtendsLog v (C.translatedMixedIso v a) := by
  constructor
  · intro W Z φ b r
    let : Algebra H W.test.carrier := W.instAlgebraH
    let : Algebra H Z.test.carrier := Z.instAlgebraH
    let : Algebra H (W.scalarAct a).test.carrier := (W.scalarAct a).instAlgebraH
    refine (C.Y.act_natural a φ.toHom
      (C.mixedIso v (W.scalarAct a) (b ⊗ₜ[H] (C.coefficientAction a).symm r))).symm.trans ?_
    exact congrArg (C.Y.act a Z.toTestOverX)
      ((C.mixedIso_spec v).natural (translatedLocalHom v a φ) b ((C.coefficientAction a).symm r))
  · intro W hlog
    let : Algebra H W.test.carrier := W.instAlgebraH
    by_cases hW : Nontrivial W.test.carrier
    · let U : InvertibleLogTest M v.w := ⟨W, hW, hlog⟩
      let : Algebra H (U.scalarAct a).test.carrier := (U.scalarAct a).instAlgebraH
      refine Eq.trans ?_ (invertibleLogIsoOnLocalTest_eq M v.w v.p v.prime v.above
        C.Y C.P C.e U).symm
      apply algEquiv_ext_tmul
      intro b r
      have he := invertibleLogIso_equivariant M v.w v.p v.prime v.above
        C.Y C.P C.e U a b ((C.coefficientAction a).symm r)
      have hr : ((C.P.ρ a).asHom.unop).hom.hom ((C.coefficientAction a).symm r) = r :=
        (C.coefficientAction a).apply_symm_apply r
      rw [hr] at he
      exact (congrArg (C.Y.act a W.toTestOverX) (AlgEquiv.congr_fun
        (C.mixedIso_on_log v (U.scalarAct a))
        ((b : (U.scalarAct a).test.carrier) ⊗ₜ[H] (C.coefficientAction a).symm r))).trans he
    · have : Subsingleton W.test.carrier := not_nontrivial_iff_subsingleton.mp hW
      have : Subsingleton (C.Y.cover.alg W.toTestOverX).obj := Algebra.subsingleton W.test.carrier _
      exact AlgEquiv.ext fun _ ↦ Subsingleton.elim _ _

end MixedEquivariance

/-- Paper: Complete IV.1.4.2, p. 387. By uniqueness the extended mixed
identification commutes with the action of every scalar in D. -/
theorem mixedIso_equivariant (W : LocalTestOverX M v.w) (a : Fˣ)
    (b : W.test.carrier) (r : C.P.V.unop.obj) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    letI : Algebra H (W.scalarAct a).test.carrier := (W.scalarAct a).instAlgebraH
    C.Y.act a W.toTestOverX (C.mixedIso v (W.scalarAct a) (b ⊗ₜ[H] r)) =
      C.mixedIso v W (b ⊗ₜ[H] ((C.P.ρ a).asHom.unop).hom.hom r) := by
  let : Algebra H W.test.carrier := W.instAlgebraH
  have hu := (C.existsUnique_mixedIso v).unique
    (C.translatedMixedIso_extends v a) (C.mixedIso_spec v)
  have hr : ((C.P.ρ a).asHom.unop).hom.hom r = C.coefficientAction a r := rfl
  rw [hr]
  calc
    _ = C.translatedMixedIso v a W (b ⊗ₜ[H] C.coefficientAction a r) := by
      rw [C.translatedMixedIso_tmul, AlgEquiv.symm_apply_apply]
    _ = _ := AlgEquiv.congr_fun (congrFun hu W) _

end HorizontalComparison

end Masullo.PartIV.Chapter1
