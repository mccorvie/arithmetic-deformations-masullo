module

public import Masullo.PartIV.Chapter2.OrdinarySupersingular_Periods
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import Masullo.PartIV.Chapter2.OrdinarySupersingular_Gauss_Imports

/-! Gauss norms for the scalar construction of Complete IV.2.9.3, pp. 439–440.
Use the radius convention λρ([t]) = |t♯| and λρ(p) = ρ. The regular
ring and the geometric comparison maps are inputs. For each radius
the series terms tend to zero, and at ρ = |p| the zeroth term dominates
for both sections. We use TauCeti's largest maximizing Witt index.
The choice among tied indices does not affect these two values. -/

noncomputable section
namespace Masullo.PartIV.Shtukas.Annulus

open Filter Topology
open scoped NNReal

section Leading
variable {D E : Type} [CommRing D] [CommRing E]
  (i : D →+* E) (G : Valuation E ℝ≥0)

/-- The quotient x/y has the same initial form as a for the Gauss valuation. -/
private def Leading (a : E) (x y : D) : Prop :=
  G (a * i y - i x) < G (a * i y)

private theorem same_value {a b : E} (h : G (a - b) < G a) : G b = G a := by
  simpa only [sub_sub_cancel] using G.map_sub_eq_of_lt_left h

private theorem leading_ne {a : E} {x y : D} (h : Leading i G a x y) :
    x ≠ 0 ∧ y ≠ 0 := by
  unfold Leading at h
  constructor
  · rintro rfl
    simp at h
  · rintro rfl
    simp at h

private theorem leading_mul {a b : E} {x y u v : D}
    (h : Leading i G a x y) (k : Leading i G b u v) :
    Leading i G (a*b) (x*u) (y*v) := by
  unfold Leading at *
  have ha := bot_le.trans_lt h
  have hb := bot_le.trans_lt k
  rw [map_mul i, map_mul i, mul_mul_mul_comm a b]
  rw [show a * i y * (b * i v) - i x * i u =
    (a * i y - i x) * (b * i v) + i x * (b * i v - i u) by ring]
  refine (G.map_add _ _).trans_lt ?_
  rw [map_mul, map_mul G (i x), map_mul G (a * i y) (b * i v), same_value G h]
  exact max_lt (mul_lt_mul_of_pos_right h hb) (mul_lt_mul_of_pos_left k ha)

private theorem leading_unique (d : D → ℕ)
    (dm : ∀ x y, x ≠ 0 → y ≠ 0 → d (x*y) = d x + d y)
    (ds : ∀ x y, G (i (x-y)) < G (i x) → d y = d x)
    {a : E} {x y u v : D} (h : Leading i G a x y) (k : Leading i G a u v) :
    (d x : ℤ) - d y = (d u : ℤ) - d v := by
  obtain ⟨hx, hy⟩ := leading_ne i G h
  obtain ⟨hu, hv⟩ := leading_ne i G k
  have den {m n : D} (e : Leading i G a m n) : Leading i G 1 n n := by
    unfold Leading at e ⊢
    rw [one_mul, sub_self, map_zero]
    exact pos_of_mul_pos_right (show 0 < G a * G (i n) by rw [← map_mul]; exact bot_le.trans_lt e)
      zero_le
  have hf := leading_mul i G h (den k)
  have hg := leading_mul i G k (den h)
  rw [mul_comm v y] at hg
  unfold Leading at hf hg
  have he := ds (x*v) (u*y) (by
    rw [map_sub, same_value G hf, show i (x*v) - i (u*y) =
      (a * 1 * i (y*v) - i (u*y)) - (a * 1 * i (y*v) - i (x*v)) by ring]
    exact (G.map_sub _ _).trans_lt (max_lt hg hf))
  rw [dm _ _ hu hy, dm _ _ hx hv] at he
  omega

private theorem extend_degree (d : D → ℕ)
    (dm : ∀ x y, x ≠ 0 → y ≠ 0 → d (x*y) = d x + d y)
    (ds : ∀ x y, G (i (x-y)) < G (i x) → d y = d x)
    (dense : ∀ a : E, a ≠ 0 → ∃ x y : D, Leading i G a x y) :
    ∃ index : E → ℤ, (∀ a b, a ≠ 0 → b ≠ 0 → index (a*b) = index a + index b) ∧
      ∀ a x, G (a - i x) < G a → index a = d x := by
  classical
  choose x y h using dense
  let I (a : E) := if ha : a ≠ 0 then (d (x a ha) : ℤ) - d (y a ha) else 0
  have hi (a u v) (ha : Leading i G a u v) : I a = (d u : ℤ) - d v := by
    have hn : a ≠ 0 := by
      rintro rfl
      simp [Leading] at ha
    unfold I
    rw [dite_eq_left hn]
    exact leading_unique i G d dm ds (h a hn) ha
  refine ⟨I, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨hx, hy⟩ := leading_ne i G (h a ha)
    obtain ⟨hu, hv⟩ := leading_ne i G (h b hb)
    rw [hi _ _ _ (leading_mul i G (h a ha) (h b hb)), hi _ _ _ (h a ha), hi _ _ _ (h b hb),
      dm _ _ hx hu, dm _ _ hy hv]
    omega
  · intro a u hu
    have ht : Leading i G a u 1 := by simpa only [Leading, map_one, mul_one]
    have ho := dm 1 1 (leading_ne i G ht).2 (leading_ne i G ht).2
    rw [one_mul] at ho
    rw [hi _ _ _ ht]
    omega

end Leading

variable {p : ℕ} [Fact p.Prime] {P : DeRhamPeriods p}
local notation "O" => 𝓞_ℂ_[p]
local notation "R" => PreTilt 𝓞_ℂ_[p] p
local notation "W" => WittVector p (PreTilt 𝓞_ℂ_[p] p)
local notation "τ" => WittVector.teichmuller p («R» := PreTilt 𝓞_ℂ_[p] p)
local notation "σ" => WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p)
local notation "θ" => RingHom.comp (algebraMap 𝓞_ℂ_[p] ℂ_[p]) (WittVector.fontaineTheta 𝓞_ℂ_[p] p)
local notation "red[" C "]" => RingHom.comp (AlgHom.toRingHom (DeRhamPeriods.res P))
  (RingEquiv.toRingHom (RingEquiv.symm (PeriodPoint.plus C)))
local notation "i[" Z "]" => algebraMap (LegTest.R Z) (LegTest.K Z)
local notation "π" => ‖(p : ℂ_[p])‖
local notation "𝕀" => Set.Ioo (0 : ℝ≥0) 1

/-- Gauss radius giving p its norm at the untilt. -/
@[expose] public def legRadius (p : ℕ) [Fact p.Prime] : 𝕀 :=
  ⟨‖(p : ℂ_[p])‖₊, NNReal.coe_pos.mp
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)),
    NNReal.coe_lt_one.mp (by
      rw [coe_nnNorm, ← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
      exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one)⟩

private theorem prime_pos : 0 < π := NNReal.coe_pos.mpr (legRadius p).property.1
private theorem prime_lt : π < 1 := NNReal.coe_lt_one.mpr (legRadius p).property.2

public section

local instance instNonunitGauss (p : ℕ) [Fact p.Prime] :
    Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩

section Tilt
variable [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]

private theorem norm_integers : (NormedField.valuation (K := ℂ_[p])).Integers O := by
  have h (x : ℂ_[p]) : x ∈ O ↔ NormedField.valuation x ≤ 1 := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm, PadicComplex.norm_eq_norm,
      Valuation.norm_def, NNReal.coe_le_one, PadicComplexInt, Valuation.mem_valuationSubring_iff,
      ← Valuation.restrict_le_one_iff, ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v)]
    exact (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le.symm
  exact ⟨Subtype.val_injective, fun x => (h x).mp x.property,
    fun {x} hx => ⟨⟨x, (h x).mpr hx⟩, rfl⟩⟩

local notation "F" => FractionRing R
local notation "sharp" => PreTilt.untiltFraction 𝓞_ℂ_[p] p (FractionRing (PreTilt 𝓞_ℂ_[p] p)) ℂ_[p]

private theorem sharp_integral (x : F) :
    NormedField.valuation (sharp x) ≤ 1 ↔ ∃ a : R, algebraMap R F a = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  have hn := nonZeroDivisors.ne_zero hb
  rw [map_div₀, PreTilt.untiltFraction_algebraMap, PreTilt.untiltFraction_algebraMap, map_div₀,
    div_le_one (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective O ℂ_[p])).mpr
        (PreTilt.untilt_ne_zero_iff.mpr hn))))]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := PreTilt.untilt_dvd_untilt_iff.mp (norm_integers.dvd_of_le h)
    refine ⟨c, (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)).mpr ?_⟩
    rw [← map_mul, mul_comm, hc]
  · rintro ⟨c, hc⟩
    have ha : b ∣ a := by
      refine ⟨c, IsFractionRing.injective R F ?_⟩
      rw [map_mul, mul_comm]
      exact ((eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)).mp hc).symm
    exact norm_integers.le_of_dvd (PreTilt.untilt_dvd_untilt_iff.mpr ha)

private def tiltVal : Valuation F ℝ≥0 where
  toFun x := NormedField.valuation (sharp x)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_add_le_max' x y := by
    have hm (a b : F) (h : ValuationRing.valuation R F a ≤ ValuationRing.valuation R F b) :
        NormedField.valuation (sharp a) ≤ NormedField.valuation (sharp b) := by
      obtain ⟨c, hc⟩ := h
      rw [Algebra.smul_def] at hc
      rw [← hc, map_mul, map_mul]
      exact mul_le_of_le_one_left zero_le ((sharp_integral _).mpr ⟨_, rfl⟩)
    exact le_max_iff.mpr (((ValuationRing.valuation R F).map_add' x y).imp (hm _ _) (hm _ _))

private theorem tilt_integers : (tiltVal (p := p)).Integers R :=
  ⟨IsFractionRing.injective _ _, fun a => (sharp_integral _).mpr ⟨a, rfl⟩,
    fun {_} => (sharp_integral _).mp⟩

private theorem tilt_sharp (t : R) :
    tiltVal (algebraMap R F t) = ‖(t.untilt : ℂ_[p])‖₊ := by
  change NormedField.valuation (sharp _) = _
  rw [PreTilt.untiltFraction_algebraMap]
  rfl

end Tilt

variable (C : PeriodPoint P) (Y : LegCurve p)

/-- The canonical Witt sections in the coordinates of C. -/
@[expose] public def toMer : W →+* Y.M C.test :=
  ((Y.mer C.test).comp (algebraMap _ _)).comp
    (WittVector.map (PreTilt.map p C.integers.toRingHom))

private theorem toMer_frob (w : W) : Y.φ C.test (toMer C Y w) = toMer C Y (σ w) := by
  simp only [toMer, RingHom.comp_apply, Y.mer_frob, WittVector.map_frobeniusEquiv]

/-- Analytic data at one test. The regular ring is complete for the Gauss
topology and maps to both meromorphic sections and integral expansions.
The valuation at the leg admits approximation of initial forms by Witt
fractions. Sections integral at every translate and bounded there in the
Gauss norm come from integral Witt vectors. -/
public structure GaussModel where
  A : Type
  [ring : CommRing A]
  [uniform : UniformSpace A]
  [group : IsUniformAddGroup A]
  [complete : CompleteSpace A]
  [hausdorff : T2Space A]
  [top : IsTopologicalRing A]
  [ultra : NonarchimedeanAddGroup A]
  j : A →+* Y.M C.test
  inj : Function.Injective j
  witt : W →+* A
  mer (w : W) : j (witt w) = toMer C Y w
  ip : IsUnit (p : A)
  φ : A ≃+* A
  frob (a : A) : j (φ a) = Y.φ C.test (j a)
  cont : Continuous φ
  plus : A →+* C.test.R
  expand (a : A) : Y.expand C.test (j a) = i[C.test] (plus a)
  reduce : Continuous (red[C].comp plus)
  G : 𝕀 → Valuation (Y.M C.test) ℝ≥0
  witt_norm : letI := P.complete
              ∀ (ρ : 𝕀) (w : W), G ρ (toMer C Y w) =
                ⨆ n, ‖((w.teichmullerCoeff n).untilt : ℂ_[p])‖₊ * ρ.val ^ n
  topology (f : ℕ → A) : Tendsto f atTop (𝓝 0) ↔
    ∀ ρ, Tendsto (fun n => (G ρ (j (f n)) : ℝ)) atTop (𝓝 0)
  dense (a : Y.M C.test) : a ≠ 0 → ∃ x y : W,
    G (legRadius p) (a * toMer C Y y - toMer C Y x) < G (legRadius p) (a * toMer C Y y)
  bounded (a : Y.M C.test) :
    (∀ k : ℤ, let b := (Y.φ C.test ^ k) a
              Y.expand C.test b ∈ Set.range i[C.test] ∧ G (legRadius p) b ≤ 1) →
    a ∈ Set.range (toMer C Y)

attribute [local instance] GaussModel.ring GaussModel.uniform GaussModel.group
  GaussModel.complete GaussModel.hausdorff GaussModel.top GaussModel.ultra

variable {C Y} (H : GaussModel C Y)
local notation "g" => H.G (legRadius p)
local notation "ι" => toMer C Y
local notation "r[" t "]" => (@tiltVal p _ P.complete (algebraMap R (FractionRing R) t) : ℝ)

private theorem GaussModel.gauss (ρ : 𝕀) (w : W) :
    letI := P.complete
    H.G ρ (ι w) =
      TauCeti.WittVector.gaussValuation p (tilt_integers (p := p)) ρ.val ρ.property.2 w := by
  let := P.complete
  rw [H.witt_norm, TauCeti.WittVector.gaussValuation_apply]
  simp only [tilt_sharp]

private theorem eval_witt (w : W) :
    letI := P.complete
    red[C] (H.plus (H.witt w)) = θ w := by
  let := P.complete
  have hi : Function.Injective i[C.test] :=
    IsLocalization.injective C.test.K (Submonoid.powers_le.mpr
      (isRegular_iff_mem_nonZeroDivisors.mp C.test.parameter))
  obtain ⟨a, rfl⟩ := P.witt.surjective w
  have he : H.plus (H.witt (P.witt a)) = C.plus (P.inc a) := by
    apply hi
    rw [← H.expand, H.mer, C.witt]
    exact Y.mer_expand _ _
  change P.res (C.plus.symm _) = _
  rw [he, RingEquiv.symm_apply_apply, P.reduce_inc, P.theta_spec]
  rfl

private theorem frob_witt (w : W) : H.φ (H.witt w) = H.witt (σ w) := by
  apply H.inj
  rw [H.frob, H.mer, H.mer, toMer_frob]

private theorem gauss_prime (ρ : 𝕀) : H.G ρ p = ρ.val := by
  let := P.complete
  rw [← map_natCast ι, H.gauss, TauCeti.WittVector.gaussValuation_p]

private theorem gauss_unit (ρ : 𝕀) {v : W} (hv : IsUnit v) : H.G ρ (ι v) = 1 := by
  let := P.complete
  obtain ⟨u, rfl⟩ := hv
  have h (w : W) : H.G ρ (ι w) ≤ 1 := by
    rw [H.gauss]
    exact TauCeti.WittVector.gaussValuation_le_one _ _ _
  refine le_antisymm (h _) ?_
  calc
    1 = H.G ρ (ι u.val) * H.G ρ (ι u⁻¹.val) := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right zero_le (h _)

section Estimates

private theorem ratio_step (q n : ℕ) (hq : 1 < q) (r b : ℝ) :
    r ^ q ^ (n+1) / b^(n+1) = (r ^ q ^ n) ^ (q-1) / b * (r ^ q ^ n / b^n) := by
  rw [pow_succ q, pow_mul, pow_succ' b, div_mul_div_comm, ← pow_succ, Nat.sub_add_cancel hq.le]

-- The ratio of successive positive terms tends to zero for every
-- fixed radius b. Only at the leg do we need a bound from the first term.
private theorem forward_zero {q : ℕ} (hq : 1 < q) {r b : ℝ} (hr : 0 ≤ r) (hs : r < 1)
    (hb : 0 < b) : Tendsto (fun n : ℕ => r ^ q ^ n / b^n) atTop (𝓝 0) := by
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hs).comp
    (tendsto_pow_atTop_atTop_of_one_lt hq)
  have h1 : Tendsto (fun n : ℕ => (r ^ q ^ n) ^ (q-1) / b) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow (Nat.sub_ne_zero_of_lt hq), zero_div] using
      (h0.pow (q-1)).div_const b
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (show (1/2 : ℝ) < 1 by norm_num)
  filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ratio_step _ _ hq]
  exact mul_le_mul_of_nonneg_right hn.le (by positivity)

private theorem forward_le {q : ℕ} (hq : 1 < q) {r b : ℝ} (hr : 0 ≤ r) (hs : r < 1)
    (hb : 0 < b) (h : r ^ (q-1) < b) (n : ℕ) :
    r ^ q ^ (n+1) / b^(n+1) ≤ r ^ q / b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ratio_step _ (n+1) hq]
    apply le_trans _ ih
    apply mul_le_of_le_one_left (by positivity)
    apply (div_le_one hb).mpr
    exact (pow_le_pow_left₀ (by positivity)
      (pow_le_of_le_one hr hs.le (pow_ne_zero _ (by omega))) _).trans h.le

-- After the first negative term the uniform bound b² suffices.
private theorem backward_lt {q : ℕ} (hq : 1 < q) {r b u : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hs : b < 1) (h : b ^ q < r ^ (q-1))
    (hu : 0 ≤ u) (he : u ^ q = r) : max (b * u) (b^2) < r := by
  apply max_lt
  · apply (pow_lt_pow_iff_left₀ (by positivity) hr.le (show q ≠ 0 by omega)).mp
    rw [mul_pow, he]
    exact (mul_lt_mul_of_pos_right h hr).trans_eq (by rw [← pow_succ, Nat.sub_add_cancel hq.le])
  · apply (pow_lt_pow_iff_left₀ (by positivity) hr.le (Nat.sub_ne_zero_of_lt hq)).mp
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one hb.le hs.le (by omega : q ≤ 2 * (q-1))).trans_lt h

private theorem sq_gt : 1 < p*p :=
  one_lt_mul_of_lt_of_le (Fact.out : p.Prime).one_lt (Fact.out : p.Prime).one_lt.le

private theorem teich_frob (t : R) : σ (τ t) = τ (t^p) := by
  rw [WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
    WittVector.map_teichmuller]
  rfl

private theorem teich_iter (t : R) (n : ℕ) : (σ ^ (2*n)) (τ t) = τ (t ^ (p*p)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, add_comm, pow_add]
    change σ (σ ((σ ^ (2*n)) (τ t))) = _
    rw [ih, teich_frob, teich_frob, pow_succ (p*p), pow_mul, pow_mul]

private def forward (w : W) (n : ℕ) : H.A :=
  H.ip.unit⁻¹.val ^ n * H.witt ((σ ^ (2*n)) w)

private def backward (w : W) (n : ℕ) : H.A :=
  (p : H.A)^(n+1) * H.witt (((σ).symm ^ (2*(n+1))) w)

private theorem norm_inverse (ρ : 𝕀) :
    H.G ρ (H.j H.ip.unit⁻¹.val) = ρ.val⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← gauss_prime H, ← map_natCast H.j, ← map_mul, ← map_mul]
  change H.G ρ (H.j (H.ip.unit⁻¹.val * H.ip.unit.val)) = 1
  rw [Units.inv_mul, map_one, map_one]

private theorem forward_value (ρ : 𝕀) (t : R) {v : W} (hv : IsUnit v) (n : ℕ) :
    (H.G ρ (H.j (forward H (τ t * v) n)) : ℝ) =
      r[t] ^ (p*p)^n / (ρ.val : ℝ)^n := by
  let := P.complete
  rw [forward, map_mul, map_pow, H.mer, map_mul, map_pow, norm_inverse,
    map_mul (σ ^ (2*n)), teich_iter, map_mul ι, map_mul, gauss_unit H ρ (hv.map _),
    mul_one, H.gauss, TauCeti.WittVector.gaussValuation_teichmuller, map_pow, map_pow,
    NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_pow, inv_pow, mul_comm,
    div_eq_mul_inv]

private theorem backward_le (ρ : 𝕀) (w : W) (n : ℕ) :
    (H.G ρ (H.j (backward H w n)) : ℝ) ≤ (ρ.val : ℝ)^(n+1) := by
  let := P.complete
  rw [backward, map_mul, map_pow, map_natCast, H.mer, map_mul, map_pow, gauss_prime,
    H.gauss, ← NNReal.coe_pow, NNReal.coe_le_coe]
  exact mul_le_of_le_one_right zero_le (TauCeti.WittVector.gaussValuation_le_one _ _ _)

private theorem sum_forward (t : R) {v : W} (hv : IsUnit v)
    (hs : r[t] < 1) :
    Summable (forward H (τ t * v)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop, H.topology]
  intro ρ
  simp only [forward_value H ρ t hv]
  exact forward_zero sq_gt (by positivity) hs (NNReal.coe_pos.mpr ρ.property.1)

private theorem sum_backward (w : W) : Summable (backward H w) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop, H.topology]
  intro ρ
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg ρ.val)
    (NNReal.coe_lt_one.mpr ρ.property.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hz.comp (tendsto_add_atTop_nat 1)) (fun _ => NNReal.coe_nonneg _) (backward_le H ρ w)

end Estimates

section Dominance

private theorem teich_value (t : R) {v : W} (hv : IsUnit v) :
    (g (ι (τ t * v)) : ℝ) = r[t] := by
  let := P.complete
  rw [map_mul, map_mul, gauss_unit H _ hv, mul_one, H.gauss,
    TauCeti.WittVector.gaussValuation_teichmuller]

private theorem sum_bound {f : ℕ → H.A} {s : H.A} (hf : HasSum f s) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n, (g (H.j (f n)) : ℝ) ≤ b) : (g (H.j s) : ℝ) ≤ b := by
  by_contra! hlt
  have hd : Tendsto (fun n => s - ∑ i ∈ Finset.range n, f i) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := s)).sub hf.tendsto_sum_nat
  obtain ⟨n, hn⟩ := (((H.topology _).mp hd (legRadius p)).eventually
    (gt_mem_nhds (hb.trans_lt hlt))).exists
  rw [map_sub] at hn
  have he := same_value g (NNReal.coe_lt_coe.mp hn)
  rw [← he, map_sum] at hlt
  have h' (i : ℕ) (_ : i ∈ Finset.range n) : g (H.j (f i)) ≤ (⟨b, hb⟩ : ℝ≥0) :=
    NNReal.coe_le_coe.mp (h i)
  exact hlt.not_ge (NNReal.coe_le_coe.mpr ((g).map_sum_le h'))

private theorem positive_tail (t : R) {v : W} (hv : IsUnit v) (hr : 0 < r[t]) (hs : r[t] < 1)
    (h : r[t] ^ (p*p-1) < π) {a : H.A} (ha : HasSum (forward H (τ t * v)) a) :
    (g (H.j (a - H.witt (τ t * v))) : ℝ) < r[t] := by
  have ht := (hasSum_nat_add_iff' 1).mpr ha
  simp only [Finset.sum_range_one, forward, pow_zero, mul_zero, one_mul] at ht
  have ht' : HasSum (fun n => forward H (τ t * v) (n+1)) (a - H.witt (τ t * v)) := ht
  refine lt_of_le_of_lt (sum_bound H ht' (b := r[t] ^ (p*p) / π) (by positivity) ?_) ?_
  · intro n
    rw [forward_value H _ _ hv]
    exact forward_le sq_gt hr.le hs prime_pos h _
  · have hp : p*p ≠ 0 := (zero_lt_one.trans (sq_gt (p := p))).ne'
    rw [div_lt_iff₀ prime_pos, ← pow_sub_one_mul hp, mul_comm _ π]
    exact mul_lt_mul_of_pos_right h hr

private theorem first_backward (t : R) {v : W} (hv : IsUnit v) :
    ∃ u : ℝ, 0 ≤ u ∧ u ^ (p*p) = r[t] ∧
      (g (H.j (backward H (τ t * v) 0)) : ℝ) = π * u := by
  let u := (frobeniusEquiv R p).symm ((frobeniusEquiv R p).symm t)
  have hu : u ^ (p*p) = t := by
    rw [pow_mul, show u ^ p = (frobeniusEquiv R p).symm t from frobeniusEquiv_symm_pow_p _ _ _,
      frobeniusEquiv_symm_pow_p]
  have ht : ((σ).symm ^ (2* (0+1))) (τ t) = τ u := by
    change (σ).symm ((σ).symm (τ t)) = _
    rw [RingEquiv.symm_apply_eq, RingEquiv.symm_apply_eq, teich_frob, teich_frob, ← pow_mul, hu]
  refine ⟨r[u], by positivity, by rw [← NNReal.coe_pow, ← map_pow, ← map_pow, hu], ?_⟩
  rw [backward, map_mul ((σ).symm ^ _), ht, map_mul, pow_one, map_natCast, H.mer, map_mul,
    gauss_prime, NNReal.coe_mul, teich_value H u (hv.map _)]
  rfl

private theorem negative_tail (t : R) {v : W} (hv : IsUnit v) (hr : 0 < r[t])
    (h : π ^ (p*p) < r[t] ^ (p*p-1)) {b : H.A} (hb : HasSum (backward H (τ t * v)) b) :
    (g (H.j b) : ℝ) < r[t] := by
  obtain ⟨u, hu, he, h0⟩ := first_backward H t hv
  refine lt_of_le_of_lt (sum_bound H hb (b := max (π*u) (π^2)) (by positivity) ?_)
    (backward_lt sq_gt hr prime_pos prime_lt h hu he)
  rintro (_ | n)
  · exact h0.trans_le (le_max_left _ _)
  exact (backward_le H _ _ _).trans ((pow_le_pow_of_le_one prime_pos.le prime_lt.le
    (show 2 ≤ n + 1 + 1 by omega)).trans (le_max_right _ _))

private theorem dominant (t : R) {v : W} (hv : IsUnit v) (hr : 0 < r[t]) (hs : r[t] < 1)
    (lo : π ^ (p*p) < r[t] ^ (p*p-1)) (hi : r[t] ^ (p*p-1) < π)
    {a b : H.A} (ha : HasSum (forward H (τ t * v)) a) (hb : HasSum (backward H (τ t * v)) b) :
    g (H.j (a+b) - ι (τ t * v)) < g (H.j (a+b)) := by
  have hh : g (H.j (a+b) - ι (τ t * v)) < g (ι (τ t * v)) := by
    apply NNReal.coe_lt_coe.mp
    rw [teich_value H t hv, ← H.mer, ← map_sub, add_sub_right_comm, map_add]
    refine (NNReal.coe_le_coe.mpr ((g).map_add _ _)).trans_lt ?_
    rw [NNReal.coe_max]
    exact max_lt (positive_tail H t hv hr hs hi ha) (negative_tail H t hv hr lo hb)
  have he := same_value g (((g).map_sub_swap _ _).trans_lt hh)
  exact hh.trans_eq he.symm

end Dominance

section Orbit

private theorem inverse_mul : H.ip.unit⁻¹.val * (p : H.A) = 1 := H.ip.unit.inv_mul

private theorem frob_inverse : H.φ H.ip.unit⁻¹.val = H.ip.unit⁻¹.val := by
  apply H.ip.mul_left_inj.mp
  rw [inverse_mul]
  simpa only [map_mul, map_natCast, map_one] using congrArg H.φ (inverse_mul H)

private theorem frob_sums {w : W} {a b : H.A}
    (ha : HasSum (forward H w) a) (hb : HasSum (backward H w) b) :
    HasSum (forward H (σ w)) (H.φ a) ∧ HasSum (backward H (σ w)) (H.φ b) := by
  constructor
  · apply (ha.map H.φ H.cont).congr_fun
    intro n
    symm
    rw [Function.comp_apply, forward, map_mul, map_pow, frob_inverse, frob_witt, forward]
    have h : σ * σ ^ (2*n) = σ ^ (2*n) * σ := (Commute.refl _).pow_right _
    exact congrArg (fun e : W ≃+* W => H.ip.unit⁻¹.val ^ n * H.witt (e w)) h
  · apply (hb.map H.φ H.cont).congr_fun
    intro n
    symm
    rw [Function.comp_apply, backward, map_mul, map_pow, map_natCast, frob_witt, backward]
    have h : σ * (σ).symm ^ (2*(n+1)) = (σ).symm ^ (2*(n+1)) * σ :=
      (show Commute σ (σ).symm from by
        change σ * (σ)⁻¹ = (σ)⁻¹ * σ
        rw [mul_inv_cancel, inv_mul_cancel]).pow_right _
    exact congrArg (fun e : W ≃+* W => (p : H.A) ^ (n+1) * H.witt (e w)) h

-- Reindex the two halves separately. The missing zeroth term of
-- the forward sum is the new first term of the backward sum.
private theorem orbit_eq {w : W} {a b : H.A}
    (ha : HasSum (forward H w) a) (hb : HasSum (backward H w) b) :
    H.φ (H.φ (a+b)) = (p : H.A) * (a+b) := by
  obtain ⟨ha', hb'⟩ := frob_sums H ha hb
  obtain ⟨ha'', hb''⟩ := frob_sums H ha' hb'
  have ea : H.φ (H.φ a) = (p : H.A) * (a - H.witt w) := by
    apply ha''.unique
    have ht := (hasSum_nat_add_iff' 1).mpr ha
    simp only [Finset.sum_range_one, forward, pow_zero, mul_zero, one_mul] at ht
    apply (ht.mul_left (p : H.A)).congr_fun
    intro n
    rw [forward, pow_succ, mul_add, mul_one, pow_add, ← mul_assoc, mul_comm (p : H.A),
      mul_assoc _ H.ip.unit⁻¹.val, inverse_mul, mul_one]
    rfl
  have eb : H.φ (H.φ b) = (p : H.A) * H.witt w + (p : H.A) * b := by
    apply hb''.unique
    have hs (n : ℕ) : ((σ).symm ^ (2*(n+1))) (σ (σ w)) = ((σ).symm ^ (2*n)) w := by
      rw [mul_add, mul_one, pow_add]
      change ((σ).symm ^ (2*n)) ((σ).symm ((σ).symm (σ (σ w)))) = _
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, backward, hs, mul_zero, pow_zero,
      zero_add, pow_one]
    change HasSum _ ((p : H.A) * H.witt w + (p : H.A) * b - (p : H.A) * H.witt w)
    rw [add_sub_cancel_left]
    apply (hb.mul_left (p : H.A)).congr_fun
    intro n
    rw [backward, backward, hs, pow_succ' (p : H.A) (n+1), mul_assoc]
  rw [map_add, map_add, ea, eb]
  ring

private theorem orbit_eval {w : W} {a b : H.A}
    (ha : HasSum (forward H w) a) (hb : HasSum (backward H w) b) :
    letI := P.complete
    Evaluates w (red[C] (H.plus (a+b))) := by
  let := P.complete
  let e := red[C].comp H.plus
  have ew (u : W) : e (H.witt u) = θ u := eval_witt H u
  have ei : e H.ip.unit⁻¹.val = (p : ℂ_[p])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_natCast e, ← map_mul, inverse_mul, map_one]
  refine ⟨e a, e b, ?_, ?_, (map_add e a b).symm⟩
  · apply (ha.map e H.reduce).congr_fun
    intro n
    rw [Function.comp_apply, forward, map_mul, map_pow, ew, ei, inv_pow, div_eq_mul_inv,
      mul_comm ((p : ℂ_[p]) ^ n)⁻¹]
  · apply (hb.map e H.reduce).congr_fun
    intro n
    rw [Function.comp_apply, backward, map_mul, map_pow, map_natCast, ew]

end Orbit

section Index

open TauCeti.WittVector

private theorem witt_index :
    ∃ I : Y.M C.test → ℤ, I p = 1 ∧
      (∀ a b, a ≠ 0 → b ≠ 0 → I (a*b) = I a + I b) ∧
      ∀ (a : Y.M C.test) (t : R) (v : W), t ≠ 0 → IsUnit v →
        g (a - ι (τ t * v)) < g a → I a = 0 := by
  let := P.complete
  let ρ := legRadius p
  let d := gaussDegree p (tilt_integers (p := p)) ρ.val ρ.property.2
  have dm (x y : W) (hx : x ≠ 0) (hy : y ≠ 0) : d (x*y) = d x + d y :=
    gaussDegree_mul (tilt_integers (p := p)) _ hx hy
  have ds (x y : W) (h : g (ι (x-y)) < g (ι x)) : d y = d x := by
    rw [H.gauss, H.gauss] at h
    exact gaussDegree_eq_of_gaussValuation_sub_lt (tilt_integers (p := p)) _ h
  obtain ⟨I, hI, he⟩ := extend_degree ι g d dm ds H.dense
  refine ⟨I, ?_, hI, ?_⟩
  · have hp : d p = 1 := by
      simpa only [map_one, pow_one, one_mul] using gaussDegree_teichmuller_mul_pow
        (p := p) (tilt_integers (p := p)) ρ.property.1 ρ.property.2 (one_ne_zero : (1 : R) ≠ 0) 1
    rw [he _ (p : W) (by rw [map_natCast, sub_self, map_zero, gauss_prime]; exact ρ.property.1),
      hp, Int.natCast_one]
  · intro a t v ht hv ha
    rw [he _ _ ha]
    have h1 : d 1 = 0 := by
      have h := dm 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      omega
    obtain ⟨u, rfl⟩ := hv
    have hd := dm u.val u⁻¹.val u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, h1] at hd
    have ht' : d (τ t * u.val) = d u.val := gaussDegree_teichmuller_mul (tilt_integers (p := p)) _ ht _
    rw [ht']
    omega

end Index

section Constants

local notation "k₀" => AlgebraicClosure (ZMod p)

/-- Periodic elements of a domain over the algebraic closure of the prime
field lie in that closure. This works coefficient by coefficient. -/
private theorem periodic_witt {D : Type} [CommRing D] [IsDomain D] [CharP D p] [PerfectRing D p]
    (i : k₀ →+* D) (w : WittVector p D)
    (hw : WittVector.frobeniusEquiv p D (WittVector.frobeniusEquiv p D w) = w) :
    w ∈ Set.range (WittVector.map (p := p) i) := by
  have h (n : ℕ) : ∃ a, i a = w.coeff n := by
    have hn := congrArg (fun z : WittVector p D => z.coeff n) hw
    simp only [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP, ← pow_mul] at hn
    let f := (Polynomial.X ^ (p*p) - Polynomial.X : Polynomial k₀)
    have hroot : w.coeff n ∈ (f.map i).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero sq_gt))]
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hn, sub_self]
    rw [(IsAlgClosed.splits f).roots_map_of_injective i.injective, Multiset.mem_map] at hroot
    obtain ⟨a, _, ha⟩ := hroot
    exact ⟨a, ha⟩
  choose c hc using h
  refine ⟨WittVector.mk p c, ?_⟩
  ext n
  exact hc n

private theorem fixed_constant (w : W) (hw : σ (σ w) = w) : ι w ∈ Set.range (Y.coeff C.test) := by
  let : IsDomain C.test.O := C.geometric.choose
  let m := PreTilt.map p C.integers.toRingHom
  obtain ⟨c, hc⟩ := periodic_witt C.test.residue (WittVector.map m w)
    (by rw [← WittVector.map_frobeniusEquiv, ← WittVector.map_frobeniusEquiv, hw])
  refine ⟨algebraMap _ _ c, Y.expand_inj _ C.geometric ?_⟩
  have h := RingHom.congr_fun (Y.constants C.test)
    (algebraMap _ (FractionRing (WittVector p k₀)) c)
  rw [RingHom.comp_apply, RingHom.comp_apply, C.test.unram_witt, hc] at h
  exact h.trans (Y.mer_expand _ _).symm

private theorem toMer_injective (H : GaussModel C Y) : Function.Injective (toMer C Y) := by
  intro x y h
  apply sub_eq_zero.mp
  let := P.complete
  apply (TauCeti.WittVector.gaussValuation_eq_zero_iff (tilt_integers (p := p))
    (legRadius p).property.1 (legRadius p).property.2).mp
  rw [← H.gauss, map_sub, h, sub_self, map_zero]

private theorem translate_sign {D : Type} [CommRing D] (φ : D ≃+* D) {a : D} (ha : φ a = -a)
    (k : ℤ) : (φ ^ k) a = a ∨ (φ ^ k) a = -a := by
  have hh (e : D ≃+* D) (he : e a = -a) (n : ℕ) :
      (e ^ n) a = a ∨ (e ^ n) a = -a := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ']
      change e ((e ^ n) a) = a ∨ e ((e ^ n) a) = -a
      rcases ih with h | h
      · exact Or.inr (by rw [h, he])
      · exact Or.inl (by rw [h, map_neg, he, neg_neg])
  cases k with
  | ofNat n => exact hh φ ha n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact hh (φ.symm) (by rw [RingEquiv.symm_apply_eq, map_neg, ha, neg_neg]) _

-- Multiplication by a single power of p bounds all translates, since
-- each translate is the section or its negative.
include H in
private theorem regular_constant (a : Y.M C.test) (ha : Y.φ C.test a = -a)
    (he : Y.expand C.test a ∈ Set.range i[C.test]) : a ∈ Set.range (Y.coeff C.test) := by
  have hz : Tendsto (fun m : ℕ => π ^ m * (g a : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one prime_pos.le prime_lt).mul_const (g a : ℝ)
  obtain ⟨m, hm⟩ := (hz.eventually (gt_mem_nhds zero_lt_one)).exists
  let b := (p : Y.M C.test)^m * a
  have hb : Y.φ C.test b = -b := by simp only [b, map_mul, map_pow, map_natCast, ha, mul_neg]
  have hn : g b ≤ 1 := by
    rw [show b = (p : Y.M C.test)^m * a from rfl, map_mul, map_pow, gauss_prime, ← NNReal.coe_le_one,
      NNReal.coe_mul, NNReal.coe_pow]
    exact hm.le
  obtain ⟨u, hu⟩ := he
  have he' : i[C.test] ((p : C.test.R)^m * u) = Y.expand C.test b := by
    simp only [b, map_mul, map_pow, map_natCast, hu]
  obtain ⟨w, hw⟩ := H.bounded b (by
    intro k
    dsimp only
    rcases translate_sign _ hb k with h | h
    · rw [h]
      exact ⟨⟨_, he'⟩, hn⟩
    · rw [h, map_neg, Valuation.map_neg]
      exact ⟨⟨-((p : C.test.R)^m * u), by rw [map_neg, he']⟩, hn⟩)
  have hσ : σ (σ w) = w := by
    apply toMer_injective H
    rw [← toMer_frob, ← toMer_frob, hw, hb, map_neg, hb, neg_neg]
  obtain ⟨q, hq⟩ := fixed_constant (C := C) (Y := Y) w hσ
  let F := FractionRing (WittVector p k₀)
  refine ⟨((p : F)^m)⁻¹ * q, ?_⟩
  rw [map_mul, hq, hw, show b = (p : Y.M C.test)^m * a from rfl, ← mul_assoc,
    ← map_natCast (Y.coeff C.test), ← map_pow, ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero m (WittVector.FractionRing.p_ne_zero p _)), map_one, one_mul]


-- Modulo the parameter every integral expansion is represented by one
-- Witt vector divided by a power of p.
private theorem leg_approx (Z : LegTest p) (x : Z.R) :
    ∃ (n : ℕ) (w : WittVector p (PreTilt Z.O p)),
      Z.inc Z.ξ ∣ x * (p : Z.R)^n - Z.inc w := by
  let D := WittVector p (PreTilt Z.O p)
  let L := Localization.Away (p : D)
  let j := algebraMap D L
  let I := (Ideal.span {Z.ξ}).map j
  have fg : I.FG := by
    rw [show I = Ideal.span {j Z.ξ} by simp only [I, Ideal.map_span, Set.image_singleton]]
    exact Submodule.fg_span_singleton _
  obtain ⟨e, he⟩ := Z.completion
  let f := e.toRingHom.comp (algebraMap L (AdicCompletion I L))
  have hf (w) : f (j w) = Z.inc w := he w
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg 1 (e.symm x)
  have hd : Z.inc Z.ξ ∣ x - f y := by
    have hm := Ideal.mem_map_of_mem e.toRingHom hy
    simp only [I, pow_one, Ideal.map_span, Set.image_singleton, map_sub, Ideal.mem_span_singleton,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.apply_symm_apply] at hm
    rw [← hf]
    exact hm
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (p : D) y
  have hv : Z.inc w = f y * (p : Z.R)^n := by
    rw [← hf, ← hw, map_mul, map_pow, map_natCast, map_natCast]
  exact ⟨n, w, by rw [hv, ← sub_mul]; exact dvd_mul_of_dvd_left hd _⟩

private theorem red_dvd (w : WittVector p (PreTilt C.test.O p)) :
    red[C] (C.test.inc w) = 0 ↔ C.test.ξ ∣ w := by
  let := P.complete
  have hs : Function.Surjective (WittVector.map (p := p) (PreTilt.map p C.integers.toRingHom)) := by
    intro w
    obtain ⟨v, hv⟩ := (WittVector.mapEquiv (p := p) (PreTilt.mapEquiv p C.integers)).surjective w
    refine ⟨v, ?_⟩
    simpa only [WittVector.mapEquiv_apply, RingEquiv.toRingHom_eq_coe, PreTilt.coe_mapEquiv] using hv
  obtain ⟨v, rfl⟩ := hs w
  obtain ⟨a, rfl⟩ := P.witt.surjective v
  rw [← Ideal.mem_span_singleton, ← C.test.kernel, RingHom.mem_ker,
    WittVector.theta_natural, map_eq_zero_iff C.integers.toRingHom C.integers.injective, ← C.witt]
  change P.res (C.plus.symm (C.plus (P.inc a))) = 0 ↔ _
  rw [RingEquiv.symm_apply_apply, P.reduce_inc, P.theta_spec]
  exact map_eq_zero_iff (algebraMap O ℂ_[p]) (IsFractionRing.injective O ℂ_[p])

private theorem clear_pole (a : C.test.K) (x : C.test.R)
    (he : a * i[C.test] (C.test.inc C.test.ξ) = i[C.test] x)
    (hx : red[C] x = 0) : a ∈ Set.range i[C.test] := by
  let Z := C.test
  let r := red[C]
  obtain ⟨n, w, hd⟩ := leg_approx Z x
  have hw : Z.ξ ∣ w := by
    have h := map_dvd r hd
    rw [(red_dvd _).mpr dvd_rfl, zero_dvd_iff, map_sub, map_mul, hx, zero_mul, zero_sub,
      neg_eq_zero] at h
    exact (red_dvd w).mp h
  have hp : IsUnit (p : Z.R) := by
    let f := C.plus.toRingHom.comp (algebraMap ℚ_[p] P.B)
    rw [← map_natCast f]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero :
      (p : ℚ_[p]) ≠ 0)).map f
  have hdx : Z.inc Z.ξ ∣ x := by
    have h := (dvd_sub_left (map_dvd Z.inc hw)).mp hd
    rw [← Ideal.mem_span_singleton, ← Ideal.unit_mul_mem_iff_mem _ (hp.pow n),
      mul_comm, Ideal.mem_span_singleton]
    exact h
  obtain ⟨u, hu⟩ := hdx
  refine ⟨u, (IsLocalization.Away.algebraMap_isUnit (S := Z.K) (Z.inc Z.ξ)).mul_left_inj.mp ?_⟩
  rw [he, hu, map_mul, mul_comm]

end Constants

section Assembly

/-- The two strict inequalities in the scalar annulus put both t and
tᵖ in the range where the leading orbit term occurs at zero. -/
private theorem window {r : ℝ} (h : 0 ≤ r)
    (lo : π ^ p < r ^ (p*p-1)) (hi : r ^ (p*p-1) < π) :
    0 < r ∧ r < 1 ∧ π ^ (p*p) < r ^ (p*p-1) ∧
    π ^ (p*p) < (r^p) ^ (p*p-1) ∧ (r^p) ^ (p*p-1) < π := by
  have hp := (Fact.out : p.Prime).pos
  have hq := sq_gt (p := p)
  have hr : 0 < r := h.lt_of_ne (by
    rintro rfl
    rw [zero_pow (Nat.sub_ne_zero_of_lt hq)] at lo
    exact lo.not_ge (by positivity))
  have hs : r < 1 := lt_of_not_ge fun e =>
    (hi.trans prime_lt).not_ge (one_le_pow₀ e)
  have he : (r^p) ^ (p*p-1) = (r ^ (p*p-1)) ^ p := by
    rw [← pow_mul, ← pow_mul, mul_comm p (p*p-1)]
  rw [he]
  refine ⟨hr, hs, ?_, ?_, ?_⟩
  · exact (pow_le_pow_of_le_one prime_pos.le prime_lt.le (Nat.le_mul_of_pos_right p hp)).trans_lt lo
  · rw [pow_mul]
    exact pow_lt_pow_left₀ lo (by positivity) hp.ne'
  · exact (pow_le_of_le_one (by positivity) (hi.trans prime_lt).le hp.ne').trans_lt hi

/-- Paper: Complete IV.2.9.3, pp. 439–440.
Reconstruction: construct scalar sections by summing both halves of the
Frobenius orbit in the complete regular ring. The Gauss degree of a Witt
fraction computes the index also on meromorphic sections. -/
public theorem scalarPeriods_of_gauss (H : GaussModel C Y) : Nonempty (ScalarPeriods C Y) := by
  obtain ⟨I, hI, hm, hdom⟩ := witt_index H
  refine ⟨⟨I, hI, hm, ?_, fun a x ha he hx => regular_constant H a ha (clear_pole _ x he hx)⟩⟩
  let := P.complete
  intro t v lo hi
  have ht : r[t] = ‖(t.untilt : ℂ_[p])‖ := by rw [tilt_sharp]; rfl
  rw [← ht] at lo hi
  obtain ⟨hr, hs, hl, hl', hi'⟩ := window (by positivity) lo hi
  have hn : t ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, NNReal.coe_zero] at hr
    exact lt_irrefl _ hr
  let w := τ t * v.val
  obtain ⟨a, ha⟩ := sum_forward H t v.isUnit hs
  obtain ⟨b, hb⟩ := sum_backward H w
  obtain ⟨ha', hb'⟩ := frob_sums H ha hb
  refine ⟨H.j (a+b), H.plus (a+b), H.plus (H.φ (a+b)), ?_, H.expand _, ?_, orbit_eval H ha hb,
    ?_, hdom _ t _ hn v.isUnit (dominant H t v.isUnit hr hs hl hi ha hb), ?_⟩
  · rw [← H.frob, ← H.frob, orbit_eq H ha hb, map_mul, map_natCast]
  · rw [← H.frob, H.expand]
  · rw [map_add H.φ]
    exact orbit_eval H ha' hb'
  · rw [← H.frob, map_add H.φ]
    rw [map_mul σ, teich_frob] at ha' hb'
    have hp := (Fact.out : p.Prime).pos
    have hv : r[t^p] = r[t]^p := by rw [map_pow, map_pow, NNReal.coe_pow]
    have hn' : t^p ≠ 0 := pow_ne_zero p hn
    apply hdom _ (t^p) _ hn' (v.isUnit.map σ)
    exact dominant H (t^p) (v.isUnit.map σ) (by rw [hv]; positivity)
      (by rw [hv]; exact pow_lt_one₀ hr.le hs hp.ne') (by rwa [hv]) (by rwa [hv]) ha' hb'

end Assembly

end

end Masullo.PartIV.Shtukas.Annulus
