module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Rigid
import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Charts_Imports

/-! Complete IV.1.8.3, p. 399. A cofinal system for each of the five bases.

We use the Laurent evaluation of LocalCompletionRestriction_Charts with
the two inequalities π ∈ t²R⁺ and, on the generic fibres, tᴺ ∈ πR⁺.
Only the second inequality depends on the chart index. -/

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.Spread

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory LocalCompletion
open Filter Topology
open Annulus
open LocalCompletion.GeometricBand (division_of_roots point_of_roots_injective)
open LocalChart (exponents rootIndex mem_exponents)
open AddMonoidAlgebra

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D}

local notation "E" => D.v.adicCompletion F
local notation "Full" => LocalCompletion.Arrow (Presentation.mk B ⊤)
local notation "Disc" => LocalCompletion.Arrow (Zv B)

local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H

section Laurent

local notation "I" => exponents D.w.p

variable {N : ℕ} {r : Radius}

private def Upper (T : TowerParameter D.w M) (N : ℕ) (W : IntegralLocalTest M D.w.w) : Prop :=
  ∃ b ∈ W.test.plus, T.root W 0 ^ N = W.toV D.w.π * b

private def Fits (B : Base D) (T : TowerParameter D.w M) (N : ℕ)
    (W : IntegralLocalTest M D.w.w) : Prop :=
  Band T 2 W ∧ (B.plus ≠ ⊤ → Upper T N W)

/-- Endpoint data for a chart. The first weight handles negative
exponents. The second handles positive exponents with unbounded coefficients. -/
private structure Spec (B : Base D) (r : Radius) (N : ℕ) where
  w : Weight B.R
  v : Weight B.R
  large : 1 < N
  cont : Continuous B.ι
  coeff : ∀ L : Model w r v D.w.p, Continuous (L.poly.comp singleZeroRingHom)
  mono : ∀ x y, v.v x ≤ v.v y ↔ w.v x ≤ w.v y
  bound : max (w.v (B.ι D.w.π)) (v.v (B.ι D.w.π)) ≤ r.val ^ 2
  small : ∀ a ∈ B.plus, max (w.v a) (v.v a) ≤ 1
  plus : ∀ a, v.v a ≤ 1 → a ∈ B.plus
  ints : ∀ x, B.ι x ∈ B.plus
  generic : B.plus ≠ ⊤ → IsUnit (B.ι D.w.π) ∧ v.v (B.ι D.w.π) = r.val ^ N ∧
    r.val ^ N ≤ w.v (B.ι D.w.π)
  dvd : ∀ (x : B.R) (m : ℕ), w.v x ≤ (r.val ^ 2) ^ m → ∃ b ∈ B.plus, x = B.ι D.w.π ^ m * b

namespace Spec

variable (s : Spec B r N) (L : Model s.w r s.v D.w.p) (T : TowerParameter D.w M)

local notation "c₀" => (B.ι.comp (algebraMap (𝓞 H) V))

private theorem bounded (b : 𝓞 H) : max (s.w.v (c₀ b)) (s.v.v (c₀ b)) ≤ 1 :=
  s.small _ (s.ints _)

private def over : OverV D where
  test := L.test c₀ s.bounded
  ι := (L.poly.comp singleZeroRingHom).comp B.ι
  cont := (s.coeff L).comp s.cont
  bounded x := (L.plus c₀ s.bounded _).mpr ((L.coeff_size (B.ι x)).trans_le (s.small _ (s.ints _)))
  over := rfl

private theorem division :
    ∃ pt : PuncturedTowerPoint M.action (L.test c₀ s.bounded),
      ∀ n, T.root ((s.over L).point pt) n = L.poly (single (rootIndex D.w.p n) 1) := by
  let t (n) := L.poly (single (rootIndex D.w.p n) 1)
  have hp : (0 : ℚ) < D.w.p := by exact_mod_cast D.w.prime.pos
  have ht (n) : t (n+1) ^ D.w.p = t n := by
    have h : D.w.p • rootIndex D.w.p (n + 1) = rootIndex D.w.p n := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex, pow_succ, mul_inv_rev]
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    dsimp only [t]
    rw [← map_pow, single_pow, h, one_pow]
  have hn (n) : IsTopologicallyNilpotent (t n) := by
    have he : t n ^ (D.w.p ^ n) = t 0 := by
      induction n with
      | zero => rw [pow_zero, pow_one]
      | succ n ih => rw [pow_succ', pow_mul, ht, ih]
    apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp
    rw [he]
    exact L.parameter.isTopologicallyNilpotent
  exact division_of_roots T (s.over L).test (s.over L).ι (s.over L).cont (s.over L).bounded
    (s.over L).over t (L.single_unit _) hn ht

/-- Division coordinates corresponding to the monomials of exponent 1/pⁿ. -/
private def point : PuncturedTowerPoint M.action (L.test c₀ s.bounded) := (s.division L T).choose

/-- The universal point on this band. -/
private def U : X M B where
  test := L.test c₀ s.bounded
  pt := s.point L T
  toV := (L.poly.comp singleZeroRingHom).comp B.ι
  continuous_toV := (s.coeff L).comp s.cont
  map_plus x := (L.plus c₀ s.bounded _).mpr ((L.coeff_size (B.ι x)).trans_le (s.small _ (s.ints _)))
  commutes := rfl
  coeff := L.poly.comp singleZeroRingHom
  cont := s.coeff L
  bounded x hx := (L.plus c₀ s.bounded _).mpr ((L.coeff_size x).trans_le (s.small x hx))
  comm := rfl

private theorem root (n : ℕ) : T.root (s.U L T).toIntegralLocalTest n =
    L.poly (single (rootIndex D.w.p n) 1) := (s.division L T).choose_spec n

section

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

private theorem powers (W : IntegralLocalTest M D.w.w) :
    ∃ u : Multiplicative I →* W.test.carrier,
      (∀ n, u (Multiplicative.ofAdd (rootIndex D.w.p n)) = T.root W n) ∧
      ∀ i : I, 0 ≤ i.val → u (Multiplicative.ofAdd i) ∈ W.test.plus := by
  have hn (n) : T.root W n ^ (D.w.p ^ n) = T.root W 0 := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ', pow_mul, T.root_pow, ih]
  have hu (n) : IsUnit (T.root W n) :=
    (isUnit_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp (by rw [hn]; exact (T.punctured W).isUnit)
  obtain ⟨u, ha, hr, hp⟩ := compatible_exponents D.w.prime (fun n ↦ (hu n).unit)
    (fun n ↦ Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec,
      IsUnit.unit_spec, T.root_pow]))
  have h0 : u 0 = 1 := mul_left_cancel (a := u 0) (by rw [← ha, add_zero, mul_one])
  let f : Multiplicative I →* W.test.carrier :=
    { toFun := fun i ↦ (u i.toAdd).val
      map_one' := congrArg Units.val h0
      map_mul' := fun i j ↦ congrArg Units.val (ha i.toAdd j.toAdd) }
  refine ⟨f, fun n ↦ congrArg Units.val (hr n), fun i hi ↦ ?_⟩
  obtain ⟨n, m, he⟩ := hp i hi
  change (u i).val ∈ W.test.plus
  rw [he, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  exact W.test.plus.pow_mem (W.test.mem_plus_of_isTopologicallyNilpotent
    ((isTopologicallyNilpotent_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp
      (by rw [hn]; exact (T.punctured W).isTopologicallyNilpotent))) _

end

private theorem negative_index {i : I} (hi : i.val < 0) (hN : 1 < N) :
    ∃ n m : ℕ, 0 < n ∧ n • i + (N*m) • rootIndex D.w.p 0 = 0 := by
  let q := -i.val
  have hq : 0 < q := neg_pos.mpr hi
  have hnum : (q.num.toNat : ℚ) = q * q.den := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)]
    exact (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den
  refine ⟨N * q.den, q.num.toNat, Nat.mul_pos (by omega) q.den_pos, Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, nsmul_eq_mul,
    rootIndex, pow_zero, inv_one, mul_one, Nat.cast_mul, hnum, q]
  ring

private theorem term_pow (w : Weight B.R) (r : Radius) (i : I) (a : B.R) (n : ℕ) :
    term w r (n • i) (a ^ n) = term w r i a ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, pow_zero, term, w.one, AddSubgroup.coe_zero, Rat.cast_zero,
      Real.rpow_zero, mul_one]
  | succ n ih => rw [succ_nsmul, pow_succ, term_mul, ih, pow_succ]

private theorem term_param (w : Weight B.R) (r : Radius) (a : B.R) (n : ℕ) :
    term w r (n • rootIndex D.w.p 0) a = w.v a * r.val ^ n := by
  have he : term w r (rootIndex D.w.p 0) 1 = r.val := by
    simp only [term, w.one, rootIndex, pow_zero, inv_one, Rat.cast_one, Real.rpow_one, one_mul]
  have ht := term_mul w r (0 : I) (n • rootIndex D.w.p 0) a (1 ^ n)
  rw [zero_add, term_pow, he, one_pow, mul_one] at ht
  simpa only [term, AddSubgroup.coe_zero, Rat.cast_zero, Real.rpow_zero, mul_one] using ht

private theorem term_coeff (w : Weight B.R) (r : Radius) (a : B.R) :
    term w r (0 : I) a = w.v a := by
  rw [term, AddSubgroup.coe_zero, Rat.cast_zero, Real.rpow_zero, mul_one]

private theorem self : Fits B T N (s.U L T).toIntegralLocalTest := by
  let j := rootIndex D.w.p 0
  let π := B.ι D.w.π
  constructor
  · let i := -(2 • j)
    have hb (w : Weight B.R) (hw : w.v π ≤ r.val ^ 2) : term w r i π ≤ 1 := by
      have h := term_mul w r i (2 • j) π 1
      rw [neg_add_cancel, mul_one, term_coeff, term_param, w.one, one_mul] at h
      exact (mul_le_mul_iff_left₀ (pow_pos r.pos 2)).mp
        ((h.symm.trans_le hw).trans_eq (one_mul _).symm)
    refine ⟨by decide, L.poly (single i π), (L.plus c₀ s.bounded _).mpr ?_, ?_⟩
    · rw [L.single_size]
      exact max_le (hb s.w (max_le_iff.mp s.bound).1) (hb s.v (max_le_iff.mp s.bound).2)
    · rw [s.root]
      have e : L.poly (single 0 π) = L.poly (single j 1) ^ 2 * L.poly (single i π) := by
        rw [← map_pow, ← map_mul, single_pow, single_mul_single, add_neg_cancel, one_pow, one_mul]
      exact e
  intro hg
  obtain ⟨hu, hv, hw⟩ := s.generic hg
  obtain ⟨b, hb⟩ := hu.dvd (a := (1 : B.R))
  have h (u : Weight B.R) (hπ : r.val ^ N ≤ u.v π) : term u r (N • j) b ≤ 1 := by
    rw [term_param]
    apply (mul_le_mul_of_nonneg_left hπ (u.nonneg b)).trans
    rw [mul_comm, ← u.mul, ← hb, u.one]
  refine ⟨L.poly (single (N • j) b), (L.plus c₀ s.bounded _).mpr ?_, ?_⟩
  · rw [L.single_size]
    exact max_le (h s.w hw) (h s.v hv.ge)
  · rw [s.root]
    show L.poly (single j 1) ^ N = L.poly (single 0 π) * L.poly (single (N • j) b)
    rw [← map_pow, ← map_mul, single_pow, single_mul_single, zero_add, one_pow, ← hb]

private theorem negative_divides {i : I} (hi : i.val < 0) {a : B.R} (ha : term s.w r i a ≤ 1) :
    ∃ n m : ℕ, 0 < n ∧ n • i + (2*m) • rootIndex D.w.p 0 = 0 ∧
      ∃ b ∈ B.plus, a ^ n = B.ι D.w.π ^ m * b := by
  obtain ⟨n, m, hn, he⟩ := negative_index (D := D) hi (by decide : 1 < 2)
  refine ⟨n, m, hn, he, s.dvd _ _ ?_⟩
  have h := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (show 0 ≤ term s.w r i a from mul_nonneg (s.w.nonneg _)
      (Real.rpow_nonneg r.pos.le _)) ha (n := n)) (pow_nonneg r.pos.le (2*m))
  have h0 : term s.w r (rootIndex D.w.p 0) 1 = r.val := by
    simp only [term, s.w.one, rootIndex, pow_zero, inv_one, Rat.cast_one, Real.rpow_one, one_mul]
  rw [one_mul, ← h0, ← term_pow, ← term_pow, ← term_mul, he, term_pow, one_pow, mul_one,
    term, AddSubgroup.coe_zero, Rat.cast_zero, Real.rpow_zero, mul_one, h0, pow_mul] at h
  exact h

-- Clear the denominator on the outer boundary as well. For positive
-- exponents the power of π goes on the coefficient side.
private theorem positive (W : IntegralLocalTest M D.w.w)
    (f : B.R →+* W.test.carrier) (hf : ∀ a ∈ B.plus, f a ∈ W.test.plus)
    (hc : f.comp B.ι = W.toV) (hg : B.plus ≠ ⊤) (h : Upper T N W)
    (φ : AddMonoidAlgebra B.R I →+* W.test.carrier)
    (hc' : ∀ a, φ (single 0 a) = f a)
    (ht : φ (single (rootIndex D.w.p 0) 1) = T.root W 0)
    (i : I) (a : B.R) (hi : 0 < i.val) (ha : term s.v r i a ≤ 1) :
    φ (single i a) ∈ W.test.plus := by
  obtain ⟨n, m, hn, he⟩ := negative_index (D := D) (i := -i) (neg_neg_of_pos hi) s.large
  rw [smul_neg, neg_add_eq_zero] at he
  have hπ := (s.generic hg).2.1
  have hd : B.ι D.w.π ^ m * a ^ n ∈ B.plus := by
    apply s.plus
    have h' := pow_le_one₀ (show 0 ≤ term s.v r i a from mul_nonneg (s.v.nonneg _)
      (Real.rpow_nonneg r.pos.le _)) ha (n := n)
    rw [← term_pow, he, term_param, pow_mul] at h'
    have hv : s.v.v (B.ι D.w.π ^ m) = (r.val ^ N) ^ m := by
      clear h' he
      induction m with
      | zero => rw [pow_zero, s.v.one, pow_zero]
      | succ m ih => rw [pow_succ, s.v.mul, ih, hπ, pow_succ]
    rw [s.v.mul, hv, mul_comm]
    exact h'
  obtain ⟨b, hb, he'⟩ := h
  have eq : φ (single i a) ^ n = f (B.ι D.w.π ^ m * a ^ n) * b ^ m := by
    calc
      _ = f (a ^ n) * T.root W 0 ^ (N*m) := by
        rw [← ht, ← hc', ← map_pow, ← map_pow, ← map_mul, single_pow, single_pow,
          single_mul_single, he, zero_add, one_pow, mul_one]
      _ = _ := by
        rw [pow_mul, he', mul_pow, map_mul, map_pow f (B.ι D.w.π),
          show f (B.ι D.w.π) = _ from RingHom.congr_fun hc _]
        ring
  have hz : φ (single i a) ^ n ∈ W.test.plus := eq.symm ▸
    W.test.plus.mul_mem (hf _ hd) (W.test.plus.pow_mem hb m)
  exact W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow hn
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_, hz⟩)))

/-- After clearing denominators we can use the band inequality in the
plus ring of the target. Integral closedness removes the power. -/
private theorem poly_bounded (W : IntegralLocalTest M D.w.w)
    (f : B.R →+* W.test.carrier) (hf : ∀ a ∈ B.plus, f a ∈ W.test.plus) (hc : f.comp B.ι = W.toV)
    (h : Fits B T N W) (φ : AddMonoidAlgebra B.R I →+* W.test.carrier)
    (hc' : ∀ a, φ (single 0 a) = f a)
    (ht : φ (single (rootIndex D.w.p 0) 1) = T.root W 0)
    (hp : ∀ i : I, 0 ≤ i.val → φ (single i 1) ∈ W.test.plus)
    (i : I) (a : B.R) (ha : term s.w r i a ≤ 1) (ha' : term s.v r i a ≤ 1) :
    φ (single i a) ∈ W.test.plus := by
  rcases le_or_gt 0 i.val with hi | hi
  · by_cases hg : B.plus = ⊤
    · have he : single i a = single 0 a * single i 1 := by rw [single_mul_single, zero_add, mul_one]
      rw [he, map_mul, hc']
      exact W.test.plus.mul_mem (hf a (hg.symm ▸ Subring.mem_top _)) (hp i hi)
    rcases hi.eq_or_lt with h0 | ht'
    · have he : i = 0 := Subtype.ext h0.symm
      rw [he, term_coeff] at ha'
      rw [he, hc']
      exact hf a (s.plus _ ha')
    exact s.positive T W f hf hc hg (h.2 hg) φ hc' ht i a ht' ha'
  obtain ⟨n, m, hn, he, b, hmem, hb⟩ := s.negative_divides hi ha
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ W.test.plus, W.toV D.w.π = T.root W 0 ^ 2 * y := h.1.choose_spec
  have eq : φ (single i a) ^ n = y ^ m * f b := by
    apply ((T.punctured W).isUnit.pow (2*m)).mul_left_inj.mp
    calc
      _ = φ (single 0 (a ^ n)) := by
        rw [← ht, ← map_pow, ← map_pow, ← map_mul, single_pow, single_pow, single_mul_single,
          he, one_pow, mul_one]
      _ = _ := by
        rw [hc', hb, map_mul, map_pow, show f (B.ι D.w.π) = _ from RingHom.congr_fun hc _,
          hy', mul_pow, pow_mul, mul_assoc, mul_comm]
  have hz : φ (single i a) ^ n ∈ W.test.plus := eq.symm ▸
    W.test.plus.mul_mem (W.test.plus.pow_mem hy m) (hf b hmem)
  exact W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow hn
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_, hz⟩)))

private theorem eval (W : IntegralLocalTest M D.w.w)
    (f : B.R →+* W.test.carrier) (hf : ∀ a ∈ B.plus, f a ∈ W.test.plus) (hc : f.comp B.ι = W.toV)
    (h : Fits B T N W) :
    ∃ φ : (s.U L T).test ⟶ W.test, φ.toRingHom.comp (s.U L T).coeff = f ∧
      ∀ n, φ.toRingHom (T.root (s.U L T).toIntegralLocalTest n) = T.root W n := by
  obtain ⟨u, hu, hp⟩ := powers T W
  let φ := liftNCRingHom f u (fun _ _ ↦ Commute.all _ _)
  have he (i a) : φ (single i a) = f a * u (Multiplicative.ofAdd i) := liftNCRingHom_single ..
  have h0 (a) : φ (single 0 a) = f a := by
    rw [he, show Multiplicative.ofAdd (0 : I) = 1 from rfl, map_one, mul_one]
  have h1 (n) : φ (single (rootIndex D.w.p n) 1) = T.root W n := by rw [he, map_one, one_mul, hu]
  have hb := s.poly_bounded T W f hf hc h φ h0 (h1 0)
    (fun i hi ↦ by rw [he, map_one, one_mul]; exact hp i hi)
  obtain ⟨ψ, hψ, hplus, hpoly⟩ := L.extend W.test φ hb
    (by rw [h1]; exact (T.punctured W).isTopologicallyNilpotent)
  have hcoeff : ψ.comp (s.U L T).coeff = f :=
    RingHom.ext fun a ↦ (hpoly (single 0 a)).trans (h0 a)
  have hcomm : ψ.comp (s.U L T).test.algebraMapB = W.test.algebraMapB := by
    apply RingHom.ext
    intro a
    exact (RingHom.congr_fun hcoeff (B.ι (algebraMap (𝓞 H) V a))).trans
      ((RingHom.congr_fun hc _).trans (RingHom.congr_fun W.commutes a))
  refine ⟨⟨ψ, hψ, fun a ha ↦ hplus a ((L.plus c₀ s.bounded a).mp ha), hcomm⟩, hcoeff, fun n ↦ ?_⟩
  rw [s.root]
  exact (hpoly _).trans (h1 n)

/-- Evaluation is a morphism of division points since it preserves the
parameter and all its roots. -/
private theorem reach (W : IntegralLocalTest M D.w.w) (f : B.R →+* W.test.carrier)
    (hf : ∀ a ∈ B.plus, f a ∈ W.test.plus) (hc : f.comp B.ι = W.toV) (h : Fits B T N W) :
    ∃ φ : IntegralLocalTest.Hom (s.U L T).toIntegralLocalTest W,
      φ.hom.toRingHom.comp (s.U L T).coeff = f := by
  obtain ⟨φ, hφ, ht⟩ := s.eval L T W f hf hc h
  have hv : φ.toRingHom.comp (s.U L T).toV = W.toV := by
    rw [← (s.U L T).comm, ← RingHom.comp_assoc, hφ, hc]
  let Z : OverV D := ⟨W.test, W.toV, W.continuous_toV, W.map_plus, W.commutes⟩
  let x := (s.U L T).pt.map φ
  let a : IntegralLocalTest.Hom (s.U L T).toIntegralLocalTest (Z.point x) := ⟨⟨φ, rfl⟩, hv⟩
  exact ⟨⟨⟨φ, point_of_roots_injective T Z x W.pt
    (fun n ↦ (root_natural (D := D) T a n).symm.trans (ht n))⟩, hv⟩, hφ⟩

private theorem clear_index (j : I) :
    ∃ d m l : ℕ, j + m • rootIndex D.w.p d = l • rootIndex D.w.p d := by
  obtain ⟨d,m,hm⟩ := (mem_exponents D.w.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (D.w.p : ℚ) ≠ 0 := by exact_mod_cast D.w.prime.ne_zero
  refine ⟨d,(-m).toNat,m.toNat,Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((D.w.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

private theorem single_ext {S : Type*} [CommRing S]
    (f g : AddMonoidAlgebra B.R I →+* S)
    (hc : ∀ a, f (single 0 a) = g (single 0 a))
    (ht : ∀ n, f (single (rootIndex D.w.p n) 1) = g (single (rootIndex D.w.p n) 1))
    (i : I) (a : B.R) : f (single i a) = g (single i a) := by
  obtain ⟨d, m, l, he⟩ := clear_index (D := D) i
  let t : AddMonoidAlgebra B.R I := single (rootIndex D.w.p d) 1
  have hu : IsUnit t := IsUnit.of_mul_eq_one (single (-rootIndex D.w.p d) 1)
    (by rw [show t = single _ _ from rfl, single_mul_single, add_neg_cancel, one_mul]; rfl)
  have e : single i a * t ^ m = single 0 a * t ^ l := by
    dsimp only [t]
    rw [single_pow, single_pow, single_mul_single, single_mul_single, he, zero_add, one_pow, one_pow]
  apply ((hu.map f).pow m).mul_left_inj.mp
  have ht' : f t = g t := ht d
  rw [← map_pow, ← map_mul, e, map_mul, hc, map_pow, ht', map_pow, ht',
    ← map_pow, ← map_pow, ← map_mul, ← map_mul, e]

/-- Maps out are determined by coefficients and the division point. -/
private theorem unique (W : IntegralLocalTest M D.w.w)
    (f g : IntegralLocalTest.Hom (s.U L T).toIntegralLocalTest W)
    (hc : f.hom.toRingHom.comp (s.U L T).coeff = g.hom.toRingHom.comp (s.U L T).coeff) :
    f.hom = g.hom := by
  apply UniformTateTest.Hom.ext
  apply L.ext f.hom.continuous_toRingHom g.hom.continuous_toRingHom
  refine single_ext (B := B) (f.hom.toRingHom.comp L.poly) (g.hom.toRingHom.comp L.poly)
    (RingHom.congr_fun hc) fun n ↦ ?_
  have h := (root_natural (D := D) T f n).trans (root_natural (D := D) T g n).symm
  rw [s.root] at h
  exact h

end Spec

end Laurent

-- The integral shift and coordinate comparison from LocalCompletionRestriction,
-- recording that the inverse integer used to enter the band is global.
section

open Filter
variable {v : ChartPlace H}

private theorem evalNatEndo_eq_quadratic {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} (S : UniformTateTest (𝓞 H)) (p : ℕ)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ b ∈ S.plus, S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy = y * (p + y * b) := by
  let P := (M.action.act (p : 𝓞 F)).toPowerSeries
  have hP₀ : P.constantCoeff = 0 := (M.action.act (p : 𝓞 F)).zero_constantCoeff
  have hP₁ : PowerSeries.coeff 1 P = (p : 𝓞 H) := by
    rw [M.action.coeff_one_act, map_natCast]
  let Q := PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 2) P)
  have hPQ : P = PowerSeries.C (p : 𝓞 H) * PowerSeries.X + Q * PowerSeries.X ^ 2 := by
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
  obtain ⟨φ, hX, _, hφ⟩ := chart_eval_series_plus S S.plusRingHom hy
  have hEval := (S.hasSum_evalFormalEndo (M.action.act (p : 𝓞 F)) y hy).unique (hφ P)
  refine ⟨φ Q, (φ Q).property, ?_⟩
  rw [hEval, hPQ, map_add, map_mul, map_mul, map_pow, map_natCast, map_natCast,
    Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, hX]
  ring

private def hcoord (W : IntegralLocalTest M v.w) (m : ℕ+) : W.test.plus :=
  ⟨W.pt.coord m, W.test.mem_plus_of_isTopologicallyNilpotent (W.pt.isTopologicallyNilpotent m)⟩

private theorem hstep (W : IntegralLocalTest M v.w) (m r : ℕ+) :
    ∃ b : W.test.plus, hcoord W m = hcoord W (m * r) * ((r : ℕ) + hcoord W (m * r) * b) := by
  obtain ⟨b,hb,he⟩ := evalNatEndo_eq_quadratic (M := M) W.test r _
    (W.pt.isTopologicallyNilpotent (m * r))
  refine ⟨⟨b,hb⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_natCast]
  exact (W.pt.compat m r).trans he

-- Continuity controls the quotient in the tower even when π is a zero divisor on the test.
private theorem root_sq (T : TowerParameter v M) (W : IntegralLocalTest M v.w) :
    ∃ b ∈ W.test.plus, (T.root W 0 - W.pt.coord 1)^2 = W.toV v.π * b := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have he : T.root W 0 - W.pt.coord 1 = W.toV v.π * φ z := by
    have h := congrArg φ hz
    rw [map_sub, map_mul, hφ.constants, hφ.coord] at h
    exact h
  obtain ⟨n,hn⟩ := hφ.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  let a := towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)
  have ha : a ∈ towerIdeal v.π (divisionStep v M) := Ideal.subset_span (Set.mem_insert _ _)
  have hp := hn _ (Ideal.pow_le_pow_right (Nat.le_succ n)
    (Ideal.pow_mem_pow (Ideal.mul_mem_right (z ^ 2) _ ha) (n+1)))
  rw [map_pow, map_mul, map_pow, show φ a = _ from hφ.constants v.π] at hp
  exact ⟨_, W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow (Nat.succ_pos n)
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_,hp⟩))),
    by rw [he]; ring⟩

private theorem bound_of_power {B : Type} [CommRing B] (S : UniformTateTest B)
    (a t : S.plus) (ha : IsTopologicallyNilpotent a) (ht : IsUnit (t : S.carrier))
    (d : ℕ) (hk : 0 < d) (h : a ^ d ∈ (Ideal.span {a} ⊔ Ideal.span {t}) ^ (d+1+2*d)) :
    ∃ b ∈ S.plus, (a : S.carrier) = (t : S.carrier)^2 * b := by
  have hh := Ideal.sup_pow_add_le_pow_sup_pow h
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at hh
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have := IsLinearTopology.nonarchimedeanAddGroup S.plus (M := S.plus)
  have hn : IsTopologicallyNilpotent (b*a) := by
    simp only [IsTopologicallyNilpotent, mul_pow]
    exact IsLinearTopology.tendsto_mul_zero_of_right _ _ ha
  have hdiv : t^(2*d) ∣ a^d := by
    have hd : t^(2*d) ∣ a^d * (1 - b*a) := by
      rw [show a^d * (1 - b*a) = y by linear_combination -he]
      exact Ideal.mem_span_singleton.mp hy
    exact (hn.isUnit_one_sub.dvd_mul_right).mp hd
  obtain ⟨z,hd⟩ := hdiv
  obtain ⟨u,hu⟩ := (ht.pow 2).exists_right_inv
  have heq : ((a : S.carrier) * u)^d = z := by
    rw [mul_pow, ← Subring.coe_pow, hd, pow_mul, Subring.coe_mul, Subring.coe_pow,
      Subring.coe_pow, mul_right_comm, ← mul_pow, hu, one_pow, one_mul]
  refine ⟨(a : S.carrier) * u, S.isIntegrallyClosed_plus _ (IsIntegral.of_pow hk ?_), ?_⟩
  · rw [heq]
    exact isIntegral_algebraMap (R := S.plus) (A := S.carrier) (x := z)
  · rw [mul_left_comm, hu, mul_one]

private def pp (v : ChartPlace H) (n : ℕ) : ℕ+ := ⟨v.p^n,pow_pos v.prime.pos n⟩

-- Each multiplication by p gains a power of the ideal once the squared input belongs to it.
private theorem gain (W : IntegralLocalTest M v.w) (I : Ideal W.test.plus)
    (hp : (v.p : W.test.plus) ∈ I) (n : ℕ) (m : ℕ+)
    (hy : hcoord W (m * pp v (n+1)) ^ 2 ∈ I) :
    hcoord W m ∈ I ^ (n+1) := by
  let p : ℕ+ := ⟨v.p,v.prime.pos⟩
  induction n generalizing m with
  | zero =>
    rw [show pp v (0+1) = p from Subtype.ext (pow_one _)] at hy
    rw [pow_one]
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, mul_add, ← mul_assoc, ← sq]
    exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_right _ hy)
  | succ n ih =>
    rw [show pp v (n+1+1) = p * pp v (n+1) from Subtype.ext (pow_succ' _ _), ← mul_assoc] at hy
    have hi := ih (m*p) hy
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, pow_succ _ (n+1)]
    exact Ideal.mul_mem_mul hi (I.add_mem hp (I.mul_mem_right _ (Ideal.pow_le_self (by omega) hi)))

private theorem unit_dvd_power {B : Type} [CommRing B] (S : UniformTateTest B)
    (a y : S.plus) (ha : IsTopologicallyNilpotent a) (hy : IsUnit (y : S.carrier)) :
    ∃ d : ℕ, 0 < d ∧ y ∣ a^d := by
  obtain ⟨u,hu⟩ := hy.exists_right_inv
  have ht : Tendsto (fun n : ℕ ↦ u * (a : S.carrier)^n) atTop (nhds 0) := by
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := u)).mul (ha.map (φ := S.plus.subtype) continuous_subtypeVal)
  obtain ⟨d,hk,hpos⟩ := ((ht.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨d,hpos,⟨_,hk⟩, Subtype.ext (by
    simp only [Subring.coe_pow, Subring.coe_mul, ← mul_assoc, hu, one_mul])⟩

private theorem enter_first_band (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    ∃ a : Eˣ, a ∈ D.denseScalars ∧ Band T 2 (translate D a W) := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  let π := j D.w.π
  have hπ : IsTopologicallyNilpotent π := by
    have hv : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
      (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
    exact W.test.isTopologicallyNilpotent_plus (hv.map W.continuous_toV)
  obtain ⟨m, hm⟩ := W.pt.exists_isUnit
  obtain ⟨d, hk, b, hb⟩ := unit_dvd_power W.test π (hcoord W m) hπ hm
  let n := d+1+2*d
  let l := m * pp D.w (n+1)
  let a := (Units.mk0 (l : F) (by exact_mod_cast l.ne_zero))⁻¹
  have ha : (a : F) = (l : F)⁻¹ := Units.val_inv_eq_inv_val _
  refine ⟨Units.map (algebraMap F E).toMonoidHom a, ⟨a, rfl⟩, by decide, ?_⟩
  rw [translate_global]
  let U := W.scalarAct a
  let t : W.test.plus := ⟨T.root U 0, U.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured U).isTopologicallyNilpotent⟩
  let I : Ideal W.test.plus := Ideal.span {π} ⊔ Ideal.span {t}
  have hI : π ∈ I := (show Ideal.span {π} ≤ I from le_sup_left) (Ideal.mem_span_singleton_self _)
  have ht : t ∈ I := (show Ideal.span {t} ≤ I from le_sup_right) (Ideal.mem_span_singleton_self _)
  have hp : (D.w.p : W.test.plus) ∈ I := by
    have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    have h : (D.w.p : V) ∈ Ideal.span {D.w.π} := by
      rw [← hh]
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
        (D.w.w.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp h D.w.above
    rw [← map_natCast j]
    obtain ⟨q,hq⟩ := map_dvd j (Ideal.mem_span_singleton.mp h)
    rw [hq]
    exact I.mul_mem_right _ hI
  have hsq : hcoord W l ^ 2 ∈ I := by
    obtain ⟨z,hz,he⟩ := root_sq T U
    have he' : (t - hcoord W l)^2 = π * (⟨z,hz⟩ : W.test.plus) := by
      apply Subtype.ext
      have hf : U.pt.coord 1 = W.pt.coord l := by
        simpa only [mul_one] using! scalarAct_inv_nat M W.test W.pt l a ha 1
      rw [hf] at he
      exact he
    rw [show hcoord W l ^ 2 = π * (⟨z,hz⟩ : W.test.plus) +
      t * (2*hcoord W l - t) by rw [← he']; ring]
    exact I.add_mem (I.mul_mem_right _ hI) (I.mul_mem_right _ ht)
  apply bound_of_power W.test π t hπ (T.punctured U).isUnit d hk
  rw [hb]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_le_pow_right (Nat.le_succ n) (gain W I hp n m hsq))

end

section

-- Coordinate comparison for arbitrary integral scalars, following LocalCompletionGeometry.
private theorem band_iff (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    {N : ℕ} (hN : 1 < N) :
    Band T N W ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = T.root W 0 ^ N * b :=
  ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨hN, hb⟩⟩

open Filter Topology

private theorem unit_one_add {B : Type} [CommRing B] (S : UniformTateTest B)
    {x : S.carrier} (hx : IsTopologicallyNilpotent x) :
    ∃ u : S.plusˣ, (u.val : S.carrier) = 1 + x := by
  obtain ⟨f, hf, _, _⟩ := chart_eval_series_plus S (RingHom.id _) hx
  have h : IsUnit (1 + PowerSeries.X : PowerSeries S.plus) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one
  obtain ⟨v, hv⟩ := h.map f
  exact ⟨v, by rw [hv, map_add, map_one, Subring.coe_add, Subring.coe_one, hf]⟩

private theorem witness_of_unit_multiple {B : Type} [CommRing B] (S : UniformTateTest B)
    {r x y : S.carrier} {N : ℕ} (u : S.plusˣ) (hy : y = x * u.val) :
    (∃ b ∈ S.plus, r = x ^ N * b) → ∃ b ∈ S.plus, r = y ^ N * b := by
  rintro ⟨b, hb, he⟩
  have hu : (u.val : S.carrier) * (u⁻¹.val : S.carrier) = 1 :=
    Units.mul_inv (u.map S.plus.subtype.toMonoidHom)
  refine ⟨(u⁻¹.val : S.carrier) ^ N * b, S.plus.mul_mem (S.plus.pow_mem u⁻¹.val.property _) hb, ?_⟩
  calc
    r = x ^ N * b := he
    _ = x ^ N * (((u.val : S.carrier) * (u⁻¹.val : S.carrier)) ^ N * b) := by rw [hu, one_pow, one_mul]
    _ = y ^ N * ((u⁻¹.val : S.carrier) ^ N * b) := by simp only [hy, mul_pow]; ring

private theorem witness_of_congruence {B : Type} [CommRing B] (S : UniformTateTest B)
    {r x y d : S.carrier} {N : ℕ} (hN : 1 < N) (hy : y = x + r * d)
    (hx : x ∈ S.plus) (hd : IsTopologicallyNilpotent (x * d)) :
    (∃ b ∈ S.plus, r = x ^ N * b) → ∃ b ∈ S.plus, r = y ^ N * b := by
  rintro ⟨b, hb, hr⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let s := (x * d) * (x ^ n * b)
  have hbdd : Huber.IsBounded (S.plus : Set S.carrier) :=
    (Huber.IsUniform.isBounded_powerBoundedSubring (A := S.carrier)).subset S.le_powerBounded
  have hs : IsTopologicallyNilpotent s := by
    intro U hU
    have h := hbdd.tendsto_mul hd (Filter.Eventually.of_forall fun m : ℕ ↦
      S.plus.pow_mem (S.plus.mul_mem (S.plus.pow_mem hx n) hb) m)
    simpa only [s, mul_pow] using h hU
  obtain ⟨u, hu⟩ := unit_one_add S hs
  have hmul : y = x * u.val := by
    rw [hu, hy, hr]
    dsimp only [s]
    ring
  exact witness_of_unit_multiple S u hmul ⟨b, hb, hr⟩

private theorem root_small_difference (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    ∃ d : W.test.carrier, T.root W 0 = W.pt.coord 1 + W.toV D.w.π * d ∧
      IsTopologicallyNilpotent (T.root W 0 * d) ∧ IsTopologicallyNilpotent (W.pt.coord 1 * d) := by
  let I := towerIdeal D.w.π (divisionStep D.w M)
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  have hφ : IsTowerEvaluation D.w W φ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  let X := towerStage D.w.π (divisionStep D.w M) 0 PowerSeries.X
  let t := T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)
  have hX : X ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hπ : towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have ht : t ∈ I := by
    have ha' : t - X ∈ I := ha ▸ I.mul_mem_right a hπ
    exact sub_add_cancel t X ▸ I.add_mem ha' hX
  have hnil (z : CompletedTower D.w.π (divisionStep D.w M)) (hz : z ∈ I) :
      IsTopologicallyNilpotent (φ z * φ a) := by
    rw [← map_mul]
    intro U hU
    obtain ⟨n, hn⟩ := hφ.continuous U hU
    refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
    simpa only [map_pow] using hn ((z * a) ^ m)
      (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow (I.mul_mem_right a hz) m))
  have he := congrArg φ ha
  rw [map_sub, map_mul, hφ.constants, hφ.coord] at he
  have hcoord : φ X = W.pt.coord 1 := hφ.coord 0
  have hx := hnil X hX
  rw [hcoord] at hx
  exact ⟨φ a, sub_eq_iff_eq_add'.mp he, hnil t ht, hx⟩

private theorem band_iff_coord (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    {N : ℕ} (hN : 1 < N) :
    Band T N W ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = W.pt.coord 1 ^ N * b := by
  obtain ⟨d, he, ht, hx⟩ := root_small_difference T W
  have hrev : W.pt.coord 1 = T.root W 0 + W.toV D.w.π * (-d) := by rw [he]; ring
  rw [band_iff T W hN]
  exact ⟨witness_of_congruence W.test hN hrev
      (W.test.mem_plus_of_isTopologicallyNilpotent (T.punctured W).isTopologicallyNilpotent)
      (by simpa only [mul_neg] using ht.neg),
    witness_of_congruence W.test hN he (W.test.mem_plus_of_isTopologicallyNilpotent
      (W.pt.isTopologicallyNilpotent 1)) hx⟩

end

section

private theorem integral_multiple (W : IntegralLocalTest M D.w.w) (a : Eˣ)
    (ha : Valued.v (a : E) ≤ 1) :
    ∃ u : W.test.plus, (translate D a W).pt.coord 1 = W.pt.coord 1 * (u : W.test.carrier) := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  let b : O := ⟨a.val, ha⟩
  let f := series D M b
  have h0 : f.constantCoeff = 0 := ((completedAction D M).act b).zero_constantCoeff
  obtain ⟨P, hP⟩ := PowerSeries.X_dvd_iff.mpr h0
  let ι : V →+* W.test.plus := W.toV.codRestrict W.test.plus W.map_plus
  obtain ⟨ψ, hψ, _, hs⟩ := chart_eval_series_plus W.test ι (W.pt.isTopologicallyNilpotent 1)
  have hb : (b : E) = (a : E) * (D.w.p : E) ^ 0 := by rw [pow_zero, mul_one]
  have htrans := translate_spec D a W 0 b hb 1
  have hseries : HasSum (fun n : ℕ ↦ W.toV (PowerSeries.coeff n f) * W.pt.coord 1 ^ n)
      ((translate D a W).pt.coord 1 : W.test.carrier) := by
    simpa only [pow_zero, PNat.mk_one, mul_one] using htrans
  refine ⟨ψ P, ?_⟩
  have he : (ψ f : W.test.carrier) = (translate D a W).pt.coord 1 := (hs f).unique hseries
  rw [← he, hP, map_mul, Subring.coe_mul, hψ]

private theorem orbit_coord_congr {W W' : IntegralLocalTest M D.w.w} (h : W = W') (n : ℕ+) :
    HEq (W.pt.coord n) (W'.pt.coord n) := by
  cases h
  rfl

private theorem point_one {Q : Presentation D} (W : X M Q.base) :
    (translate D 1 W.toIntegralLocalTest).pt = W.pt := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := Q) W).1
  have he := f.point.symm
  rw [ha, hφ, PuncturedTowerPoint.map_id] at he
  exact he

private theorem inverse_stable (T : TowerParameter D.w M) (N : ℕ) (hN : 1 < N)
    {B : Base D} (U : X M B) (a : Eˣ) (ha : Valued.v (a : E) ≤ 1)
    (h : Band T N U.toIntegralLocalTest) :
    Band T N (translate D a⁻¹ U.toIntegralLocalTest) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let W := translate D a⁻¹ U.toIntegralLocalTest
  obtain ⟨u, hu⟩ := integral_multiple W a ha
  have he : translate D 1 U.toIntegralLocalTest = translate D a W := by
    dsimp only [W]
    rw [← translate_mul, mul_inv_cancel]
  have hx : U.pt.coord 1 = W.pt.coord 1 * (u : W.test.carrier) :=
    (congrArg (fun p ↦ p.coord 1) (point_one (Q := ⟨B, ⊤⟩) U)).symm.trans
      ((eq_of_heq (orbit_coord_congr he 1)).trans hu)
  obtain ⟨b, hb, hh⟩ := (band_iff_coord T U.toIntegralLocalTest hN).mp h
  let c : W.test.carrier := b
  have hmul : (W.pt.coord 1 * (u : W.test.carrier)) ^ N * c =
      W.pt.coord 1 ^ N * ((u : W.test.carrier) ^ N * c) := by rw [mul_pow, mul_assoc]
  exact (band_iff_coord T W hN).mpr ⟨(u : W.test.carrier) ^ N * c,
    W.test.plus.mul_mem (W.test.plus.pow_mem u.property N) hb,
    hh.trans ((congrArg (fun x : U.test.carrier ↦ x ^ N * b) hx).trans hmul)⟩

end

section

private theorem scaled_root (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    (ha : Band T 2 W) (a : D.units) :
    ∃ b ∈ W.test.plus, T.root (translate D a.val W) 0 = T.root W 0 * b := by
  obtain ⟨b, hb, he⟩ := (band_iff T W (by decide : 1 < 2)).mp ha
  have sd (x : W.test.carrier) (hx : ∃ z ∈ W.test.plus, x ^ 2 = W.toV D.w.π * z) :
      ∃ y ∈ W.test.plus, x = T.root W 0 * y := by
    obtain ⟨z, hz, he'⟩ := hx
    obtain ⟨y, hy⟩ := (T.punctured W).isUnit.dvd (a := x)
    rw [hy, he, mul_pow, mul_assoc] at he'
    have hy' := ((T.punctured W).isUnit.pow 2).mul_right_inj.mp he'
    have hmem : y ^ 2 ∈ W.test.plus := hy'.symm ▸ W.test.plus.mul_mem hb hz
    exact ⟨y, W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow (by decide : 0 < 2)
      (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_, hmem⟩))), hy⟩
  obtain ⟨u, hu, hu'⟩ := sd _ (root_sq T W)
  obtain ⟨v, hv, hv'⟩ := sd _ (root_sq T (translate D a.val W))
  have hval : Valued.v (a.val : E) ≤ 1 := by
    obtain ⟨d, hd⟩ := a.property
    rw [← hd]
    exact d.val.property
  obtain ⟨z, hz⟩ := integral_multiple W a.val hval
  refine ⟨v + (1-u) * (z : W.test.carrier),
    W.test.plus.add_mem hv (W.test.plus.mul_mem (W.test.plus.sub_mem W.test.plus.one_mem hu)
      z.property), ?_⟩
  have h : W.pt.coord 1 = T.root W 0 - T.root W 0 * u := by rw [← hu', sub_sub_cancel]
  rw [sub_eq_iff_eq_add.mp hv', hz, h]
  ring_nf; rfl

end

section

variable {N : ℕ} {r : Radius} (s : Spec B r N) (L : Model s.w r s.v D.w.p)
  (T : TowerParameter D.w M)

private theorem fits_unit (W : IntegralLocalTest M D.w.w) (h : Fits B T N W) (a : D.units) :
    Fits B T N (translate D a.val W) := by
  refine ⟨(units_stable T 2 (by decide) _ a.property W).mpr h.1, fun hg ↦ ?_⟩
  obtain ⟨b, hb, he⟩ := h.2 hg
  obtain ⟨u, hu, hu'⟩ := scaled_root T W h.1 a
  refine ⟨b * u ^ N, W.test.plus.mul_mem hb (W.test.plus.pow_mem hu _), ?_⟩
  rw [hu']
  show (T.root W 0 * u) ^ N = W.toV D.w.π * (b * u ^ N)
  rw [mul_pow, he, mul_assoc]

private theorem fits_orbit (U Z : X M B)
    (e : ∀ a : D.units, IntegralLocalTest.Hom
      Z.toIntegralLocalTest (translate D a.val U.toIntegralLocalTest))
    (he : ∀ x, (∀ a, (e a).hom.toRingHom x ∈ U.test.plus) → x ∈ Z.test.plus)
    (h : Fits B T N U.toIntegralLocalTest)
    (hπ : B.plus ≠ ⊤ → IsUnit (B.ι D.w.π)) : Fits B T N Z.toIntegralLocalTest := by
  have hr (a : D.units) := root_natural T (e a) 0
  have hv (a : D.units) := RingHom.congr_fun (e a).comm_toV D.w.π
  constructor
  · obtain ⟨b, hb⟩ := ((T.punctured Z.toIntegralLocalTest).isUnit.pow 2).dvd (a := Z.toV D.w.π)
    refine ⟨by decide, b, he _ ?_, hb⟩
    intro a
    obtain ⟨y, hy, hy'⟩ := (band_iff T _ (by decide : 1 < 2)).mp (fits_unit T _ h a).1
    have hyb := congrArg (e a).hom.toRingHom hb
    rw [map_mul, map_pow, hr, show (e a).hom.toRingHom (Z.toV D.w.π) = _ from hv a, hy'] at hyb
    exact (((T.punctured _).isUnit.pow 2).mul_right_inj.mp hyb) ▸ hy
  intro hg
  have hu (V' : X M B) : IsUnit (V'.toV D.w.π) :=
    (RingHom.congr_fun V'.comm D.w.π) ▸ (hπ hg).map V'.coeff
  obtain ⟨b, hb⟩ := (hu Z).dvd (a := T.root Z.toIntegralLocalTest 0 ^ N)
  refine ⟨b, he _ ?_, hb⟩
  intro a
  obtain ⟨y, hy, hy'⟩ := (fits_unit T _ h a).2 hg
  have hyb := congrArg (e a).hom.toRingHom hb
  rw [map_mul, map_pow, hr, show (e a).hom.toRingHom (Z.toV D.w.π) = _ from hv a, hy'] at hyb
  exact ((hu U).mul_right_inj.mp hyb) ▸ hy

private theorem Spec.uniq {W : X M B} (f h : Full (s.U L T) W) (he : f.a = h.a) :
    f.φ = h.φ := by
  have hf := f.point
  rw [he] at hf
  have hv (j : Full (s.U L T) W) : j.φ.toRingHom.comp (s.U L T).toV = W.toV := by
    rw [← (s.U L T).comm, ← RingHom.comp_assoc, j.coeff, W.comm]
  exact s.unique L T (translate D h.a W.toIntegralLocalTest)
    ⟨⟨f.φ, hf⟩, hv f⟩ ⟨⟨h.φ, h.point⟩, hv h⟩ (f.coeff.trans h.coeff.symm)

-- Evaluation at the unit orbit constructs the entire continuous action at once.
include s L in
private theorem Spec.chart :
    ∃ C : Chart M B, ∀ (U : X M B) (a : Eˣ), a ∈ D.denseScalars →
      Fits B T N (translate D a U.toIntegralLocalTest) → ∃ j : Disc C.U U, j.a = a := by
  let X₀ := s.U L T
  obtain ⟨Z, e, he, hc, hp⟩ := Coset.exists_unit_orbit X₀
  have hz := fits_orbit T X₀ Z e hp (s.self L T) (fun hg ↦ (s.generic hg).1)
  obtain ⟨φ, hφ⟩ := s.reach L T Z.toIntegralLocalTest Z.coeff Z.bounded Z.comm hz
  let act (a : D.units) : Full X₀ X₀ :=
    ⟨a.val, Subgroup.mem_top _, φ.hom ≫ (e a).hom,
      by
        show ((e a).hom.toRingHom.comp φ.hom.toRingHom).comp (s.U L T).coeff = _
        rw [RingHom.comp_assoc, hφ, he],
      by
        exact (PuncturedTowerPoint.map_comp φ.hom (e a).hom _).trans
          ((congrArg (PuncturedTowerPoint.map (e a).hom) φ.map_pt).trans (e a).map_pt)⟩
  let C : Chart M B := ⟨X₀, L.domain s.mono, s.uniq L T, act, fun _ ↦ rfl,
    fun x ↦ hc (φ.hom.toRingHom x)⟩
  refine ⟨C, fun U a ha h ↦ ?_⟩
  obtain ⟨j, hj⟩ := s.reach L T (translate D a U.toIntegralLocalTest) U.coeff U.bounded U.comm h
  exact ⟨⟨a, ha, j.hom, hj, j.map_pt⟩, rfl⟩

end

section

variable (T : TowerParameter D.w M)

private theorem shift (U : X M B) (b c : Eˣ) (h : Valued.v ((b / c : Eˣ) : E) ≤ 1)
    (hb : Band T 2 (translate D b U.toIntegralLocalTest)) :
    Band T 2 (translate D c U.toIntegralLocalTest) := by
  let W : X M B :=
    ⟨translate D b U.toIntegralLocalTest, U.coeff, U.cont, U.bounded, U.comm⟩
  have hh := inverse_stable T 2 (by decide) W (b / c) h hb
  change Band T 2 (translate D (b / c)⁻¹ (translate D b U.toIntegralLocalTest)) at hh
  rwa [← translate_mul, inv_div, div_mul_cancel] at hh

-- Compare the two global shifts by valuation. Moving the other test
-- in the inverse integral direction preserves the first band.
private theorem simultaneous (U W : X M B) (a : Eˣ) :
    ∃ b ∈ D.denseScalars, Band T 2 (translate D (b * a) U.toIntegralLocalTest) ∧
      Band T 2 (translate D b W.toIntegralLocalTest) := by
  obtain ⟨b, hb, hu⟩ := enter_first_band T (translate D a U.toIntegralLocalTest)
  obtain ⟨d, hd, hv⟩ := enter_first_band T W.toIntegralLocalTest
  rw [← translate_mul] at hu
  rcases le_total (Valued.v ((b / d : Eˣ) : E)) 1 with h | h
  · exact ⟨d, hd, shift T U (b*a) (d*a) (by rw [mul_div_mul_right_eq_div]; exact h) hu, hv⟩
  · have hi : Valued.v ((d / b : Eˣ) : E) ≤ 1 := by
      rw [← inv_div, Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_le_one_of_one_le₀ h
    exact ⟨b, hb, hu, shift T W d b hi hv⟩

open scoped Pointwise

private theorem eventually_upper (W : IntegralLocalTest M D.w.w) (h : IsUnit (W.toV D.w.π)) :
    ∀ᶠ n in atTop, Upper T n W := by
  have ho : IsOpen ((h.unit) • (W.test.plus : Set W.test.carrier)) := W.test.isOpen_plus.smul _
  have h0 : (0 : W.test.carrier) ∈ (h.unit) • (W.test.plus : Set W.test.carrier) :=
    ⟨0, W.test.plus.zero_mem, smul_zero _⟩
  filter_upwards [(T.punctured W).isTopologicallyNilpotent.eventually_mem (ho.mem_nhds h0)]
    with n hn
  obtain ⟨b, hb, he⟩ := hn
  exact ⟨b, hb, he.symm⟩

private def Supply (B : Base D) : Prop :=
  ∀ N : ℕ, 1 < N → ∃ r : Radius, Nonempty (Spec B r N)

private theorem eventual (U : X M B) (a : Eˣ) (h : Supply B)
    (hb : Band T 2 (translate D a U.toIntegralLocalTest)) :
    ∀ᶠ n in atTop, Fits B T n (translate D a U.toIntegralLocalTest) := by
  by_cases hg : B.plus = ⊤
  · exact Eventually.of_forall fun _ ↦ ⟨hb, fun hn ↦ (hn hg).elim⟩
  obtain ⟨_, ⟨s⟩⟩ := h 2 (by decide)
  have hu : IsUnit (U.toV D.w.π) :=
    (RingHom.congr_fun U.comm D.w.π) ▸ (s.generic hg).1.map U.coeff
  exact (eventually_upper T (translate D a U.toIntegralLocalTest) hu).mono
    fun _ hn ↦ ⟨hb, fun _ ↦ hn⟩

private theorem cofinal (M : IntegralModel c) (h : Supply B) :
    Nonempty (Chart M B) ∧ Cofinal M B := by
  obtain ⟨t⟩ := towerParameter_nonempty D.w M
  constructor
  · obtain ⟨r, ⟨s⟩⟩ := h 2 (by decide)
    obtain ⟨L⟩ := model_exists s.w r s.v D.w.p
    exact ⟨(s.chart L t).choose⟩
  intro U W a ha
  obtain ⟨b, hb, hu, hw⟩ := simultaneous t U W a
  obtain ⟨n, hn, h₁, h₂⟩ := ((eventually_gt_atTop 1).and
    ((eventual t U _ h hu).and (eventual t W _ h hw))).exists
  obtain ⟨r, ⟨s⟩⟩ := h n hn
  obtain ⟨L⟩ := model_exists s.w r s.v D.w.p
  obtain ⟨C, hc⟩ := s.chart L t
  obtain ⟨j, hj⟩ := hc U _ (D.denseScalars.mul_mem hb ha) h₁
  obtain ⟨k, hk⟩ := hc W _ hb h₂
  exact ⟨C, j, k, by rw [hj, hk]⟩

end

section

/-- Raise a coefficient norm to the power specifying one endpoint. -/
private def weight {R C : Type} [CommRing R] [NormedField C] [IsUltrametricDist C]
    (f : R →+* C) (hf : Function.Injective f) (n : ℕ) (hn : 0 < n) : Weight R where
  v a := ‖f a‖ ^ n
  zero := by rw [map_zero, norm_zero, zero_pow hn.ne']
  pos a ha := pow_pos (norm_pos_iff.mpr (fun h ↦ ha (hf (h.trans (map_zero _).symm)))) _
  one := by rw [map_one, norm_one, one_pow]
  mul a b := by rw [map_mul, norm_mul, mul_pow]
  add a b := by
    rw [map_add]
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) _)
    rcases le_total ‖f a‖ ‖f b‖ with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  neg a := by rw [map_neg, norm_neg]

private theorem supply_norm {C : Type} [NormedField C] [IsUltrametricDist C]
    (f : B.R →+* C) (hf : Function.Injective f) (hc : Continuous f)
    (hp : ∀ a, a ∈ B.plus ↔ ‖f a‖ ≤ 1) (hi : ∀ a, B.ι a ∈ B.plus)
    (ht : Continuous B.ι) (hu : B.plus ≠ ⊤ → IsUnit (B.ι D.w.π))
    (hr : 0 < ‖f (B.ι D.w.π)‖) (hr' : ‖f (B.ι D.w.π)‖ < 1)
    (hd : ∀ (x : B.R) (m : ℕ), ‖f x‖ ≤ ‖f (B.ι D.w.π)‖ ^ m → B.ι D.w.π ^ m ∣ x) :
    Supply B := by
  intro n hn
  let r : Radius := ⟨_, hr, hr'⟩
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  let w := weight f hf 2 (by decide)
  let v := weight f hf n hn'
  have hle : r.val ^ n ≤ r.val ^ 2 :=
    pow_le_pow_of_le_one r.pos.le r.lt.le hn
  refine ⟨r, ⟨⟨w, v, hn, ht, ?_, ?_, max_le le_rfl hle, ?_, ?_, hi, fun hg ↦
    ⟨hu hg, rfl, hle⟩, ?_⟩⟩⟩
  · intro L
    let q : B.R →+* L.A := L.poly.comp singleZeroRingHom
    apply continuous_iff_continuousAt.mpr
    intro x
    have hcont := (hc.sub (continuous_const (y := f x))).norm
    have hl := ((hcont.pow 2).max (hcont.pow n)).tendsto x
    have he : (fun y ↦ dist (q y) (q x)) =
        fun y ↦ max (‖f y - f x‖ ^ 2) (‖f y - f x‖ ^ n) := by
      funext y
      rw [dist_eq_norm, ← map_sub, ← map_sub]
      exact L.coeff_size _
    apply tendsto_iff_dist_tendsto_zero.mpr
    rw [he]
    simpa only [Pi.pow_apply, Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow hn'.ne', max_self] using hl
  · intro x y
    exact (pow_le_pow_iff_left₀ (norm_nonneg (f x)) (norm_nonneg (f y)) hn'.ne').trans
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).symm
  · intro x hx
    exact max_le (pow_le_one₀ (norm_nonneg _) ((hp x).mp hx))
      (pow_le_one₀ (norm_nonneg _) ((hp x).mp hx))
  · intro x hx
    exact (hp x).mpr (le_of_not_gt fun h ↦ (one_lt_pow₀ h hn'.ne').not_ge hx)
  intro x m hx
  have hx' : ‖f x‖ ≤ ‖f (B.ι D.w.π)‖ ^ m := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg hr.le _) (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, mul_comm m, pow_mul]
    exact hx
  obtain ⟨b, hb⟩ := hd x m hx'
  refine ⟨b, (hp _).mpr ?_, hb⟩
  rw [hb, map_mul, map_pow, norm_mul, norm_pow] at hx'
  exact (mul_le_mul_iff_right₀ (pow_pos hr m)).mp (hx'.trans_eq (mul_one _).symm)

end

section

local notation "k" => IsLocalRing.ResidueField V

variable (D)

private theorem pi_zero : IsLocalRing.residue V D.w.π = 0 := by
  have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
  rw [IsLocalRing.residue_eq_zero_iff, hh]
  exact Ideal.mem_span_singleton_self _

private theorem pi_ne : (D.w.π : K) ≠ 0 :=
  Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)

variable {D} (A : ClosureData D)

private theorem pi_pos : 0 < ‖A.inc D.w.π‖ :=
  norm_pos_iff.mpr ((map_ne_zero A.inc).mpr (pi_ne D))

private theorem pi_lt : ‖A.inc D.w.π‖ < 1 := by
  have h : A.red (A.integers D.w.π) = 0 :=
    (RingHom.congr_fun A.residue _).trans
      ((congrArg (algebraMap k (AlgebraicClosure k)) (pi_zero D)).trans (map_zero _))
  have he : (A.integers D.w.π : A.C) = A.inc D.w.π := RingHom.congr_fun A.over _
  rw [← he]
  exact (A.kernel _).mp h

private theorem geometric_supply : Supply (geometric A) := by
  have hu : IsUnit (A.inc D.w.π) := isUnit_iff_ne_zero.mpr ((map_ne_zero A.inc).mpr (pi_ne D))
  exact supply_norm (B := geometric A) (RingHom.id A.C) Function.injective_id continuous_id
    (fun _ ↦ Iff.rfl) (fun x ↦ (A.bounded _).mpr x.property)
    (A.topology.continuous.comp continuous_subtypeVal) (fun _ ↦ hu)
    (pi_pos A) (pi_lt A) (fun _ n _ ↦ (hu.pow n).dvd)

include A in
private theorem generic_supply : Supply (generic D) := by
  have hu : IsUnit (D.w.π : K) := isUnit_iff_ne_zero.mpr (pi_ne D)
  exact supply_norm (B := generic D) A.inc A.inc.injective A.topology.continuous
    (fun x ↦ (A.bounded x).symm) (fun x ↦ x.property) continuous_subtypeVal
    (fun _ ↦ hu) (pi_pos A) (pi_lt A) (fun _ n _ ↦ (hu.pow n).dvd)

include A in
private theorem integral_supply : Supply (integral D) := by
  let f : V →+* A.C := A.inc.comp (D.w.w.adicCompletionIntegers H).subtype
  refine supply_norm (B := integral D) f (A.inc.injective.comp Subtype.val_injective)
    (A.topology.continuous.comp continuous_subtypeVal)
    (fun x ↦ iff_of_true (Subring.mem_top _) ((A.bounded _).mpr x.property))
    (fun _ ↦ Subring.mem_top _) continuous_id (fun h ↦ (h rfl).elim)
    (pi_pos A) (pi_lt A) ?_
  intro x m h
  have hv : Valued.v ((show V from x).val / (D.w.π : K) ^ m) ≤ 1 := by
    apply (A.bounded _).mp
    rw [map_div₀, map_pow, norm_div, norm_pow, div_le_one (pow_pos (pi_pos A) m)]
    exact h
  exact ⟨⟨_, hv⟩, Subtype.ext (mul_div_cancel₀ (show V from x).val (pow_ne_zero m (pi_ne D))).symm⟩

private def trivialWeight (R : Type) [CommRing R] [IsDomain R] : Weight R := by
  classical
  refine { v := fun a ↦ if a = 0 then 0 else 1
           zero := ite_eq_left rfl
           pos := fun x hx ↦ by rw [ite_eq_right hx]; exact zero_lt_one
           one := ite_eq_right one_ne_zero
           mul := ?_
           add := ?_
           neg := fun _ ↦ by simp only [neg_eq_zero] }
  · intro x y
    by_cases hx : x = 0
    · rw [hx, zero_mul, ite_eq_left rfl, zero_mul]
    by_cases hy : y = 0
    · rw [hy, mul_zero, ite_eq_left rfl, mul_zero]
    rw [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy, one_mul]
  · intro x y
    by_cases hx : x = 0
    · subst x
      rw [zero_add]
      exact le_max_right _ _
    apply le_trans _ (le_max_left _ _)
    rw [ite_eq_right hx]
    split
    · exact zero_le_one
    · exact le_rfl

private theorem residue_supply [IsDomain B.R] (hc : Continuous B.ι) (ht : B.topology = ⊥)
    (hp : B.plus = ⊤) (hz : B.ι D.w.π = 0) : Supply B := by
  classical
  intro n hn
  let r : Radius := ⟨1/2, by norm_num, by norm_num⟩
  let w := trivialWeight B.R
  have hmem (a : B.R) : a ∈ B.plus := by rw [hp]; exact Subring.mem_top _
  have he (a : B.R) (ha : a ≠ 0) : w.v a = 1 := ite_eq_right ha
  refine ⟨r, ⟨⟨w, w, hn, hc, ?_, fun _ _ ↦ Iff.rfl, ?_, ?_, fun a _ ↦ hmem a,
    fun _ ↦ hmem _, fun h ↦ (h hp).elim, ?_⟩⟩⟩
  · intro L
    rw [ht]
    exact continuous_bot
  · rw [hz, w.zero, max_self]
    exact sq_nonneg _
  · intro a _
    rw [max_self]
    by_cases h : a = 0
    · rw [h, w.zero]; exact zero_le_one
    exact (he _ h).le
  · intro x m hx
    by_cases hm : m = 0
    · exact ⟨x, hmem _, by rw [hm, pow_zero, one_mul]⟩
    by_cases h : x = 0
    · exact ⟨0, hmem _, by rw [h, mul_zero]⟩
    exact False.elim ((pow_lt_one₀ (sq_nonneg r.val)
      (pow_lt_one₀ r.pos.le r.lt (by decide : 2 ≠ 0)) hm).not_ge ((he x h).symm.trans_le hx))

/-- Paper: Complete IV.1.8.3.1, p. 399, and IV.1.8.4.2, p. 400.
The five coefficient bases admit common connected unit-stable charts. -/
public theorem charts (M : IntegralModel c) (A : ClosureData D) (B : Base D)
    (h : B = geometric A ∨ B = generic D ∨ B = integral D ∨ B = special D ∨ B = geometricSpecial D) :
    Nonempty (Chart M B) ∧ Cofinal M B := by
  apply cofinal M
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact geometric_supply A
  · exact generic_supply A
  · exact integral_supply A
  · have : IsDomain (special D).R := inferInstanceAs (IsDomain k)
    exact residue_supply (B := special D) (continuous_reduction D) rfl rfl (pi_zero D)
  · have : IsDomain (geometricSpecial D).R := inferInstanceAs (IsDomain (AlgebraicClosure k))
    exact residue_supply (B := geometricSpecial D) ((extendSpecial D).cont.comp (reduce D).cont)
      rfl rfl ((congrArg (algebraMap k (AlgebraicClosure k)) (pi_zero D)).trans (map_zero _))

end

end Masullo.PartIV.Chapter1.IntermediateQuotient.Spread
