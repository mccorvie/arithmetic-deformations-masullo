module

public import Mathlib.NumberTheory.Padics.Complex
import Masullo.PartIV.Chapter2.OrdinarySupersingular_Annulus_Imports

/-! Scalar period values for Complete IV.2.9.3, pp. 439–440.

This is an elementary construction over ℂₚ. Write (T,G) for the two evaluations
of a scalar series with φ² = p. To annihilate (z,1) we need two pairs A,B with
T(A) = z⁻¹ G(B) and T(B) = (z/p) G(A). First solve the leading equations
and then correct the errors by p-adically convergent sums of series values.
After rescaling, the simultaneous equations at the change of dominant terms
are x^p − y = X and y^p − x = Y.

The construction does not assume any description of the sections on a LegCurve.
Realizing the scalar values by sections is a separate analytic input. -/

noncomputable section
namespace Masullo.PartIV.Shtukas.Annulus

open IsUltrametricDist Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℂ_[p]
local notation "P" => ‖(p : K)‖

private theorem sub_lt {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_neg]))

private theorem norm_match {x y : K} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h' := norm_add_le_max (x - y) y
  rw [sub_add_cancel, max_eq_right h.le] at h'
  exact le_antisymm h' (le_of_not_gt fun hl =>
    (sub_lt hl h).not_ge (by rw [sub_sub_cancel]))

private theorem hp : 1 < p := (Fact.out : p.Prime).one_lt
private theorem hp₀ : 0 < p := (Fact.out : p.Prime).pos
private theorem pp : 0 < P := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (hp₀ (p := p)).ne')

private theorem prime_small : P < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K)]
  exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one

-- At a change of the dominant terms both coordinates have to be corrected at once.
open Polynomial in
private theorem coupled_roots (X₀ Y₀ : K) :
    ∃ x y : K, x ^ p - y = X₀ ∧ y ^ p - x = Y₀ := by
  let F : K[X] := (X ^ p - C X₀) ^ p - X - C Y₀
  have hd : (X : K[X]).natDegree < ((X ^ p - C X₀) ^ p).natDegree := by
    rw [natDegree_X, natDegree_pow, natDegree_X_pow_sub_C]
    exact one_lt_mul_of_lt_of_le hp hp.le
  have h : F.degree ≠ 0 := by
    intro he
    have hh := natDegree_eq_of_degree_eq_some he
    simp only [F, natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt hd] at hh
    rw [hh] at hd
    exact Nat.not_lt_zero _ hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ h
  refine ⟨x, x ^ p - X₀, sub_sub_cancel _ _, ?_⟩
  simpa only [IsRoot.def, F, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hx

private theorem root_bound {x y : K} {R S : ℝ} (hR : 1 ≤ R)
    (hS : S ≤ R ^ p) (hx : ‖x ^ p - y‖ ≤ R) (hy : ‖y ^ p - x‖ ≤ S) :
    ‖x‖ ^ p ≤ R := by
  by_contra! h
  have hxy := norm_add_le_max (x ^ p - y) y
  rw [sub_add_cancel, norm_pow] at hxy
  replace hxy := (le_max_iff.mp hxy).resolve_left (not_le.mpr (hx.trans_lt h))
  have hyR := lt_of_lt_of_le h hxy
  have hh : ‖x‖ ≤ ‖y‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (hp₀ (p := p)).ne').mp
    exact hxy.trans (le_self_pow₀ (hR.trans hyR.le) (hp₀ (p := p)).ne')
  have hyx := norm_add_le_max (y ^ p - x) x
  rw [sub_add_cancel, norm_pow] at hyx
  exact (max_lt (hy.trans_lt (hS.trans_lt (pow_lt_pow_left₀ hyR (by linarith) (hp₀ (p := p)).ne')))
    (hh.trans_lt (lt_self_pow₀ (hR.trans_lt hyR) hp))).not_ge hyx

private def ratio (p : ℕ) (a : ℝ) := a / a ^ p

-- The radii a,b are the sizes of the two leading terms.
private structure Radii (p : ℕ) [Fact p.Prime] (a b : ℝ) : Prop where
  pos : 0 < a
  small : a < 1
  inner : b ^ p < a
  balance : ‖(p : ℂ_[p])‖ * b * a = a ^ p * b ^ p

private theorem Radii.large {a b : ℝ} (h : Radii p a b) : 1 < ratio p a := by
  rw [ratio, one_lt_div (pow_pos h.pos _)]
  exact pow_lt_self_of_lt_one₀ h.pos h.small hp

private theorem Radii.separate {a b : ℝ} (h : Radii p a b) (k : Radii p b a) :
    ratio p a < ratio p b ^ p := by
  have he (x : ℝ) (hx : 0 < x) : ratio p x = (x ^ (p - 1))⁻¹ := by
    rw [ratio, show x ^ p = x * x ^ (p - 1) by rw [← pow_succ', Nat.sub_add_cancel hp₀]]
    field_simp
  rw [he a h.pos, he b k.pos, inv_pow, ← pow_mul, mul_comm (p - 1), pow_mul]
  exact (inv_lt_inv₀ (pow_pos h.pos _) (pow_pos (pow_pos k.pos _) _)).mpr
    (pow_lt_pow_left₀ h.inner (pow_pos k.pos _).le (Nat.sub_ne_zero_of_lt hp))

private def rad (p : ℕ) (a t : ℝ) := a ^ p * ratio p a ^ t

private theorem Radii.rad_cont {a b : ℝ} (h : Radii p a b) {t : ℝ} :
    ContinuousAt (rad p a) t :=
  continuousAt_const.mul (Real.continuousAt_const_rpow (zero_lt_one.trans h.large).ne')

private theorem Radii.rad_one {a b : ℝ} (h : Radii p a b) : rad p a 1 = a := by
  rw [rad, Real.rpow_one, ratio, mul_div_cancel₀ _ (pow_pos h.pos _).ne']

private theorem Radii.rad_small {a b t : ℝ} (h : Radii p a b) (ht : t < 1) :
    rad p a t < a := by
  exact (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h.large ht)
    (pow_pos h.pos _)).trans_eq h.rad_one

private theorem Radii.rad_lower {a b t : ℝ} (h : Radii p a b) (ht : 0 ≤ t) :
    a ^ p ≤ rad p a t := le_mul_of_one_le_right (pow_pos h.pos _).le
      (Real.one_le_rpow h.large.le ht)

private theorem Radii.rad_ratio {a b t : ℝ} (h : Radii p a b) (k : Radii p b a)
    (ht : 0 ≤ t) : ratio p b ^ t ≤ (ratio p a ^ t) ^ p := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans h.large.le), mul_comm t,
    Real.rpow_natCast_mul (zero_le_one.trans h.large.le)]
  exact Real.rpow_le_rpow (zero_le_one.trans k.large.le) (k.separate h).le ht

private theorem Radii.rad_cross {a b t c : ℝ} (h : Radii p a b) (k : Radii p b a)
    (hc : c * b ^ p = a) (ht : t < 1) : c * rad p b t ^ p < rad p a t := by
  have he (x y : ℝ) (hx : Radii p x y) :
      rad p x t = x / ratio p x ^ (1 - t) := by
    rw [Real.rpow_sub (zero_lt_one.trans hx.large), Real.rpow_one, div_div_eq_mul_div,
      rad, ratio]
    have := hx.pos
    field_simp
  rw [he _ _ h, he _ _ k, div_pow, ← mul_div_assoc, hc,
    ← Real.rpow_mul_natCast (zero_le_one.trans k.large.le), mul_comm (1 - t),
    Real.rpow_natCast_mul (zero_le_one.trans k.large.le)]
  exact div_lt_div_of_pos_left h.pos (Real.rpow_pos_of_pos (zero_lt_one.trans h.large) _)
    (Real.rpow_lt_rpow (zero_le_one.trans h.large.le) (h.separate k) (sub_pos.mpr ht))

private structure Side (c u v : K) : Prop where
  radii : Radii p ‖u‖ ‖v‖
  top : c * v ^ p = u
  base : c * ((p : K) * v) = u ^ p

variable {c d u v : ℂ_[p]}

private theorem Side.top_norm (h : Side c u v) : ‖c‖ * ‖v‖ ^ p = ‖u‖ := by
  rw [← norm_pow, ← norm_mul, h.top]

private theorem Side.base_norm (h : Side c u v) : ‖c‖ * (P * ‖v‖) = ‖u‖ ^ p := by
  rw [← norm_mul, ← norm_mul, h.base, norm_pow]

private theorem normalized_bound (h : Side c u v) {X : K} {t : ℝ}
    (hx : ‖X‖ ≤ rad p ‖u‖ t) : ‖X / u ^ p‖ ≤ ratio p ‖u‖ ^ t := by
  rwa [norm_div, norm_pow, div_le_iff₀ (pow_pos h.radii.pos _), mul_comm]

private theorem solve_terms (h : Side c u v) (k : Side d v u)
    {X Y : K} {t : ℝ} (ht : 0 ≤ t)
    (hx : ‖X‖ ≤ rad p ‖u‖ t) (hy : ‖Y‖ ≤ rad p ‖v‖ t) :
    ∃ x y : K, ‖x‖ ^ p ≤ rad p ‖u‖ t ∧ ‖y‖ ^ p ≤ rad p ‖v‖ t ∧
      x ^ p - c * ((p : K) * y) = X ∧ y ^ p - d * ((p : K) * x) = Y := by
  obtain ⟨x, y, he, hf⟩ := coupled_roots (X / u ^ p) (Y / v ^ p)
  have hx' := normalized_bound h hx
  have hy' := normalized_bound k hy
  rw [← he] at hx'
  rw [← hf] at hy'
  refine ⟨u * x, v * y, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (root_bound (Real.one_le_rpow h.radii.large.le ht)
      (h.radii.rad_ratio k.radii ht) hx' hy') (by positivity)
  · rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (root_bound (Real.one_le_rpow k.radii.large.le ht)
      (k.radii.rad_ratio h.radii ht) hy' hx') (by positivity)
  · rw [mul_pow, ← mul_assoc (p : K), ← mul_assoc c, h.base, ← mul_sub, he,
      mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.mp h.radii.pos))]
  · rw [mul_pow, ← mul_assoc (p : K), ← mul_assoc d, k.base, ← mul_sub, hf,
      mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.mp k.radii.pos))]

variable {S T : AddSubgroup (ℂ_[p] × ℂ_[p])}

private def Approx (S : AddSubgroup (K × K)) (a : ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x : K, ‖x‖ ^ p ≤ a →
    ∃ A ∈ S, ‖A.1 - x ^ p‖ ≤ q * max (‖x‖ ^ p) (a ^ p) ∧
      ‖A.2 - (p : K) * x - (x ^ p) ^ p‖ ≤ q * (P * a)

private theorem Radii.near {a b t : ℝ} (h : Radii p a b) (k : Radii p b a)
    (ht : 0 ≤ t) (ht' : t < 1) {q : ℝ} (hq : q < 1) {e : ℝ}
    (he : e * a ^ p = b) :
    ∀ᶠ s in 𝓝 t, q * rad p a s < rad p a t ∧ e * rad p a s ^ p < rad p b t := by
  have hp' := (pow_pos h.pos p).trans_le (h.rad_lower ht)
  exact ((continuousAt_const.mul h.rad_cont).eventually_lt continuousAt_const
    (mul_lt_of_lt_one_left hp' hq)).and
    ((continuousAt_const.mul (h.rad_cont.pow p)).eventually_lt continuousAt_const
      (k.rad_cross h he ht'))

-- Improve a residue error, allowing the old bound to vary in a neighbourhood of t.
private theorem improve (h : Side c u v) (k : Side d v u)
    (A₀ : Approx S ‖u‖) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ᶠ s in 𝓝 t, 0 ≤ s → ∀ x : K, ‖x‖ ^ p ≤ rad p ‖u‖ s →
      ∃ A ∈ S, ‖A.1‖ < ‖u‖ ∧ ‖A.1 - x ^ p‖ < rad p ‖u‖ t ∧
        ‖d * (A.2 - (p : K) * x)‖ < rad p ‖v‖ t := by
  obtain ⟨q, hq, hq', lift⟩ := A₀
  filter_upwards [eventually_lt_nhds ht', h.radii.near k.radii ht ht' hq' k.top_norm]
    with s hs hn
  intro hs₀ x hx
  have hsmall := hx.trans_lt (h.radii.rad_small hs)
  obtain ⟨A, hA, h₁, h₂⟩ := lift x hsmall.le
  have he := (h₁.trans (mul_le_mul_of_nonneg_left
    (max_le hx (h.radii.rad_lower hs₀)) hq.le)).trans_lt hn.1
  refine ⟨A, hA, ?_, he, ?_⟩
  · have hj := norm_add_le_max (A.1 - x ^ p) (x ^ p)
    rw [sub_add_cancel, norm_pow] at hj
    exact hj.trans_lt (max_lt (he.trans (h.radii.rad_small ht')) hsmall)
  · have hb : ‖d * (A.2 - (p : K) * x - (x ^ p) ^ p)‖ < rad p ‖v‖ t := by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left h₂ (norm_nonneg d)).trans_lt ?_
      rw [mul_left_comm, k.base_norm]
      exact (mul_lt_of_lt_one_left (pow_pos k.radii.pos _) hq').trans_le (k.radii.rad_lower ht)
    have hc : ‖d * (x ^ p) ^ p‖ < rad p ‖v‖ t := by
      rw [norm_mul, norm_pow, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _)
        (norm_nonneg d)).trans_lt hn.2
    rw [mul_sub] at hb
    have hj := norm_add_le_max _ _ |>.trans_lt (max_lt hb hc)
    rwa [sub_add_cancel] at hj

private def err (c X : K) (A B : K × K) := X - (A.1 - c * B.2)

private theorem err_improves {X x y : K} {A B A' B' : K × K} {r : ℝ}
    (he : x ^ p - c * ((p : K) * y) = err c X A B)
    (hA : ‖A'.1 - x ^ p‖ < r) (hB : ‖c * (B'.2 - (p : K) * y)‖ < r) :
    ‖err c X (A + A') (B + B')‖ < r := by
  have h : err c X (A + A') (B + B') =
      c * (B'.2 - (p : K) * y) - (A'.1 - x ^ p) := by
    simp only [err, Prod.fst_add, Prod.snd_add] at he ⊢
    linear_combination -he
  rw [h]
  exact sub_lt hB hA

-- Interpolate from (‖u‖, ‖v‖) at t = 1 to (‖u‖^p, ‖v‖^p) at t = 0.
-- If the infimum of attainable parameters were positive, the improvement
-- estimate near that infimum would give an attainable smaller parameter.
private theorem lower_radius (h : Side c u v) (k : Side d v u)
    (hA : Approx S ‖u‖) (hB : Approx T ‖v‖)
    {X Y : K} (hx : ‖X‖ < ‖u‖) (hy : ‖Y‖ < ‖v‖) :
    ∃ A ∈ S, ∃ B ∈ T, ‖A.1‖ < ‖u‖ ∧ ‖B.1‖ < ‖v‖ ∧
      ‖err c X A B‖ < ‖u‖ ^ p ∧ ‖err d Y B A‖ < ‖v‖ ^ p := by
  let I := {t : ℝ | 0 ≤ t ∧ ∃ A ∈ S, ∃ B ∈ T, ‖A.1‖ < ‖u‖ ∧ ‖B.1‖ < ‖v‖ ∧
    ‖err c X A B‖ ≤ rad p ‖u‖ t ∧ ‖err d Y B A‖ ≤ rad p ‖v‖ t}
  have start : ∃ t ∈ I, t < 1 := by
    have hx' := continuousAt_const.eventually_lt (h.radii.rad_cont (t := 1))
      (hx.trans_eq h.radii.rad_one.symm)
    have hy' := continuousAt_const.eventually_lt (k.radii.rad_cont (t := 1))
      (hy.trans_eq k.radii.rad_one.symm)
    obtain ⟨t, ht, ht₀, hx₀, hy₀⟩ := (eventually_mem_nhdsWithin.and
      (((eventually_gt_nhds zero_lt_one).and (hx'.and hy')).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio 1)))).exists
    refine ⟨t, ⟨ht₀.le, 0, S.zero_mem, 0, T.zero_mem, ?_⟩, ht⟩
    simpa only [err, Prod.fst_zero, Prod.snd_zero, norm_zero, mul_zero, sub_zero]
      using And.intro h.radii.pos ⟨k.radii.pos, hx₀.le, hy₀.le⟩
  obtain ⟨t₀, ht₀, ht₁⟩ := start
  have hn : I.Nonempty := ⟨t₀, ht₀⟩
  have hb : BddBelow I := ⟨0, fun _ h' => h'.1⟩
  let t := sInf I
  have ht : 0 ≤ t := le_csInf hn fun _ h' => h'.1
  have ht' : t < 1 := (csInf_le hb ht₀).trans_lt ht₁
  have hc := mem_closure_iff_frequently.mp (csInf_mem_closure hn hb)
  obtain ⟨s, ⟨hs, A, ha, B, hb', ha₀, hb₀, hx', hy'⟩, la, lb⟩ :=
    (hc.and_eventually ((improve h k hA ht ht').and (improve k h hB ht ht'))).exists
  obtain ⟨x, y, h₁, h₂, he, hf⟩ := solve_terms h k hs hx' hy'
  obtain ⟨a, ha', ha₁, ea, fa⟩ := la hs x h₁
  obtain ⟨b, hb'', hb₁, eb, fb⟩ := lb hs y h₂
  have ea' := err_improves he ea fb
  have eb' := err_improves hf eb fa
  have ha₂ : ‖(A + a).1‖ < ‖u‖ := (norm_add_le_max _ _).trans_lt (max_lt ha₀ ha₁)
  have hb₂ : ‖(B + b).1‖ < ‖v‖ := (norm_add_le_max _ _).trans_lt (max_lt hb₀ hb₁)
  have ht₀ : t = 0 := by
    by_contra! hne
    have he' := continuousAt_const.eventually_lt h.radii.rad_cont ea'
    have hf' := continuousAt_const.eventually_lt k.radii.rad_cont eb'
    obtain ⟨r, hr, hr₀, er, fr⟩ := (eventually_mem_nhdsWithin.and
      (((eventually_gt_nhds (lt_of_le_of_ne ht (Ne.symm hne))).and (he'.and hf')).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio t)))).exists
    exact (not_le.mpr (show r < t from hr)) (csInf_le hb
      ⟨hr₀.le, _, S.add_mem ha ha', _, T.add_mem hb' hb'', ha₂, hb₂, er.le, fr.le⟩)
  refine ⟨_, S.add_mem ha ha', _, T.add_mem hb' hb'', ha₂, hb₂, ?_⟩
  simpa only [ht₀, rad, Real.rpow_zero, mul_one] using And.intro ea' eb'

private def turn (A : K × K) : K × K := (A.2, (p : K) * A.1)

private theorem snd_small (h : Side c u v) {X : K} {A B : K × K}
    (hx : ‖X‖ < ‖u‖) (ha : ‖A.1‖ < ‖u‖) (he : ‖err c X A B‖ < ‖u‖ ^ p) :
    ‖B.2‖ < ‖v‖ ^ p := by
  have hl := sub_lt ha (sub_lt hx (he.trans (pow_lt_self_of_lt_one₀
    h.radii.pos h.radii.small hp)))
  rw [err, sub_sub_cancel, sub_sub_cancel, norm_mul, ← h.top_norm] at hl
  exact lt_of_mul_lt_mul_left hl (norm_nonneg c)

private theorem flip_error
    (hcd : c * (p : K) * d = 1) {X : K} {A B : K × K} :
    ∃ Z : K, err c X A B = -(c * (p : K)) * Z ∧
      ∀ C D : K × K, err c X (A + turn D) (B + turn C) =
        -(c * (p : K)) * err d Z C D := by
  have hn : c * (p : K) ≠ 0 := left_ne_zero_of_mul_eq_one hcd
  let Z := err c X A B / -(c * (p : K))
  have hz : err c X A B = -(c * (p : K)) * Z := (mul_div_cancel₀ _ (neg_ne_zero.mpr hn)).symm
  refine ⟨Z, hz, fun C D => ?_⟩
  simp only [turn, err, Prod.fst_add, Prod.snd_add] at hz ⊢
  linear_combination hz + D.2 * hcd

private theorem first_pass (h : Side c u v) (k : Side d v u)
    (hA : Approx S ‖u‖) (hB : Approx T ‖v‖)
    {X Y : K} (hx : ‖X‖ < ‖u‖) (hy : ‖Y‖ < ‖v‖) :
    ∃ A ∈ S, ∃ B ∈ T, ‖A.1‖ < ‖u‖ ∧ ‖B.1‖ < ‖v‖ ∧
      ‖A.2‖ < ‖u‖ ^ p ∧ ‖B.2‖ < ‖v‖ ^ p ∧
      ‖err c X A B‖ < ‖u‖ ^ p ∧ ‖err d Y B A‖ < ‖v‖ ^ p := by
  obtain ⟨A, ha, B, hb, ha₀, hb₀, e, f⟩ := lower_radius h k hA hB hx hy
  exact ⟨A, ha, B, hb, ha₀, hb₀, snd_small k hy hb₀ f, snd_small h hx ha₀ e, e, f⟩

private theorem pair_ultra : IsUltrametricDist (K × K) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add]
  exact max_le ((norm_add_le_max _ _).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((norm_add_le_max _ _).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

private theorem rotated_norm {a b : ℝ} (h : Radii p a b)
    {A B : K × K} (ha : ‖A.1‖ < a) (ha' : ‖A.2‖ < a ^ p)
    (hb : ‖B.1‖ < a) (hb' : ‖B.2‖ < a ^ p) : ‖A + turn B‖ < a := by
  have hs := pow_lt_self_of_lt_one₀ h.pos h.small (hp (p := p))
  let := pair_ultra (p := p)
  apply (norm_add_le_max _ _).trans_lt
  rw [Prod.norm_def, Prod.norm_def, turn, norm_mul]
  exact max_lt (max_lt ha (ha'.trans hs)) (max_lt (hb'.trans hs)
    ((mul_le_of_le_one_left (norm_nonneg _) prime_small.le).trans_lt hb))

-- A second pass with the coordinates exchanged and Frobenius applied
-- multiplies both original radii by |p|.
private theorem shrink (h : Side c u v) (k : Side d v u)
    (hcd : c * (p : K) * d = 1)
    (hA : Approx S ‖u‖) (hB : Approx T ‖v‖)
    (hs : ∀ A ∈ S, turn A ∈ S) (ht : ∀ B ∈ T, turn B ∈ T)
    {X Y : K} (hx : ‖X‖ < ‖u‖) (hy : ‖Y‖ < ‖v‖) :
    ∃ A ∈ S, ∃ B ∈ T, ‖A‖ < ‖u‖ ∧ ‖B‖ < ‖v‖ ∧
      ‖err c X A B‖ < P * ‖u‖ ∧ ‖err d Y B A‖ < P * ‖v‖ := by
  obtain ⟨A, ha, B, hb, ha₀, hb₀, ha₁, hb₁, ea, eb⟩ := first_pass h k hA hB hx hy
  obtain ⟨Z, hz, hZ⟩ := flip_error hcd (X := X) (A := A) (B := B)
  have hdc : d * (p : K) * c = 1 := by rw [mul_comm, mul_comm d, ← mul_assoc, hcd]
  obtain ⟨W, hw, hW⟩ := flip_error hdc (X := Y) (A := B) (B := A)
  rw [hz, norm_mul, norm_neg, norm_mul, ← h.base_norm, ← mul_assoc] at ea
  rw [hw, norm_mul, norm_neg, norm_mul, ← k.base_norm, ← mul_assoc] at eb
  obtain ⟨C, hc, D, hd, hc₀, hd₀, hc₁, hd₁, ec, ed⟩ := first_pass k h hB hA
    (lt_of_mul_lt_mul_left ea (by positivity)) (lt_of_mul_lt_mul_left eb (by positivity))
  refine ⟨_, S.add_mem ha (hs _ hd), _, T.add_mem hb (ht _ hc),
    rotated_norm h.radii ha₀ ha₁ hd₀ hd₁, rotated_norm k.radii hb₀ hb₁ hc₀ hc₁, ?_, ?_⟩
  · rw [hZ, norm_mul, norm_neg, norm_mul, mul_comm ‖c‖, mul_assoc, ← h.top_norm]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ec
      (norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one (show c * ((p : K) * d) = 1 by
        rw [← mul_assoc, hcd])))) pp
  · rw [hW, norm_mul, norm_neg, norm_mul, mul_comm ‖d‖, mul_assoc, ← k.top_norm]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ed
      (norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one hcd))) pp

private theorem converge {a : ℝ} (ha : 0 < a)
    (A : ℕ → K × K) (hz : A 0 = 0)
    (hd : ∀ n, ‖A (n+1) - A n‖ < P ^ n * a) :
    ∃ B, ‖B‖ < a ∧ Tendsto A atTop (𝓝 B) := by
  let := pair_ultra (p := p)
  have h : CauchySeq A := by
    apply cauchySeq_of_le_geometric P a prime_small
    intro n
    rw [dist_comm, dist_eq_norm, mul_comm]
    exact (hd n).le
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete h
  have hA (n : ℕ) : ‖A n‖ < a := by
    induction n with
    | zero => rwa [hz, norm_zero]
    | succ n ih =>
      have hu := (hd n).trans_le (mul_le_of_le_one_left ha.le
        (pow_le_one₀ (norm_nonneg _) prime_small.le))
      have ht := (norm_add_le_max _ _).trans_lt (max_lt hu ih)
      rwa [sub_add_cancel] at ht
  refine ⟨B, ?_, hB⟩
  simpa only [Metric.mem_ball, dist_zero_right] using
    (isClosed_ball (0 : K × K) a).mem_of_tendsto hB (Eventually.of_forall fun n =>
      show A n ∈ Metric.ball 0 a by simpa only [Metric.mem_ball, dist_zero_right] using hA n)

private theorem limit_eq {A B : ℕ → K × K} {a b : K × K} {X : K} (u : K)
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (he : ∀ n, ‖err c X (A n) (B n)‖ < P ^ n * ‖u‖) :
    err c X a b = 0 := by
  have hl : Tendsto (fun n => err c X (A n) (B n)) atTop (𝓝 (err c X a b)) :=
    tendsto_const_nhds.sub ((continuous_fst.tendsto a |>.comp ha).sub (tendsto_const_nhds.mul
      ((continuous_snd.tendsto b).comp hb)))
  apply norm_eq_zero.mp
  refine tendsto_nhds_unique hl.norm
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (he n).le) ?_)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (prime_small (p := p))).mul_const ‖u‖

private theorem scale_error (n : ℕ) (X : K) (A B a b : K × K) :
    err c X (A + (p ^ n : ℕ) • a) (B + (p ^ n : ℕ) • b) =
      (p : K) ^ n * err c (err c X A B / (p : K) ^ n) a b := by
  have hn := pow_ne_zero n (norm_pos_iff.mp (pp (p := p)))
  simp only [err, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  rw [mul_sub, mul_div_cancel₀ _ hn]
  ring

private theorem divide_bound {X u : K} {n : ℕ} (h : ‖X‖ < P ^ n * ‖u‖) :
    ‖X / (p : K) ^ n‖ < ‖u‖ := by
  rwa [norm_div, norm_pow, div_lt_iff₀ (pow_pos pp _), mul_comm]

private theorem scaled_dist (n : ℕ) {A : K × K} {u : K} (B : K × K) (h : ‖A‖ < ‖u‖) :
    ‖B + (p ^ n : ℕ) • A - B‖ < P ^ n * ‖u‖ := by
  rw [add_sub_cancel_left, Prod.norm_def, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_mul, norm_pow,
    ← mul_max_of_nonneg _ _ (pow_nonneg (norm_nonneg _) _)]
  exact mul_lt_mul_of_pos_left h (pow_pos pp _)

-- Retain a coefficient for each correction. The successive differences
-- then lift to p-adically small elements in the Witt ring.
private def expansion (p : ℕ) [Fact p.Prime] (S : AddSubgroup (ℂ_[p] × ℂ_[p]))
    (a : ℂ_[p] × ℂ_[p]) : Prop :=
  ∃ u : ℕ → ℂ_[p] × ℂ_[p], u 0 ∈ S ∧ Tendsto u atTop (𝓝 a) ∧
    ∀ n, ∃ v ∈ S, u (n+1) - u n = (p ^ n : ℕ) • v

private theorem expansion_sub {a b : K × K} (ha : a ∈ S) (hb : expansion p S b) :
    expansion p S (a - b) := by
  obtain ⟨w, h₀, hw, hs⟩ := hb
  refine ⟨fun n => a - w n, S.sub_mem ha h₀, tendsto_const_nhds.sub hw, fun n => ?_⟩
  obtain ⟨v, hv, he⟩ := hs n
  refine ⟨-v, S.neg_mem hv, ?_⟩
  rw [smul_neg, ← he, neg_sub, sub_sub_sub_cancel_left]

-- Iterate the two passes, rescaling the residuals by p⁻ⁿ. The open balls
-- are closed in the ultrametric topology, so the limits retain the bounds.
private theorem correct (h : Side c u v) (k : Side d v u)
    (hcd : c * (p : K) * d = 1)
    (hA : Approx S ‖u‖) (hB : Approx T ‖v‖)
    (hs : ∀ A ∈ S, turn A ∈ S) (ht : ∀ B ∈ T, turn B ∈ T)
    {X Y : K} (hx : ‖X‖ < ‖u‖) (hy : ‖Y‖ < ‖v‖) :
    ∃ A B, expansion p S A ∧ expansion p T B ∧ ‖A‖ < ‖u‖ ∧ ‖B‖ < ‖v‖ ∧
      err c X A B = 0 ∧ err d Y B A = 0 := by
  let L (n : ℕ) := {w : (K × K) × (K × K) //
    ‖err c X w.1 w.2‖ < P ^ n * ‖u‖ ∧ ‖err d Y w.2 w.1‖ < P ^ n * ‖v‖}
  have step (n : ℕ) (w : L n) : ∃ w' : L (n+1),
      ‖w'.val.1 - w.val.1‖ < P ^ n * ‖u‖ ∧ ‖w'.val.2 - w.val.2‖ < P ^ n * ‖v‖ ∧
      (∃ x ∈ S, w'.val.1 - w.val.1 = (p ^ n : ℕ) • x) ∧
      (∃ y ∈ T, w'.val.2 - w.val.2 = (p ^ n : ℕ) • y) := by
    obtain ⟨A, ha, B, hb, ha', hb', ea, eb⟩ := shrink h k hcd hA hB hs ht
      (divide_bound w.prop.1) (divide_bound w.prop.2)
    refine ⟨⟨(w.val.1 + (p ^ n : ℕ) • A, w.val.2 + (p ^ n : ℕ) • B), ?_, ?_⟩,
      scaled_dist n _ ha', scaled_dist n _ hb', ⟨A, ha, add_sub_cancel_left _ _⟩,
      ⟨B, hb, add_sub_cancel_left _ _⟩⟩
    · dsimp only
      rw [scale_error, norm_mul, norm_pow, pow_succ, mul_assoc]
      exact mul_lt_mul_of_pos_left ea (pow_pos pp _)
    · dsimp only
      rw [scale_error, norm_mul, norm_pow, pow_succ, mul_assoc]
      exact mul_lt_mul_of_pos_left eb (pow_pos pp _)
  choose f hf using step
  let w₀ : L 0 := ⟨(0,0), by
    simpa only [err, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, pow_zero, one_mul]
      using And.intro hx hy⟩
  let w : ∀ n, L n := Nat.rec w₀ f
  obtain ⟨A, ha', ta⟩ := converge h.radii.pos (fun n => (w n).val.1) rfl
    (fun n => (hf n (w n)).1)
  obtain ⟨B, hb', tb⟩ := converge k.radii.pos (fun n => (w n).val.2) rfl
    (fun n => (hf n (w n)).2.1)
  exact ⟨A, B, ⟨_, S.zero_mem, ta, fun n => (hf n (w n)).2.2.1⟩,
    ⟨_, T.zero_mem, tb, fun n => (hf n (w n)).2.2.2⟩, ha', hb',
    limit_eq u ta tb (fun n => (w n).prop.1), limit_eq v tb ta (fun n => (w n).prop.2)⟩

private theorem Radii.factor {a b : ℝ} (h : Radii p a b) (k : Radii p b a) :
    P = (a * b) ^ (p - 1) := by
  apply mul_left_cancel₀ (mul_pos h.pos k.pos).ne'
  rw [← pow_succ', Nat.sub_add_cancel hp₀, mul_pow, ← h.balance]
  ring

private theorem Radii.middle {a b : ℝ} (h : Radii p a b) (k : Radii p b a) :
    P ^ p < a ^ (p * p - 1) ∧ a ^ (p * p - 1) < P := by
  have hi : p * p - 1 = (p + 1) * (p - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  rw [h.factor k, hi, pow_mul, pow_succ, ← pow_mul, mul_comm (p - 1), pow_mul, mul_pow]
  have hl : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp
  exact ⟨pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h.inner (pow_pos h.pos _))
    (mul_pos (pow_pos h.pos _) (pow_pos k.pos _)).le hl,
    pow_lt_pow_left₀ ((mul_lt_mul_of_pos_right k.inner h.pos).trans_eq (mul_comm _ _))
      (mul_pos (pow_pos h.pos _) h.pos).le hl⟩

private theorem Radii.prime_lt {a b : ℝ} (h : Radii p a b) (k : Radii p b a) :
    P < a := by
  rw [h.factor k]
  have hl := mul_lt_of_lt_one_right h.pos k.small
  exact (pow_le_of_le_one (mul_pos h.pos k.pos).le (hl.trans h.small).le
    (Nat.sub_ne_zero_of_lt hp)).trans_lt hl

-- Whenever an orbit starts with a strictly dominant term, produce that term
-- and its p-th power simultaneously up to strictly smaller errors.
private theorem start (h : Side c u v) (k : Side d v u)
    (ap : Approx S ‖u‖) :
    ∃ A ∈ S, ‖A.1 - u‖ < ‖u‖ ∧ ‖A.2 - u ^ p‖ < ‖u‖ ^ p := by
  obtain ⟨q, _, hq, lift⟩ := ap
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (hp₀ (p := p))
  have hw' : ‖w‖ ^ p = ‖u‖ := by rw [← norm_pow, hw]
  obtain ⟨A, ha, e, f⟩ := lift w hw'.le
  rw [hw, hw', max_eq_left (pow_lt_self_of_lt_one₀ h.radii.pos h.radii.small hp).le] at e
  have hm : P * ‖w‖ < ‖u‖ ^ p := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (hp₀ (p := p)).ne').mp
    rw [mul_pow, hw', ← pow_mul]
    have hpp : 1 ≤ p * p := Nat.mul_pos hp₀ hp₀
    have hh := mul_lt_mul_of_pos_right (h.radii.middle k.radii).1 h.radii.pos
    rwa [← pow_succ, Nat.sub_add_cancel hpp] at hh
  have hwu : ‖u‖ ≤ ‖w‖ := by
    conv_lhs => rw [← hw']
    exact pow_le_of_le_one (norm_nonneg _)
      (((pow_lt_one_iff_of_nonneg (norm_nonneg w) (hp₀ (p := p)).ne').mp
        (hw'.trans_lt h.radii.small)).le) (hp₀ (p := p)).ne'
  refine ⟨A, ha, e.trans_lt (mul_lt_of_lt_one_left h.radii.pos hq), ?_⟩
  rw [hw, sub_right_comm] at f
  have hh := f.trans_lt (((mul_lt_of_lt_one_left (mul_pos pp h.radii.pos) hq).trans_le
    (mul_le_mul_of_nonneg_left hwu pp.le)).trans hm)
  have he : ‖(p : K) * w‖ < ‖u‖ ^ p := by rwa [norm_mul]
  have h' := (norm_add_le_max _ _).trans_lt (max_lt hh he)
  rwa [sub_add_cancel] at h'

private theorem initial_err (h : Side c u v) {A B : K × K}
    (ha : ‖A.1 - u‖ < ‖u‖) (hb : ‖B.2 - v ^ p‖ < ‖v‖ ^ p) :
    ‖A.1 - c * B.2‖ < ‖u‖ := by
  have hc : ‖c * (B.2 - v ^ p)‖ < ‖u‖ := by
    rw [norm_mul, ← h.top_norm]
    have hh : ‖c‖ ≠ 0 := left_ne_zero_of_mul (h.top_norm.trans_ne h.radii.pos.ne')
    exact mul_lt_mul_of_pos_left hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh))
  rw [mul_sub, h.top] at hc
  simpa only [sub_sub_sub_cancel_right] using sub_lt ha hc

-- The leading terms satisfy v^p = z u and p v = z u^p. Eliminate v to
-- obtain a single equation of degree p² − 1.
private theorem sides (z : K) (hz : P < ‖z‖) (hz' : ‖z‖ < 1) :
    ∃ u v : K, Side z⁻¹ u v ∧ Side (z / (p : K)) v u := by
  have hn := norm_pos_iff.mp (pp.trans hz)
  have hp' := norm_pos_iff.mp (pp (p := p))
  let d := z / (p : K)
  have hd : d ≠ 0 := div_ne_zero hn hp'
  have hpp : 1 < p * p := one_lt_mul_of_lt_of_le hp hp.le
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z / d ^ p) (Nat.sub_pos_of_lt hpp)
  have hu' : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.sub_pos_of_lt hpp).ne'] at hu
    exact (div_ne_zero hn (pow_ne_zero p hd)) hu.symm
  let v := d * u ^ p
  have hv : v ≠ 0 := mul_ne_zero hd (pow_ne_zero _ hu')
  have hv' : v ^ p = z * u := by
    rw [show v = d * u ^ p from rfl, mul_pow, ← pow_mul, ← Nat.sub_add_cancel hpp.le, pow_succ, hu,
      ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hd)]
  have h₀ : ‖v‖ ^ p < ‖u‖ := by
    rw [← norm_pow, hv', norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hu') hz'
  have h₁ : ‖u‖ ^ p < ‖v‖ := by
    rw [show v = d * u ^ p from rfl, norm_mul, norm_pow]
    exact lt_mul_of_one_lt_left (pow_pos (norm_pos_iff.mpr hu') _) (by
      rw [show d = z / (p : K) from rfl, norm_div, one_lt_div pp]; exact hz)
  have h₂ : ‖u‖ < 1 := by
    by_contra! h
    exact h₀.not_ge ((le_self_pow₀ h (hp₀ (p := p)).ne').trans
      (h₁.le.trans (le_self_pow₀ (h.trans ((le_self_pow₀ h (hp₀ (p := p)).ne').trans h₁.le))
        (hp₀ (p := p)).ne')))
  have h₃ : ‖v‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (hp₀ (p := p)).ne').mp
    (h₀.trans h₂)
  have h₄ : (p : K) * v = z * u ^ p := by
    rw [show v = d * u ^ p from rfl, ← mul_assoc, show d = z / (p : K) from rfl,
      mul_div_cancel₀ _ hp']
  have h₅ : P * ‖v‖ * ‖u‖ = ‖u‖ ^ p * ‖v‖ ^ p := by
    rw [← norm_mul, h₄, ← norm_pow v, hv', norm_mul, norm_mul, norm_pow]
    ring
  refine ⟨u, v, ⟨⟨norm_pos_iff.mpr hu', h₂, h₀, h₅⟩, ?_, ?_⟩,
    ⟨⟨norm_pos_iff.mpr hv, h₃, h₁, ?_⟩, rfl, ?_⟩⟩
  · rw [hv', inv_mul_cancel_left₀ hn]
  · rw [h₄, inv_mul_cancel_left₀ hn]
  · rw [mul_right_comm, h₅, mul_comm (‖u‖ ^ p)]
  · rw [← mul_assoc, div_mul_cancel₀ _ hp', hv']

-- Split the two-sided series at indices zero and -1.
private def forwards (x : K) (n : ℕ) : K :=
  x ^ ((p * p) ^ (n + 1)) / (p : K) ^ (n + 1)

private def backwards (s : ℕ → K) (i n : ℕ) : K :=
  (p : K) ^ (n + 2) * s (2 * n + i)

private def sample (s : ℕ → K) (a b c d : K) : K × K :=
  (s 0 ^ p + (a + ((p : K) * s 1 + b)), (p : K) * s 0 + ((s 0 ^ p) ^ p + (c + d)))

/-- The additive subgroup generated by the two evaluations of the scalar
Frobenius series ∑ p⁻ⁿ [x^(p^(2n))] and its Frobenius translate. The tower s
specifies the compatible p-th roots of s₀, where x has untilt s₀^p.
The four sums give the positive and negative tails in the two coordinates.
The bound r controls the size of the leading Teichmüller coefficient. -/
@[expose] public def values (p : ℕ) [Fact p.Prime] (r : ℝ) : AddSubgroup (ℂ_[p] × ℂ_[p]) :=
  AddSubgroup.closure {A | ∃ (s : ℕ → ℂ_[p]) (a b c d : ℂ_[p]),
    ‖s 0‖ < 1 ∧ ‖s 0‖ ^ p ≤ r ∧ (∀ n, s (n+1) ^ p = s n) ∧
    HasSum (fun n : ℕ => (s 0 ^ p) ^ ((p*p) ^ (n+1)) / (p : ℂ_[p]) ^ (n+1)) a ∧
    HasSum (fun n : ℕ => (p : ℂ_[p]) ^ (n+2) * s (2*n+3)) b ∧
    HasSum (fun n : ℕ => ((s 0 ^ p) ^ p) ^ ((p*p) ^ (n+1)) / (p : ℂ_[p]) ^ (n+1)) c ∧
    HasSum (fun n : ℕ => (p : ℂ_[p]) ^ (n+2) * s (2*n+2)) d ∧
    let X := s 0 ^ p + (a + ((p : ℂ_[p]) * s 1 + b))
    let Y := (p : ℂ_[p]) * s 0 + ((s 0 ^ p) ^ p + (c + d))
    A = (X,Y) ∨ A = (Y,(p : ℂ_[p]) * X)}

private theorem sample_mem {r : ℝ} {s : ℕ → K} {a b c d : K} (hs : ‖s 0‖ < 1) (hr : ‖s 0‖ ^ p ≤ r)
    (ht : ∀ n, s (n+1) ^ p = s n)
    (ha : HasSum (forwards (s 0 ^ p)) a) (hb : HasSum (backwards s 3) b)
    (hc : HasSum (forwards ((s 0 ^ p) ^ p)) c) (hd : HasSum (backwards s 2) d) :
    sample s a b c d ∈ values p r ∧ turn (sample s a b c d) ∈ values p r := by
  constructor <;> apply AddSubgroup.subset_closure
  · exact ⟨s, a, b, c, d, hs, hr, ht, ha, hb, hc, hd, Or.inl rfl⟩
  · exact ⟨s, a, b, c, d, hs, hr, ht, ha, hb, hc, hd, Or.inr rfl⟩

private theorem values_turn {r : ℝ} (A : K × K) (ha : A ∈ values p r) : turn A ∈ values p r := by
  let f : K × K →+ K × K :=
    { toFun := turn
      map_zero' := by simp [turn]
      map_add' := by intros; simp [turn, mul_add] }
  suffices values p r ≤ (values p r).comap f from this ha
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨s, a, b, c, d, hs, hr, ht, h₁, h₂, h₃, h₄, hx⟩
  have h := sample_mem hs hr ht h₁ h₂ h₃ h₄
  change x = sample s a b c d ∨ x = turn (sample s a b c d) at hx
  obtain rfl | rfl := hx
  · exact h.2
  · change turn (turn (sample s a b c d)) ∈ values p r
    have he (x : K × K) : turn (turn x) = p • x := by
      ext <;> simp [turn, nsmul_eq_mul]
    rw [he]
    exact (values p r).nsmul_mem h.1 p

private theorem forward_bound {a : ℝ} (ha : a < 1)
    (h : a ^ (p * p - 1) < P) {w : K} (hw : ‖w‖ ≤ a) :
    ∃ y, HasSum (forwards w) y ∧ ‖y‖ ≤ ‖w‖ ^ (p * p) / P := by
  have hpp : 1 ≤ p * p := Nat.mul_pos hp₀ hp₀
  let r := a ^ (p*p-1) / P
  have hr : 0 ≤ r := div_nonneg (pow_nonneg ((norm_nonneg w).trans hw) _) pp.le
  have hr' : r < 1 := (div_lt_one pp).mpr h
  have major (n : ℕ) : ‖forwards w n‖ ≤ ‖w‖ ^ (p * p) / P * r ^ n := by
    rw [forwards, norm_div, norm_pow, norm_pow]
    induction n with
    | zero => simp only [zero_add, pow_one, pow_zero, mul_one]; exact le_rfl
    | succ n ih =>
      rw [pow_succ r, ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hr)
      rw [pow_succ (p * p), pow_mul, pow_succ P (n + 1),
        show r = a ^ (p*p-1) / P from rfl, div_mul_div_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      let x := ‖w‖ ^ ((p * p) ^ (n + 1))
      have hx : x ≤ a := (pow_le_of_le_one (norm_nonneg _) (hw.trans ha.le)
        (pow_ne_zero _ (by omega : p * p ≠ 0))).trans hw
      have hx₀ : 0 ≤ x := by unfold x; positivity
      have hg := pow_le_pow_left₀ hx₀ hx (p * p - 1)
      simpa only [← pow_succ', Nat.sub_add_cancel hpp, x] using mul_le_mul_of_nonneg_left hg hx₀
  have hs := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr hr').mul_left _) major
  exact ⟨_, hs.hasSum, norm_tsum_le_of_forall_le fun n =>
    (major n).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr hr'.le))⟩

private theorem backward_bound (s : ℕ → K) (hs : ‖s 0‖ < 1)
    (ht : ∀ n, s (n+1) ^ p = s n) (i : ℕ) :
    ∃ y, HasSum (backwards s i) y ∧ ‖y‖ ≤ P ^ 2 := by
  have h (n : ℕ) : ‖s n‖ ≤ 1 := by
    induction n with
    | zero => exact hs.le
    | succ n ih =>
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (hp₀ (p := p)).ne').mp
      rwa [← norm_pow, ht, one_pow]
  have major (n : ℕ) : ‖backwards s i n‖ ≤ P ^ (n+2) := by
    rw [backwards, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (h _)
  have hg := summable_geometric_of_lt_one (norm_nonneg _) (prime_small (p := p))
  have hb := Summable.of_norm_bounded ((summable_nat_add_iff 2).mpr hg) major
  exact ⟨_, hb.hasSum, norm_tsum_le_of_forall_le fun n =>
    (major n).trans (pow_le_pow_of_le_one (norm_nonneg _) prime_small.le (Nat.le_add_left 2 n))⟩

private theorem Radii.bounds {a b : ℝ} (h : Radii p a b) (k : Radii p b a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ a ^ (p*p-1) ≤ q * P ∧
      P ^ p ≤ q ^ p * a ^ (p*p-1) ∧ P ^ 2 ≤ q * a ^ p ∧
      P ^ 2 ≤ q * (P * a) ∧ (a ^ p) ^ (p*p) / P ≤ q * (P * a) := by
  have h₁ : P ^ 2 < a ^ p := by
    rw [sq]
    refine (mul_lt_mul_of_pos_left (k.prime_lt h) pp).trans ?_
    apply (mul_lt_mul_iff_left₀ h.pos).mp
    rw [h.balance]
    exact mul_lt_mul_of_pos_left h.inner (pow_pos h.pos _)
  have h₂ : P ^ 2 < P * a := by rw [sq]; exact mul_lt_mul_of_pos_left (h.prime_lt k) pp
  have h₃ : (a ^ p) ^ (p*p) / P < P * a := by
    have hpp : 1 ≤ p * p := Nat.mul_pos hp₀ hp₀
    have hh := mul_lt_mul_of_pos_right (h.middle k).2 h.pos
    rw [← pow_succ, Nat.sub_add_cancel hpp] at hh
    rw [div_lt_iff₀ pp, ← pow_mul, mul_comm p (p * p), pow_mul]
    have ha := mul_lt_of_lt_one_right (pp (p := p)) h.small
    exact (pow_le_pow_of_le_one (pow_pos h.pos _).le
      (hh.trans (ha.trans prime_small)).le (show 2 ≤ p from hp)).trans_lt
        (by
          rw [sq]
          exact (mul_lt_mul_of_pos_left (hh.trans ha) (pow_pos h.pos _)).trans_le
            (mul_le_mul_of_nonneg_right hh.le pp.le))
  have H {x y : ℝ} (hxy : x < y) : ∀ᶠ q in 𝓝[<] (1 : ℝ), x < q * y :=
    (continuousAt_const.eventually_lt (continuousAt_id.mul continuousAt_const)
      (by simpa only [Pi.mul_apply, id, one_mul] using hxy)).filter_mono nhdsWithin_le_nhds
  have h₄ : ∀ᶠ q in 𝓝[<] (1 : ℝ), P ^ p < q ^ p * a ^ (p*p-1) :=
    (continuousAt_const.eventually_lt ((continuousAt_id.pow p).mul continuousAt_const)
      (by simpa only [Pi.mul_apply, Pi.pow_apply, id, one_pow, one_mul] using
        (h.middle k).1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨q, hq, hq₀, e, f, g, i, j⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((H (h.middle k).2).and (h₄.and ((H h₁).and ((H h₂).and (H h₃))))))).exists
  exact ⟨q, hq₀, hq, e.le, f.le, g.le, i.le, j.le⟩

private theorem negative_term {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hc : P ^ p ≤ q ^ p * a ^ (p*p-1)) (x : K) :
    P * ‖x‖ ≤ q * max ((‖x‖ ^ p) ^ p) (a ^ p) := by
  have he (w : ℝ) (hw : ‖x‖ ^ p ≤ w) (haw : a ≤ w) : P * ‖x‖ ≤ q * w ^ p := by
    apply (pow_le_pow_iff_left₀ (by positivity)
      (mul_pos hq (pow_pos (ha.trans_le haw) _)).le (hp₀ (p := p)).ne').mp
    rw [mul_pow, mul_pow, ← pow_mul]
    have h := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haw _)
      (pow_pos hq _).le)
    have hl := mul_le_mul h hw (by positivity)
      (mul_pos (pow_pos hq _) (pow_pos (ha.trans_le haw) _)).le
    simpa only [mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ p * p from
      Nat.mul_pos hp₀ hp₀)] using hl
  rcases le_total a (‖x‖ ^ p) with hl | hl
  · exact (he _ le_rfl hl).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hq.le)
  · exact (he _ hl le_rfl).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hq.le)

private theorem sample_approx {a b : ℝ} (h : Radii p a b) (k : Radii p b a) :
    Approx (values p a) a := by
  obtain ⟨q, hq, hq', e, f, g, i, j⟩ := h.bounds k
  refine ⟨q, hq, hq', fun x hx => ?_⟩
  choose root hr using (fun y : K => IsAlgClosed.exists_pow_nat_eq y (hp₀ (p := p)))
  let s : ℕ → K := Nat.rec x fun _ t => root t
  have ht (n : ℕ) : s (n+1) ^ p = s n := hr _
  have hs : ‖s 0‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg x) (hp₀ (p := p)).ne').mp
    (hx.trans_lt h.small)
  have hx' : ‖s 0 ^ p‖ ≤ a := by rw [norm_pow]; exact hx
  have ha : ‖(s 0 ^ p) ^ p‖ ≤ a ^ p := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx' _
  obtain ⟨A, hA, hA'⟩ := forward_bound h.small (h.middle k).2 hx'
  obtain ⟨B, hB, hB'⟩ := backward_bound s hs ht 3
  obtain ⟨C, hC, hC'⟩ := forward_bound h.small (h.middle k).2
    (ha.trans (pow_lt_self_of_lt_one₀ h.pos h.small hp).le)
  obtain ⟨D, hD, hD'⟩ := backward_bound s hs ht 2
  refine ⟨_, (sample_mem hs hx ht hA hB hC hD).1, ?_, ?_⟩
  · have he : ‖A‖ ≤ q * ‖x‖ ^ p := by
      refine hA'.trans ?_
      rw [norm_pow, show s 0 = x from rfl, div_le_iff₀ pp, mul_right_comm]
      have hh := (pow_le_pow_left₀ (by positivity) hx _).trans e
      simpa only [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p * p from Nat.mul_pos hp₀ hp₀)]
        using mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg x) p)
    have hf := negative_term h.pos hq f (s 1)
    rw [← norm_pow (s 1), show s 1 ^ p = x from ht 0, ← norm_mul] at hf
    change ‖x ^ p + _ - x ^ p‖ ≤ _
    rw [add_sub_cancel_left]
    refine (norm_add_le_max _ _).trans (max_le
      (he.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hq.le))
      ((norm_add_le_max _ _).trans (max_le hf ?_)))
    exact (hB'.trans g).trans (mul_le_mul_of_nonneg_left
      (le_max_right _ _) hq.le)
  · change ‖(p : K) * x + ((x ^ p) ^ p + _) - (p : K) * x - (x ^ p) ^ p‖ ≤ _
    rw [add_sub_cancel_left, add_sub_cancel_left]
    refine (norm_add_le_max _ _).trans (max_le ?_ (hD'.trans i))
    exact hC'.trans
        ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha _) pp.le).trans j)

-- The leading coefficients cannot be cancelled by the small corrections.
private theorem same_size {A a : K × K} (he : ‖A.1 - u‖ < ‖u‖) (ha : ‖a‖ < ‖u‖) :
    ‖(A - a).1‖ = ‖u‖ := by
  apply norm_match
  rw [Prod.fst_sub, sub_right_comm]
  exact sub_lt he ((le_max_left _ _).trans_lt (show max ‖a.1‖ ‖a.2‖ < ‖u‖ from ha))

private theorem match_side (h : Side c u v) {A B a b : K × K}
    (he : err c (A.1 - c * B.2) a b = 0)
    (ha : ‖(A - a).1‖ = ‖u‖) :
    c * (B - b).2 = (A - a).1 ∧ ‖(B - b).2‖ = ‖v‖ ^ p := by
  have he' : c * (B - b).2 = (A - a).1 := by
    simp only [err, Prod.fst_sub, Prod.snd_sub] at he ⊢
    linear_combination -he
  have hn : ‖c‖ ≠ 0 := left_ne_zero_of_mul (h.top_norm.trans_ne h.radii.pos.ne')
  exact ⟨he', mul_left_cancel₀ hn (by rw [← norm_mul, he', ha, h.top_norm])⟩

/-- A range where the two reductions have strictly dominant terms with Witt index zero. -/
@[expose] public def Interior (A : K × K) : Prop :=
  P ^ p < ‖A.1‖ ^ (p * p - 1) ∧ ‖A.1‖ ^ (p * p - 1) < P ∧ ‖A.2‖ = ‖A.1‖ ^ p

/-- A p-adic expansion in finite sums with bounded coefficients. The n-th
increment is a multiple of pⁿ in the indicated additive subgroup. -/
@[expose] public def SeriesValue (A : K × K) : Prop :=
  ∃ w : ℕ → K × K, w 0 ∈ values p ‖A.1‖ ∧ Tendsto w atTop (𝓝 A) ∧
    ∀ n, ∃ x ∈ values p ‖A.1‖, w (n+1) - w n = (p ^ n : ℕ) • x

private theorem of_expansion {a : ℝ} {A : K × K} (h : expansion p (values p a) A)
    (he : ‖A.1‖ = a) : SeriesValue A := by
  subst a
  exact h

/-- For a point of the open annulus, two scalar period series with bounded
coefficients give the required pair of simultaneous reduction identities. -/
public theorem match_values (z : K) (hz : P < ‖z‖) (hz' : ‖z‖ < 1) :
    ∃ A B, SeriesValue A ∧ SeriesValue B ∧ Interior A ∧ Interior B ∧
      z * A.1 = B.2 ∧ z * A.2 = (p : K) * B.1 := by
  obtain ⟨u, v, h, k⟩ := sides z hz hz'
  have ap := sample_approx h.radii k.radii
  have bp := sample_approx k.radii h.radii
  obtain ⟨A, hA, e, f⟩ := start h k ap
  obtain ⟨B, hB, g, j⟩ := start k h bp
  have hn := norm_pos_iff.mp (pp.trans hz)
  have hp' := norm_pos_iff.mp (pp (p := p))
  have hcd : z⁻¹ * (p : K) * (z / (p : K)) = 1 := by field_simp
  obtain ⟨a, b, ha, hb, ha', hb', ex, ey⟩ := correct h k hcd ap bp values_turn values_turn
    (initial_err h e j) (initial_err k g f)
  have hu := same_size e ha'
  have hv := same_size g hb'
  obtain ⟨hx, hx'⟩ := match_side h ex hu
  obtain ⟨hy, hy'⟩ := match_side k ey hv
  refine ⟨_, _, of_expansion (expansion_sub hA ha) hu, of_expansion (expansion_sub hB hb) hv,
    ?_, ?_, ?_, ?_⟩
  · rw [Interior, hu, hy']
    exact ⟨(h.radii.middle k.radii).1, (h.radii.middle k.radii).2, rfl⟩
  · rw [Interior, hv, hx']
    exact ⟨(k.radii.middle h.radii).1, (k.radii.middle h.radii).2, rfl⟩
  · rw [← hx, mul_inv_cancel_left₀ hn]
  · rw [← hy, ← mul_assoc, mul_div_cancel₀ _ hp']

end Masullo.PartIV.Shtukas.Annulus
