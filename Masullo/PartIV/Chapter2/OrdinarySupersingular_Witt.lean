module

public import Masullo.PartIV.Chapter2.OrdinarySupersingular_Annulus
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Masullo.PartIV.Chapter2.OrdinarySupersingular_Witt_Imports

/-! Scalar Witt vectors for Complete IV.2.9.3, pp. 439–440.

For each pair of reductions from the annulus calculation, combine all
the successive corrections in a principal Teichmüller ideal. Completeness
here is only p-adic completeness of the ordinary Witt ring. The estimates
for the two sums after applying θ allow passage to the limit, and the
zeroth term detects a unit. -/

noncomputable section
namespace Masullo.PartIV.Shtukas.Annulus
open Filter Topology IsUltrametricDist
variable {p : ℕ} [Fact p.Prime]

local notation "K" => ℂ_[p]
local notation "O" => 𝓞_ℂ_[p]
local notation "P" => ‖(p : ℂ_[p])‖
local notation "R" => PreTilt 𝓞_ℂ_[p] p
local notation "W" => WittVector p (PreTilt 𝓞_ℂ_[p] p)
local notation "τ" => WittVector.teichmuller p («R» := PreTilt 𝓞_ℂ_[p] p)
local notation "σ" => WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p)
local notation "θ" => RingHom.comp (algebraMap 𝓞_ℂ_[p] ℂ_[p]) (WittVector.fontaineTheta 𝓞_ℂ_[p] p)

section
variable [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
variable [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]

private theorem hp : 0 < p := (Fact.out : p.Prime).pos

private theorem mem_integers (x : K) : x ∈ O ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_one, PadicComplexInt,
    Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
    ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v)]
  exact (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le.symm

private theorem dvd_sharp {t u : R} (h : ‖(u.untilt : K)‖ ≤ ‖(t.untilt : K)‖) :
    τ t ∣ τ u := by
  apply map_dvd
  apply PreTilt.untilt_dvd_untilt_iff.mp
  by_cases ht : (t.untilt : K) = 0
  · rw [ht, norm_zero, norm_le_zero_iff] at h
    rw [show u.untilt = 0 from Subtype.ext h]
    exact dvd_zero _
  have hd := (div_le_one (norm_pos_iff.mpr ht)).mpr h
  rw [← norm_div] at hd
  refine ⟨⟨_, (mem_integers _).mpr hd⟩, Subtype.ext ?_⟩
  exact (mul_div_cancel₀ _ ht).symm

private theorem στ (t : R) : σ (τ t) = τ (t ^ p) := by
  rw [WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
    WittVector.map_teichmuller]
  rfl

private theorem θτ (t : R) : θ (τ t) = (t.untilt : K) := by
  rw [RingHom.comp_apply, WittVector.fontaineTheta_teichmuller]
  rfl

private theorem pos_teich (t : R) (n : ℕ) :
    θ ((σ ^ (2*n)) (τ t)) = (t.untilt : K) ^ ((p*p)^n) := by
  have he (k : ℕ) : (σ ^ k) (τ t) = τ (t ^ p ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change σ ((σ ^ k) (τ t)) = _
      rw [ih, στ, pow_succ p, pow_mul]
  rw [he, θτ, map_pow, pow_mul, sq]
  rfl

private theorem neg_teich (t : R) (n : ℕ) :
    θ (((σ).symm ^ n) (τ t)) = ((PreTilt.untilt ((frobeniusEquiv R p).symm^[n] t) : O) : K) := by
  have he : ((σ).symm ^ n) (τ t) = τ ((frobeniusEquiv R p).symm^[n] t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change (σ).symm (((σ).symm ^ n) (τ t)) = _
      rw [ih, Function.iterate_succ_apply']
      apply (σ).injective
      rw [RingEquiv.apply_symm_apply, στ, frobeniusEquiv_symm_pow_p]
  rw [he, θτ]

/-- The two halves of the reduction of ∑_{n ∈ ℤ} p⁻ⁿ φ^(2n)(w). -/
@[expose] public def Evaluates (w : W) (x : K) : Prop :=
  ∃ a b : K,
    HasSum (fun n : ℕ => θ ((σ ^ (2*n)) w) / (p : K)^n) a ∧
    HasSum (fun n : ℕ => (p : K)^(n+1) * θ (((σ).symm ^ (2*(n+1))) w)) b ∧
    a + b = x


private theorem shift_eval {w : W} {x : K} (h : Evaluates w x) : Evaluates (σ (σ w)) ((p : K) * x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  refine ⟨(p : K) * (a - θ w), (p : K) * θ w + (p : K) * b, ?_, ?_, by ring⟩
  · have h' := (hasSum_nat_add_iff' 1).mpr ha
    simp only [Finset.sum_range_one, mul_zero, pow_zero, div_one] at h'
    apply (h'.mul_left (p : K)).congr_fun
    intro n
    rw [mul_add, mul_one, pow_add, pow_succ (p : K)]
    have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    change _ = (p : K) * (θ ((σ ^ (2*n)) (σ (σ w))) / _)
    field_simp
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have hs (m : ℕ) : ((σ).symm ^ (2*(m+1))) (σ (σ w)) = ((σ).symm ^ (2*m)) w := by
      rw [mul_add, mul_one, pow_add]
      change ((σ).symm ^ (2*m)) ((σ).symm ((σ).symm (σ (σ w)))) = _
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    rw [hs, mul_zero, pow_zero, zero_add, pow_one]
    change HasSum _ ((p : K) * θ w + (p : K) * b - (p : K) * θ w)
    rw [add_sub_cancel_left]
    apply (hb.mul_left (p : K)).congr_fun
    intro n
    rw [hs, pow_succ' (p : K) (n+1), mul_assoc]

private theorem add_eval {w v : W} {x y : K} (h : Evaluates w x) (g : Evaluates v y) :
    Evaluates (w + v) (x + y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨c, d, hc, hd, rfl⟩ := g
  exact ⟨a+c, b+d, (ha.add hc).congr_fun fun n => by rw [map_add, map_add, add_div],
    (hb.add hd).congr_fun fun n => by rw [map_add, map_add, mul_add], by abel⟩

private theorem neg_eval {w : W} {x : K} (h : Evaluates w x) : Evaluates (-w) (-x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨-a, -b, ha.neg.congr_fun fun n => by rw [map_neg, map_neg, neg_div],
    hb.neg.congr_fun fun n => by rw [map_neg, map_neg, mul_neg], by abel⟩

private theorem scale_eval {w : W} {x : K} (h : Evaluates w x) (n : ℕ) :
    Evaluates ((p : W)^n * w) ((p : K)^n * x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  refine ⟨_, _, (ha.mul_left ((p : K)^n)).congr_fun ?_, (hb.mul_left ((p : K)^n)).congr_fun ?_,
    (mul_add _ _ _).symm⟩
  · intro i
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, mul_div_assoc]
  · intro i
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, mul_left_comm]

/-- The two convergent halves determine the reduction uniquely. -/
public theorem Evaluates.unique {w : W} {x y : K} (h : Evaluates w x) (g : Evaluates w y) :
    x = y := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨c, d, hc, hd, rfl⟩ := g
  rw [ha.unique hc, hb.unique hd]

private theorem zero_eval : Evaluates (0 : W) (0 : K) := by
  exact ⟨0, 0, by simp, by simp, zero_add _⟩

private def imagePairs (t : R) : AddSubgroup (K × K) where
  carrier := {A | ∃ w : W, τ t ∣ w ∧ Evaluates w A.1 ∧ Evaluates (σ w) A.2}
  add_mem' := by
    rintro _ _ ⟨w, hw, hx, hy⟩ ⟨v, hv, ha, hb⟩
    exact ⟨w+v, dvd_add hw hv, add_eval hx ha, by rw [map_add]; exact add_eval hy hb⟩
  neg_mem' := by
    rintro _ ⟨w, hw, hx, hy⟩
    exact ⟨-w, dvd_neg.mpr hw, neg_eval hx, by rw [map_neg]; exact neg_eval hy⟩
  zero_mem' := ⟨0, dvd_zero _, zero_eval, by rw [map_zero]; exact zero_eval⟩

private theorem dvd_frob {t : R} {w : W} (hw : τ t ∣ w) : τ t ∣ σ w := by
  refine dvd_trans ?_ (map_dvd σ hw)
  rw [στ, map_pow]
  exact dvd_pow_self _ hp.ne'

private theorem integral_tower {s : ℕ → K} (hs : ‖s 0‖ < 1)
    (ht : ∀ n, s (n+1) ^ p = s n) :
    ∃ (z : ℕ → O), (∀ n, z (n+1) ^ p = z n) ∧ ∀ n, (z n : K) = s n := by
  have hn (n : ℕ) : ‖s n‖ ≤ 1 := by
    induction n with
    | zero => exact hs.le
    | succ n ih =>
      apply (pow_le_one_iff_of_nonneg (norm_nonneg _) (hp (p := p)).ne').mp
      rwa [← norm_pow, ht]
  exact ⟨fun n => ⟨s n, (mem_integers _).mpr (hn n)⟩, fun n => Subtype.ext (ht n), fun n => rfl⟩

-- Both evaluations have the same positive half with a different sharp,
-- and their negative halves use alternate entries of the root tower.
private theorem tower_eval (u : R) (s : ℕ → K) (i : ℕ) (a b : K)
    (hn : ∀ n, θ (((σ).symm ^ (2*(n+1))) (τ u)) = s (2*n+i))
    (ha : HasSum (fun n : ℕ => (u.untilt : K) ^ ((p*p) ^ (n+1)) / (p : K) ^ (n+1)) a)
    (hb : HasSum (fun n : ℕ => (p : K) ^ (n+2) * s (2*n+2+i)) b) :
    Evaluates (τ u) ((u.untilt : K) + (a + ((p : K) * s i + b))) := by
  refine ⟨(u.untilt : K) + a, (p : K) * s i + b, ?_, ?_, add_assoc _ _ _⟩
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pos_teich, pow_zero,
      pow_one, pow_zero, div_one, add_sub_cancel_left]
    exact ha.congr_fun fun n => by rw [pos_teich]
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hn, mul_zero, zero_add, zero_add,
      pow_one, add_sub_cancel_left]
    exact hb.congr_fun fun n => by rw [hn, mul_add, mul_one]

private theorem values_le_image (t : R) : values p ‖(t.untilt : K)‖ ≤ imagePairs t := by
  apply (AddSubgroup.closure_le _).mpr
  rintro A ⟨s, a, b, c, d, hs, hr, ht, ha, hb, hc, hd, hA⟩
  obtain ⟨z, hz, he⟩ := integral_tower hs ht
  let u := PreTilt.ofRoots z hz
  have eu (n : ℕ) : θ (((σ).symm ^ n) (τ u)) = s n := by
    rw [neg_teich, show u = PreTilt.ofRoots z hz from rfl, PreTilt.untilt_iterate_ofRoots, he]
  have hu : (u.untilt : K) = s 0 := (θτ u).symm.trans (eu 0)
  have h₁ : ((u ^ p).untilt : K) = s 0 ^ p := by rw [map_pow]; exact congrArg (· ^ p) hu
  have h₂ : (((u ^ p) ^ p).untilt : K) = (s 0 ^ p) ^ p := by
    rw [map_pow]; exact congrArg (· ^ p) h₁
  have hv : τ t ∣ τ (u ^ p) := dvd_sharp (by rw [h₁, norm_pow]; exact hr)
  have hX := tower_eval (u ^ p) s 1 a b (by
    intro n
    rw [← στ, mul_add, mul_one, pow_succ]
    change θ (((σ).symm ^ (2*n+1)) ((σ).symm (σ (τ u)))) = _
    rw [RingEquiv.symm_apply_apply, eu]) (by rwa [h₁]) hb
  have hY := tower_eval ((u ^ p) ^ p) s 0 c d (by
    intro n
    rw [← στ, ← στ, mul_add, mul_one, pow_add, add_zero]
    change θ (((σ).symm ^ (2*n)) ((σ).symm ((σ).symm (σ (σ (τ u)))))) = _
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, eu]) (by rwa [h₂])
    (by simpa only [add_zero] using hd)
  rw [h₁] at hX
  rw [h₂, ← στ, add_left_comm c, add_left_comm ((s 0 ^ p) ^ p)] at hY
  obtain rfl | rfl := hA
  · exact ⟨_, hv, hX, hY⟩
  · exact ⟨_, dvd_frob hv, hY, shift_eval hX⟩

private theorem norm_theta (w : W) : ‖θ w‖ ≤ 1 :=
  (mem_integers _).mp (WittVector.fontaineTheta O p w).property

private theorem small_prime : P < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K)]
  exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one

private theorem forward_ratio {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (n : ℕ) :
    r ^ ((p*p) ^ n) / P^n ≤ r * (r ^ (p*p-1) / P)^n := by
  have hpp : 1 ≤ p*p := Nat.mul_pos hp hp
  rw [div_pow, ← pow_mul, ← mul_div_assoc, ← pow_succ']
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_of_le_one hr hs.le
  have hn : (p*p - 1) * n + 1 ≤ (p*p)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl := Nat.mul_le_mul_left (p*p - 1) (one_le_pow₀ hpp (n := n))
      rw [pow_succ', Nat.mul_succ, show p*p * (p*p)^n = (p*p-1) * (p*p)^n + (p*p)^n by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpp]]
      omega
  exact hn

private theorem pos_bound {t : R} (ht : ‖(t.untilt : K)‖ < 1) {w : W} (hw : τ t ∣ w) (n : ℕ) :
    ‖θ ((σ ^ (2*n)) w) / (p : K)^n‖ ≤
      ‖(t.untilt : K)‖ * (‖(t.untilt : K)‖ ^ (p*p-1) / P)^n := by
  refine le_trans ?_ (forward_ratio (norm_nonneg _) ht n)
  obtain ⟨v, hv⟩ := hw
  rw [hv, norm_div, norm_pow, map_mul, map_mul, pos_teich, norm_mul, norm_pow]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (norm_theta _))
    (by positivity)

-- The bound is uniform for the entire principal Teichmüller ideal.
private theorem has_eval {t : R} (ht : ‖(t.untilt : K)‖ < 1)
    (hr : ‖(t.untilt : K)‖ ^ (p*p-1) < P) {w : W} (hw : τ t ∣ w) :
    ∃ x, Evaluates w x ∧ ‖x‖ ≤ 1 := by
  let r := ‖(t.untilt : K)‖ ^ (p*p-1) / P
  have hpos : 0 < P := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne')
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr₁ : r < 1 := (div_lt_one hpos).mpr hr
  let f (n : ℕ) := θ ((σ ^ (2*n)) w) / (p : K)^n
  let g (n : ℕ) := (p : K)^(n+1) * θ (((σ).symm ^ (2*(n+1))) w)
  have hf (n : ℕ) : ‖f n‖ ≤ r ^ n :=
    (pos_bound ht hw n).trans (mul_le_of_le_one_left (pow_nonneg hr₀ _) ht.le)
  have hg (n : ℕ) : ‖g n‖ ≤ P ^ n := by
    dsimp only [g]
    rw [norm_mul, norm_pow, pow_succ, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right hpos.le (norm_theta _)).trans small_prime.le)
  have sf := Summable.of_norm_bounded (summable_geometric_of_lt_one hr₀ hr₁) hf
  have sg := Summable.of_norm_bounded (summable_geometric_of_lt_one hpos.le small_prime) hg
  refine ⟨_, ⟨_, _, sf.hasSum, sg.hasSum, rfl⟩, (norm_add_le_max _ _).trans (max_le ?_ ?_)⟩
  · exact norm_tsum_le_of_forall_le fun n => (hf n).trans (pow_le_one₀ hr₀ hr₁.le)
  · exact norm_tsum_le_of_forall_le fun n => (hg n).trans (pow_le_one₀ hpos.le small_prime.le)

private theorem norm_same {x y : K} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have hx := norm_add_le_max (x - y) y
  rw [sub_add_cancel, max_eq_right h.le] at hx
  refine le_antisymm hx (le_of_not_gt fun h' => ?_)
  have hy := (norm_add_le_max (y - x) x).trans_lt (max_lt (by rwa [norm_sub_rev]) h')
  rw [sub_add_cancel] at hy
  exact hy.false

private theorem unit_of_norm_theta {w : W} (hw : ‖θ w‖ = 1) : IsUnit w := by
  obtain ⟨c, hc⟩ := WittVector.natCast_dvd_fontaineTheta_sub_untilt w
  have hc' := congrArg (algebraMap O K) hc
  rw [map_sub, map_mul, map_natCast] at hc'
  have he : ‖((w.coeff 0).untilt : K)‖ = 1 := by
    refine (norm_same (y := θ w) ?_).trans hw
    rw [norm_sub_rev, hw]
    change ‖algebraMap O K (WittVector.fontaineTheta O p w) - algebraMap O K (w.coeff 0).untilt‖ < 1
    rw [hc', norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integers _).mp c.property)).trans_lt
      small_prime
  rw [WittVector.isUnit_iff_isUnit_coeff_zero, isUnit_iff_dvd_one,
    ← PreTilt.untilt_dvd_untilt_iff, map_one]
  have hne : ((w.coeff 0).untilt : K) ≠ 0 := norm_pos_iff.mp (he.symm ▸ zero_lt_one)
  refine ⟨⟨((w.coeff 0).untilt : K)⁻¹, (mem_integers _).mpr (by rw [norm_inv, he, inv_one])⟩,
    Subtype.ext (mul_inv_cancel₀ hne).symm⟩

-- At the given radius the zeroth term must account for the full norm.
-- This forces the multiplier of [t] to be a Witt unit.
private theorem unit_factor {t : R} {v : W} {A : K × K} (h : Interior A)
    (ht : (t.untilt : K) = A.1) (hv : Evaluates (τ t * v) A.1) : IsUnit v := by
  have hs : ‖A.1‖ < 1 := by
    by_contra! h'
    exact (h.2.1.trans small_prime).not_ge (one_le_pow₀ h')
  have hpos : 0 < P := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne')
  have hp' : P < ‖A.1‖ := by
    have hp₂ : 2 ≤ p := (Fact.out : p.Prime).two_le
    by_contra! hh
    exact h.1.not_ge ((pow_le_pow_of_le_one (norm_nonneg _) hs.le (show p ≤ p*p-1 by
      have := Nat.mul_le_mul_right p hp₂
      omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hh _))
  let r := ‖A.1‖ ^ (p*p-1) / P
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr : r < 1 := (div_lt_one hpos).mpr h.2.1
  have hx : 0 < ‖A.1‖ := hpos.trans hp'
  have he : ‖θ (τ t * v) - A.1‖ < ‖A.1‖ := by
    obtain ⟨a, b, ha, hb, he⟩ := hv
    have ha' := (hasSum_nat_add_iff' 1).mpr ha
    rw [Finset.sum_range_one, mul_zero, pow_zero, pow_zero, div_one] at ha'
    change HasSum _ (a - θ (τ t * v)) at ha'
    have hu : ‖a - θ (τ t * v)‖ ≤ ‖A.1‖ * r := by
      rw [← ha'.tsum_eq]
      apply norm_tsum_le_of_forall_le
      intro n
      have ht' : ‖(t.untilt : K)‖ < 1 := by rwa [ht]
      have hh := pos_bound ht' (dvd_mul_right (τ t) v) (n+1)
      rw [ht] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hr₀ hr.le (Nat.succ_ne_zero _)) hx.le)
    have hl : ‖b‖ ≤ P := by
      rw [← hb.tsum_eq]
      apply norm_tsum_le_of_forall_le
      intro n
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (norm_theta _)).trans
        (pow_le_of_le_one hpos.le small_prime.le (Nat.succ_ne_zero _))
    rw [norm_sub_rev, ← he, add_sub_right_comm, he]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hu.trans_lt (mul_lt_of_lt_one_right hx hr))
      (hl.trans_lt hp'))
  have hh := norm_same he
  rw [map_mul, θτ, ht, norm_mul] at hh
  exact unit_of_norm_theta (mul_left_cancel₀ hx.ne' (hh.trans (mul_one _).symm))

private theorem witt_limit (u : ℕ → W)
    (h : ∀ n, (p : W)^n ∣ u (n+1) - u n) :
    ∃ v, ∀ n, (p : W)^n ∣ v - u n := by
  have hd {m n : ℕ} (hm : m ≤ n) : (p : W)^m ∣ u n - u m := by
    induction hm with
    | refl => rw [sub_self]; exact dvd_zero _
    | @step n hn ih =>
      rw [← sub_add_sub_cancel (u (n+1)) (u n) (u m)]
      exact dvd_add (dvd_trans (pow_dvd_pow (p : W) hn) (h n)) ih
  obtain ⟨v, hv⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : W)}) u (by
    intro i j hij
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← dvd_neg, neg_sub]
    exact hd hij)
  refine ⟨v, fun n => ?_⟩
  have h' := hv n
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← dvd_neg, neg_sub] at h'

private theorem series_limit {t : R} (s : ℕ → K × K)
    (hs : s 0 ∈ imagePairs t)
    (hd : ∀ n, ∃ x ∈ imagePairs t, s (n+1) - s n = (p ^ n : ℕ) • x) :
    ∃ w : W, τ t ∣ w ∧ ∀ n, ∃ v : W, Evaluates v (s n).1 ∧ Evaluates (σ v) (s n).2 ∧
      ∃ q : W, τ t ∣ q ∧ w = v + (p : W)^n * q := by
  have rep (B : K × K) (hB : B ∈ imagePairs t) :
      ∃ b : W, Evaluates (τ t * b) B.1 ∧ Evaluates (σ (τ t * b)) B.2 := by
    obtain ⟨_, ⟨b, rfl⟩, h⟩ := hB
    exact ⟨b, h⟩
  obtain ⟨b, hb, hb'⟩ := rep _ hs
  choose x hx he using hd
  choose y hy hy' using fun n => rep _ (hx n)
  let u := Nat.rec (motive := fun _ => W) b (fun n v => v + (p : W)^n * y n)
  have step (n : ℕ) : u (n+1) = u n + (p : W)^n * y n := rfl
  obtain ⟨v, hv⟩ := witt_limit u (fun n => by rw [step, add_sub_cancel_left]; exact dvd_mul_right _ _)
  refine ⟨_, dvd_mul_right (τ t) v, fun n => ?_⟩
  obtain ⟨q, hq⟩ := hv n
  suffices Evaluates (τ t * u n) (s n).1 ∧ Evaluates (σ (τ t * u n)) (s n).2 by
    refine ⟨_, this.1, this.2, _, dvd_mul_right (τ t) q, ?_⟩
    rw [sub_eq_iff_eq_add'.mp hq, mul_add, mul_left_comm (τ t) ((p : W)^n)]
  clear hq
  induction n with
  | zero => exact ⟨hb, hb'⟩
  | succ n ih =>
    rw [step, mul_add, mul_left_comm (τ t) ((p : W)^n), sub_eq_iff_eq_add'.mp (he n),
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_pow, map_add, map_mul σ ((p : W)^n), map_pow, map_natCast]
    exact ⟨add_eval ih.1 (scale_eval (hy n) n), add_eval ih.2 (scale_eval (hy' n) n)⟩

private theorem close_eval {t : R} (ht : ‖(t.untilt : K)‖ < 1)
    (hr : ‖(t.untilt : K)‖ ^ (p*p-1) < P)
    {w v q : W} {x y : K} (hw : Evaluates w x) (hv : Evaluates v y)
    (hq : τ t ∣ q) {n : ℕ} (he : w = v + (p : W)^n * q) :
    ‖y - x‖ ≤ P^n := by
  obtain ⟨z, hz, hb⟩ := has_eval ht hr hq
  rw [he] at hw
  rw [Evaluates.unique hw (add_eval hv (scale_eval hz n)), norm_sub_rev, add_sub_cancel_left,
    norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) hb

private theorem is_limit {s : ℕ → K} {x y : K} (hs : Tendsto s atTop (𝓝 x))
    (h : ∀ n, ‖s n - y‖ ≤ P^n) : x = y :=
  tendsto_nhds_unique hs (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) h
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small_prime)))

private theorem series_witt {A : K × K} (h : SeriesValue A) (hi : Interior A) :
    ∃ (t : R) (w : W), (t.untilt : K) = A.1 ∧ τ t ∣ w ∧
      Evaluates w A.1 ∧ Evaluates (σ w) A.2 := by
  have hl : ‖A.1‖ < 1 := by
    by_contra! h'
    exact (hi.2.1.trans small_prime).not_ge (one_le_pow₀ h')
  choose root hr using (fun y : K => IsAlgClosed.exists_pow_nat_eq y (hp (p := p)))
  let r : ℕ → K := Nat.rec A.1 fun _ u => root u
  obtain ⟨z, hz, he⟩ := integral_tower (s := r) hl (fun _ => hr _)
  let t := PreTilt.ofRoots z hz
  have ht : (t.untilt : K) = A.1 := by
    have hu : t.untilt = z 0 := PreTilt.untilt_iterate_ofRoots z hz 0
    rw [hu, he]
    rfl
  have hv := values_le_image t
  rw [ht] at hv
  obtain ⟨s, hs, hlim, he'⟩ := h
  have hd (n : ℕ) : ∃ x ∈ imagePairs t, s (n+1) - s n = (p ^ n : ℕ) • x := by
    obtain ⟨x, hx, hf⟩ := he' n
    exact ⟨x, hv hx, hf⟩
  obtain ⟨w, hw, hw'⟩ := series_limit s (hv hs) hd
  have hh : ‖(t.untilt : K)‖ < 1 := by rwa [ht]
  have hb : ‖(t.untilt : K)‖ ^ (p*p-1) < P := by rw [ht]; exact hi.2.1
  obtain ⟨x, hx, _⟩ := has_eval hh hb hw
  obtain ⟨y, hy, _⟩ := has_eval hh hb (dvd_frob hw)
  refine ⟨t, w, ht, hw, ?_, ?_⟩
  · suffices A.1 = x by rwa [this]
    apply is_limit (continuous_fst.continuousAt.tendsto.comp hlim)
    intro n
    obtain ⟨v, hv, _, q, hq, e⟩ := hw' n
    exact close_eval hh hb hx hv hq e
  · suffices A.2 = y by rwa [this]
    apply is_limit (continuous_snd.continuousAt.tendsto.comp hlim)
    intro n
    obtain ⟨v, _, hv, q, hq, e⟩ := hw' n
    exact close_eval hh hb hy hv (dvd_frob hq) (n := n)
      (by rw [e, map_add, map_mul, map_pow, map_natCast])

/-- All corrections combine into a single Witt seed [t]v with v a unit.
The bound on the two radii ensures that the leading term survives. -/
public theorem witt_of_series {A : K × K} (h : SeriesValue A) (hi : Interior A) :
    ∃ (t : R) (v : Wˣ), (t.untilt : K) = A.1 ∧
      Evaluates (τ t * v.val) A.1 ∧ Evaluates (σ (τ t * v.val)) A.2 := by
  obtain ⟨t, _, ht, ⟨v, rfl⟩, hx, hy⟩ := series_witt h hi
  obtain ⟨u, rfl⟩ := unit_factor hi ht hx
  exact ⟨t, u, ht, hx, hy⟩

end
end Masullo.PartIV.Shtukas.Annulus
