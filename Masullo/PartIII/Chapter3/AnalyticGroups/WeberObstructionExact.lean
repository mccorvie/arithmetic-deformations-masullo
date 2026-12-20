module

public import Masullo.PartIII.Chapter3.AnalyticGroups.WeberObstruction
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Analytic.MultiIndex.Coeff

/-! Complete, Part III, Chapter 3, §III.3.2.1.4. The finite analytic quotient of a block. -/

public section

noncomputable section

namespace Masullo.ADIII

open Filter NumberField
open scoped Topology

section

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable (σ : F →+* ℂ)

local notation "Ext" => ComplexEmbedding.Extension H σ
local notation "DegreeM" => {α : Ext →₀ ℕ // α.degree = Units.torsionOrder F}

/-- The degree-`m` multi-indices in the finitely many logarithm coordinates of the block. -/
instance instFintypeBlockTorsionMonomials : Fintype DegreeM :=
  (Finsupp.finite_of_degree_eq (Units.torsionOrder F)).fintype

/-- Paper: Complete Lemma III.3.2.1.19, p. 292. The map of the logarithm block into
the space with one coordinate for each monic monomial of degree `m = |μ(F)|`. -/
def blockTorsionMonomialMap (z : Ext → ℂ) (α : DegreeM) : ℂ :=
  MvPolynomial.eval z (MvPolynomial.monomial α.val 1)

/-- Evaluation of a coordinate of the block monomial map. -/
theorem blockTorsionMonomialMap_apply (z : Ext → ℂ) (α : DegreeM) :
    blockTorsionMonomialMap σ z α =
      MvPolynomial.eval z (MvPolynomial.monomial α.val 1) := by
  rfl

/-- Paper: Complete Lemma III.3.2.1.19, p. 292. The fibres of the named monomial map
are the torsion-unit orbits by `monomials_separate_torsion`. -/
theorem blockTorsionMonomialMap_eq_iff (z w : Ext → ℂ) :
    blockTorsionMonomialMap σ z = blockTorsionMonomialMap σ w ↔
      ∃ u : Units.torsion F, w = blockUnitAct F H σ u.val z := by
  constructor
  · intro heq
    obtain ⟨u, hu, hw⟩ := (monomials_separate_torsion σ z w).mp
      (fun α hα ↦ congrFun heq ⟨α, hα⟩)
    exact ⟨⟨u, hu⟩, hw⟩
  · rintro ⟨u, hw⟩
    exact funext fun α ↦ (monomials_separate_torsion σ z w).mpr
      ⟨u.val, u.property, hw⟩ α.val α.property

end

section

open MvPolynomial
open scoped NNReal

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable (σ : F →+* ℂ)

local notation "Ext" => ComplexEmbedding.Extension H σ
local notation "m" => Units.torsionOrder F
local notation "DegreeM" => {α : Ext →₀ ℕ // α.degree = m}
local notation "q" => blockTorsionMonomialMap (H := H) σ

private theorem woe337_eval_prod (z : Ext → ℂ) (α : DegreeM) :
    q z α = ∏ i, z i ^ α.val i := by
  rw [blockTorsionMonomialMap_apply, eval_monomial, one_mul]
  exact Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)

private def woe337_pure (i : Ext) : DegreeM :=
  ⟨Finsupp.single i m, Finsupp.degree_single i m⟩

private theorem woe337_eval_pure (z : Ext → ℂ) (i : Ext) :
    q z (woe337_pure σ i) = z i ^ m := by
  rw [blockTorsionMonomialMap_apply, eval_monomial, one_mul]
  exact Finsupp.prod_single_index (pow_zero _)

private theorem woe337_analytic (z : Ext → ℂ) : AnalyticAt ℂ q z := by
  apply analyticAt_pi_iff.mpr
  intro α
  simp_rw [woe337_eval_prod]
  exact Finset.analyticAt_fun_prod _ fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i).analyticAt z).pow (α.val i)

private theorem woe337_norm (z : Ext → ℂ) : ‖q z‖ = ‖z‖ ^ m := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α ↦ ?_) ?_
  · rw [woe337_eval_prod, norm_prod]
    simp only [norm_pow]
    calc
      _ ≤ ∏ i, ‖z‖ ^ α.val i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, α.property]
  · classical
    by_cases h : (Finset.univ : Finset Ext).Nonempty
    · obtain ⟨i, -, hi⟩ := Finset.sup_mem_of_nonempty (f := fun i ↦ ‖z i‖₊) h
      rw [Pi.norm_def, ← hi, coe_nnNorm, ← norm_pow, ← woe337_eval_pure σ]
      exact norm_le_pi_norm (q z) (woe337_pure σ i)
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [Pi.norm_def, h, Finset.sup_empty]
      exact (zero_pow (Units.torsionOrder_pos F).ne').le.trans (norm_nonneg _)

private theorem woe337_zero : q 0 = 0 :=
  norm_eq_zero.mp (by rw [woe337_norm, norm_zero, zero_pow (Units.torsionOrder_pos F).ne'])

private theorem woe337_proper : IsProperMap q := by
  refine isProperMap_iff_tendsto_cocompact.mpr
    ⟨continuous_iff_continuousAt.mpr fun z ↦ (woe337_analytic σ z).continuousAt, ?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := DegreeM → ℂ), ← tendsto_norm_atTop_iff_cobounded]
  simp_rw [woe337_norm]
  exact (tendsto_pow_atTop (Units.torsionOrder_pos F).ne').comp tendsto_norm_cocompact_atTop

private def woe337_mixed (i j : Ext) : DegreeM :=
  ⟨Finsupp.single i (m - 1) + Finsupp.single j 1, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single,
      Nat.sub_add_cancel (Units.torsionOrder_pos F)]⟩

private theorem woe337_eval_mixed (z : Ext → ℂ) (i j : Ext) :
    q z (woe337_mixed σ i j) = z i ^ (m - 1) * z j := by
  rw [blockTorsionMonomialMap_apply]
  change eval z (monomial (Finsupp.single i (m - 1) + Finsupp.single j 1) (1 : ℂ)) = _
  rw [← mul_one (1 : ℂ), ← monomial_mul_monomial, map_mul]
  simp only [eval_monomial, one_mul]
  rw [Finsupp.prod_single_index (h := fun n e ↦ z n ^ e) (pow_zero _),
    Finsupp.prod_single_index (h := fun n e ↦ z n ^ e) (pow_zero _), pow_one]

private theorem woe337_range :
    ∃ equations : Finset (MvPolynomial DegreeM ℂ),
      Set.range q = {y | ∀ p ∈ equations, eval y p = 0} := by
  classical
  -- The pure powers detect the origin. The mixed coordinates recover a lift on each chart.
  let P (α : DegreeM) : MvPolynomial DegreeM ℂ :=
    X α ^ m - ∏ j : Ext, X (woe337_pure σ j) ^ α.val j
  let Q (a : Ext × DegreeM) : MvPolynomial DegreeM ℂ :=
    (∏ j : Ext, X (woe337_mixed σ a.1 j) ^ a.2.val j) -
      X a.2 * X (woe337_pure σ a.1) ^ (m - 1)
  refine ⟨Finset.univ.image P ∪ Finset.univ.image Q, Set.ext fun y ↦ ?_⟩
  suffices y ∈ Set.range q ↔
      (∀ α : DegreeM, y α ^ m = ∏ j : Ext, y (woe337_pure σ j) ^ α.val j) ∧
      (∀ (i : Ext) (α : DegreeM),
        (∏ j : Ext, y (woe337_mixed σ i j) ^ α.val j) =
          y α * y (woe337_pure σ i) ^ (m - 1)) by
    simpa only [Set.mem_ofPred_eq, Finset.mem_union, Finset.forall_mem_image,
      Finset.mem_univ, true_implies, P, Q, map_sub, map_pow, map_mul, map_prod, eval_X, sub_eq_zero,
      or_imp, forall_and, Prod.forall] using this
  constructor
  · rintro ⟨z, rfl⟩
    constructor
    · intro α
      rw [woe337_eval_prod, ← Finset.prod_pow]
      simp only [woe337_eval_pure, ← pow_mul, Nat.mul_comm]
    · intro i α
      rw [woe337_eval_pure, woe337_eval_prod]
      simp only [woe337_eval_mixed, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, ← Finsupp.degree_eq_sum, α.property, ← pow_mul]
      rw [mul_comm, Nat.mul_comm m]
  · rintro ⟨hP, hQ⟩
    by_cases h : ∃ i : Ext, y (woe337_pure σ i) ≠ 0
    · obtain ⟨i, hi⟩ := h
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (y (woe337_pure σ i))
        (Units.torsionOrder_pos F)
      let z (j : Ext) := y (woe337_mixed σ i j) / a ^ (m - 1)
      refine ⟨z, funext fun α ↦ ?_⟩
      rw [woe337_eval_prod]
      simp only [z, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
        α.property, hQ]
      rw [← pow_mul, Nat.mul_comm, pow_mul, ha]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hi)
    · push Not at h
      refine ⟨0, (woe337_zero σ).trans (funext fun α ↦ ?_)⟩
      have hα := hP α
      simp only [h, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, α.property,
        zero_pow (Units.torsionOrder_pos F).ne'] at hα
      exact (eq_zero_of_pow_eq_zero hα).symm

private theorem woe337_germ_unique {G G' : (DegreeM → ℂ) → ℂ} (hq : IsProperMap q)
    (he : G' ∘ q =ᶠ[𝓝 0] G ∘ q) : G' =ᶠ[𝓝[Set.range q] 0] G := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  -- Properness excludes the image of the complement of the source ball near zero.
  let bad := q '' (Metric.ball (0 : Ext → ℂ) ε)ᶜ
  have hbad : IsClosed bad := hq.isClosedMap _ Metric.isOpen_ball.isClosed_compl
  have hzero : (0 : DegreeM → ℂ) ∈ badᶜ := by
    rintro ⟨z, hz, hzq⟩
    have hn : ‖z‖ ^ m = 0 := by rw [← woe337_norm σ, hzq, norm_zero]
    rw [norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn)] at hz
    exact hz (Metric.mem_ball_self hε)
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hbad.isOpen_compl.mem_nhds hzero] with y hybad hy
  obtain ⟨z, rfl⟩ := hy
  exact hball z (by
    by_contra hz
    exact hybad ⟨z, hz, rfl⟩)

private theorem woe337_coeff_zero {f : (Ext → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Ext → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hinv : ∀ u : Units.torsion F, f ∘ blockUnitAct F H σ u.val =ᶠ[𝓝 0] f)
    (α : Ext → ℕ) (hα : ¬ m ∣ ∑ i, α i) : p.mvCoeff α = 0 := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Units.torsionOrder_pos F).ne'⟩
  have hmem : Units.mk0 ζ (hζ.ne_zero (Units.torsionOrder_pos F).ne') ∈ rootsOfUnity m ℂ := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      using hζ.pow_eq_one)
  rw [← Units.map_complexEmbedding_torsion F σ] at hmem
  obtain ⟨u, hu, hu'⟩ := Subgroup.mem_map.mp hmem
  have hσ : σ ((u : 𝓞 F) : F) = ζ := congrArg Units.val hu'
  let L : (Ext → ℂ) →L[ℂ] (Ext → ℂ) := ζ • ContinuousLinearMap.id ℂ _
  have hL : L 0 = 0 := map_zero L
  have hinvL : f ∘ L =ᶠ[𝓝 0] f := by
    filter_upwards [hinv ⟨u, hu⟩] with z hz
    simpa only [blockUnitAct, hσ, Function.comp_apply, L, smul_apply,
      ContinuousLinearMap.id_apply] using hz
  have hpL := (hL.symm ▸ hp).compContinuousLinearMap (u := L)
  have he := hpL.mvCoeff_eq_of_eventuallyEq hp hinvL α
  rw [FormalMultilinearSeries.mvCoeff_eq_sum _ rfl,
    FormalMultilinearSeries.mvCoeff_eq_sum _ rfl] at he
  simp only [FormalMultilinearSeries.compContinuousLinearMap,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at he
  have hpow : ζ ^ (∑ i, α i) ≠ 1 := fun h ↦ hα ((hζ.pow_eq_one_iff_dvd _).mp h)
  rw [← FormalMultilinearSeries.mvCoeff_eq_sum _ rfl] at he
  by_contra hc
  exact hpow (mul_right_cancel₀ hc (he.trans (one_mul _).symm))

private def woe337_exponent (β : DegreeM → ℕ) (i : Ext) : ℕ :=
  ∑ j, β j * j.val i

private theorem woe337_exponent_total (β : DegreeM → ℕ) :
    ∑ i, woe337_exponent σ β i = m * ∑ j, β j := by
  simp only [woe337_exponent]
  rw [Finset.sum_comm]
  have h (j : DegreeM) : Finsupp.degree j.val = m := j.property
  simp only [← Finset.mul_sum, ← Finsupp.degree_eq_sum, h, mul_comm _ m]

private theorem woe337_exponent_eval (z : Ext → ℂ) (β : DegreeM → ℕ) :
    ∏ j, q z j ^ β j = ∏ i, z i ^ woe337_exponent σ β i := by
  simp only [woe337_eval_prod, ← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  simp only [woe337_exponent, Finset.prod_pow_eq_pow_sum, mul_comm]

private theorem woe337_exponent_exists (α : Ext →₀ ℕ) (k : ℕ) (hα : α.degree = m * k) :
    ∃ β : DegreeM → ℕ, woe337_exponent σ β = (α : Ext → ℕ) := by
  classical
  induction k generalizing α with
  | zero =>
    have h0 : α = 0 := by simpa only [mul_zero, Finsupp.degree_eq_zero_iff] using hα
    exact ⟨0, funext fun i ↦ by simp only [h0, Finsupp.zero_apply, woe337_exponent,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero]⟩
  | succ k ih =>
    obtain ⟨d, hd, hdm⟩ := Finsupp.exists_le_degree_eq α m
      (by rw [hα]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hsplit : d + (α - d) = α := add_tsub_cancel_of_le hd
    have hdeg : (α - d).degree = m * k := by
      have he := congrArg Finsupp.degree hsplit
      rw [map_add, hdm, hα, Nat.mul_succ] at he
      omega
    obtain ⟨β, hβ⟩ := ih (α - d) hdeg
    let j : DegreeM := ⟨d, hdm⟩
    refine ⟨Pi.single j 1 + β, funext fun i ↦ ?_⟩
    have hj : ∑ l : DegreeM, (Pi.single j 1 : DegreeM → ℕ) l * l.val i = d i := by
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, one_mul, j]
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl, zero_mul]
      · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
    simp only [woe337_exponent, Pi.add_apply, add_mul, Finset.sum_add_distrib, hj]
    rw [show (∑ l : DegreeM, β l * l.val i) = (α - d) i from congrFun hβ i]
    exact congrArg (fun a : Ext →₀ ℕ ↦ a i) hsplit

private theorem woe337_lift_exponents :
    ∃ L : {a : Ext → ℕ // m ∣ ∑ i, a i} → (DegreeM → ℕ),
      Function.Injective L ∧ ∀ a, woe337_exponent σ (L a) = a.val := by
  have h (a : {a : Ext → ℕ // m ∣ ∑ i, a i}) :
      ∃ β, woe337_exponent σ β = a.val := by
    obtain ⟨k, hk⟩ := a.property
    let α : Ext →₀ ℕ := Finsupp.equivFunOnFinite.symm a.val
    exact woe337_exponent_exists σ α k ((Finsupp.degree_eq_sum α).trans hk)
  choose L hL using h
  exact ⟨L, fun a b hab ↦ Subtype.ext ((hL a).symm.trans ((congrArg _ hab).trans (hL b))), hL⟩

private theorem woe337_extend_mul {ι κ R : Type*} [MulZeroClass R]
    {e : ι → κ} (he : Function.Injective e) (w : κ → R) (c : ι → R) :
    (fun b ↦ w b * Function.extend e c 0 b) =
      Function.extend e (fun a ↦ w (e a) * c a) 0 := by
  funext b
  by_cases hb : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [he.extend_apply, he.extend_apply]
  · simp only [Function.extend_apply' _ _ _ hb, Pi.zero_apply, mul_zero]

private theorem woe337_descend {f : (Ext → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hinv : ∀ u : Units.torsion F, f ∘ blockUnitAct F H σ u.val =ᶠ[𝓝 0] f) :
    ∃ G : (DegreeM → ℂ) → ℂ, AnalyticAt ℂ G 0 ∧ G ∘ q =ᶠ[𝓝 0] f := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let D : ℝ≥0 := max 1 (Fintype.card Ext)
  let ρ : ℝ≥0 := s / D
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hs0) hD
  have hDρ : D * ρ = s := mul_div_cancel₀ _ hD.ne'
  have hcard (x : ℝ) (hx : 0 ≤ x) (hxr : x ≤ ρ) :
      Summable fun k ↦ (Fintype.card Ext : ℝ) ^ k * ‖p k‖ * x ^ k := by
    refine (p.summable_norm_mul_pow (hsr.trans_le hp.r_le)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    rw [mul_comm ((Fintype.card Ext : ℝ) ^ k), mul_assoc, ← mul_pow, ← hDρ, NNReal.coe_mul]
    gcongr
    have hcardD : (Fintype.card Ext : ℝ≥0) ≤ D := le_max_right _ _
    exact_mod_cast hcardD
  have hweights := p.summable_norm_mvCoeff_mul_pow (NNReal.coe_nonneg ρ)
    (hcard ρ (NNReal.coe_nonneg ρ) le_rfl)
  -- Lift the surviving exponents and extend their coefficients by zero.
  obtain ⟨L, hL, hLe⟩ := woe337_lift_exponents (H := H) σ
  let c : (DegreeM → ℕ) → ℂ := Function.extend L (fun a ↦ p.mvCoeff a.val) 0
  have hnorm (b : DegreeM → ℕ) :
      ‖c b‖ = Function.extend L (fun a ↦ ‖p.mvCoeff a.val‖) 0 b := by
    by_cases hb : ∃ a, L a = b
    · obtain ⟨a, rfl⟩ := hb
      simp only [c, hL.extend_apply]
    · simp only [c, Function.extend_apply' _ _ _ hb, Pi.zero_apply, norm_zero]
  have htotal (a : {a : Ext → ℕ // m ∣ ∑ i, a i}) :
      m * ∑ j, L a j = ∑ i, a.val i :=
    (woe337_exponent_total σ (L a)).symm.trans (congrArg (fun α ↦ ∑ i, α i) (hLe a))
  have hc : Summable fun b ↦ ‖c b‖ * ((ρ ^ m : ℝ≥0) : ℝ) ^ (∑ j, b j) := by
    simp_rw [hnorm, mul_comm (Function.extend L _ 0 _), woe337_extend_mul hL]
    have hs : Summable (fun a ↦ ((ρ ^ m : ℝ≥0) : ℝ) ^ (∑ j, L a j) * ‖p.mvCoeff a.val‖) := by
      refine (hweights.comp_injective
        (Subtype.val_injective (p := fun a ↦ m ∣ ∑ i, a i))).congr fun a ↦ ?_
      rw [Function.comp_apply, NNReal.coe_pow, ← pow_mul, htotal, mul_comm]
    exact ((hasSum_extend_zero hL).2 hs.hasSum).summable
  obtain ⟨P, hP, -⟩ := TauCeti.exists_hasFPowerSeriesOnBall_tsum (𝕜 := ℂ) c (pow_pos hρ m) hc
  refine ⟨_, hP.analyticAt, ?_⟩
  have hsmall : ∀ᶠ z : Ext → ℂ in 𝓝 0, ‖z‖ < (ρ : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Ext → ℂ) (show (0 : ℝ) < ρ from hρ)] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  filter_upwards [hsmall, Metric.eball_mem_nhds (0 : Ext → ℂ) hp.r_pos] with z hz hzr
  have hzsum := hp.hasSum_mvCoeff hzr (hcard ‖z‖ (norm_nonneg _) hz.le)
  have hsupp : Function.support (fun a : Ext → ℕ ↦ (∏ i, z i ^ a i) • p.mvCoeff a) ⊆
      {a | m ∣ ∑ i, a i} := by
    intro a ha
    by_contra hn
    apply ha
    simp only [woe337_coeff_zero σ hp.hasFPowerSeriesAt hinv a hn, smul_zero]
  have hsub := (hasSum_subtype_iff_of_support_subset hsupp).2 hzsum
  have hqsum := (hasSum_extend_zero hL).2 hsub
  have heval (a : {a : Ext → ℕ // m ∣ ∑ i, a i}) :
      ∏ j, q z j ^ L a j = ∏ i, z i ^ a.val i := by
    rw [woe337_exponent_eval, hLe]
  simp only [zero_add] at hqsum
  change (∑' b : DegreeM → ℕ, (∏ j, q z j ^ b j) • c b) = f z
  refine (tsum_congr fun b ↦ ?_).trans hqsum.tsum_eq
  by_cases hb : ∃ a, L a = b
  · obtain ⟨a, rfl⟩ := hb
    simp only [c, hL.extend_apply, Function.comp_apply, heval]
  · simp only [c, Function.extend_apply' _ _ _ hb, Pi.zero_apply, smul_zero]

end

section

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable (σ : F →+* ℂ)

local notation "Ext" => ComplexEmbedding.Extension H σ
local notation "DegreeM" => {α : Ext →₀ ℕ // α.degree = Units.torsionOrder F}

/-- Paper: Complete Lemma III.3.2.1.19, p. 292. Clause c2, the finite analytic quotient
germ. The monomial map is proper and holomorphic with finite fibres and analytic image.
Pullback along this map identifies the holomorphic function germs on the reduced image at
the origin with the holomorphic germs on the block invariant under `C = μ(F)`.
Functions on the reduced image are represented by ambient holomorphic functions, with
equality tested on the image germ. -/
theorem blockTorsionMonomialMap_analyticQuotient :
    let q := blockTorsionMonomialMap (H := H) σ
    q 0 = 0 ∧
      (∀ z, AnalyticAt ℂ q z) ∧ IsProperMap q ∧
      (∀ y, (q ⁻¹' {y}).Finite) ∧
      (∃ equations : Finset (MvPolynomial DegreeM ℂ),
        Set.range q = {y | ∀ p ∈ equations, MvPolynomial.eval y p = 0}) ∧
      ∀ f : (Ext → ℂ) → ℂ, AnalyticAt ℂ f 0 →
        ((∀ u : Units.torsion F, f ∘ blockUnitAct F H σ u.val =ᶠ[𝓝 0] f) ↔
          ∃ G : (DegreeM → ℂ) → ℂ, AnalyticAt ℂ G 0 ∧ G ∘ q =ᶠ[𝓝 0] f ∧
            ∀ G' : (DegreeM → ℂ) → ℂ, AnalyticAt ℂ G' 0 →
              G' ∘ q =ᶠ[𝓝 0] f → G' =ᶠ[𝓝[Set.range q] 0] G) := by
  let q := blockTorsionMonomialMap (H := H) σ
  have hq0 : q 0 = 0 := woe337_zero σ
  have hproper : IsProperMap q := woe337_proper σ
  refine ⟨hq0, woe337_analytic σ, hproper, ?_, woe337_range σ, ?_⟩
  · intro y
    by_cases hy : y ∈ Set.range q
    · obtain ⟨z, rfl⟩ := hy
      refine (Set.finite_range (fun u : Units.torsion F ↦ blockUnitAct F H σ u.val z)).subset ?_
      intro w hw
      obtain ⟨u, hu⟩ := (blockTorsionMonomialMap_eq_iff σ z w).mp hw.symm
      exact ⟨u, hu.symm⟩
    · exact Set.finite_empty.subset fun z hz ↦ (hy ⟨z, hz⟩).elim
  · intro f hf
    constructor
    · intro hinv
      obtain ⟨G, hG, hGq⟩ := woe337_descend σ hf hinv
      refine ⟨G, hG, hGq, fun G' _ hG'q ↦ ?_⟩
      exact woe337_germ_unique σ hproper (hG'q.trans hGq.symm)
    · rintro ⟨G, -, hGq, -⟩ u
      have hu : Tendsto (blockUnitAct F H σ u.val) (𝓝 0) (𝓝 0) := by
        have hact : blockUnitAct F H σ u.val =
            fun z : Ext → ℂ ↦ σ ((u.val : 𝓞 F) : F) • z := by
          funext z
          rw [blockUnitAct]
        rw [hact]
        simpa only [smul_zero] using
          (continuous_const_smul (σ ((u.val : 𝓞 F) : F))).tendsto (0 : Ext → ℂ)
      filter_upwards [hGq, hGq.comp_tendsto hu] with z hz hzu
      have he := (blockTorsionMonomialMap_eq_iff σ z (blockUnitAct F H σ u.val z)).mpr ⟨u, rfl⟩
      exact hzu.symm.trans ((congrArg G he.symm).trans hz)

end

/-- Paper: Complete Lemma III.3.2.1.19, p. 292. On the rational block the sign involution
interchanges two different points, and a nonconstant square germ descends to a coordinate
of the degree-two monomial map. -/
theorem blockTorsionMonomialMap_rat_witness :
    let σ : ℚ →+* ℂ := algebraMap ℚ ℂ
    let q := blockTorsionMonomialMap (H := ℚ) σ
    Units.torsionOrder ℚ = 2 ∧
      ∃ (τ : ComplexEmbedding.Extension ℚ σ) (u : Units.torsion ℚ)
        (α : {α : ComplexEmbedding.Extension ℚ σ →₀ ℕ // α.degree = Units.torsionOrder ℚ}),
        α.val = Finsupp.single τ 2 ∧
        blockUnitAct ℚ ℚ σ u.val 1 = -1 ∧ (1 : ComplexEmbedding.Extension ℚ σ → ℂ) ≠ -1 ∧
        q 1 = q (-1) ∧ q 0 ≠ q 1 ∧
        let f := fun z : ComplexEmbedding.Extension ℚ σ → ℂ ↦ z τ ^ 2
        let G := fun y ↦ y α
        AnalyticAt ℂ f 0 ∧ (∀ v : Units.torsion ℚ, f ∘ blockUnitAct ℚ ℚ σ v.val =ᶠ[𝓝 0] f) ∧
          AnalyticAt ℂ G 0 ∧ G ∘ q =ᶠ[𝓝 0] f := by
  let σ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let τ : ComplexEmbedding.Extension ℚ σ :=
    ⟨σ, ComplexEmbedding.liesOver_iff.mpr (RingHom.ext fun _ ↦ rfl)⟩
  let u : Units.torsion ℚ := ⟨-1, neg_one_mem_torsion⟩
  have hm : Units.torsionOrder ℚ = 2 :=
    Units.torsionOrder_eq_two_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one)
  let α : {α : ComplexEmbedding.Extension ℚ σ →₀ ℕ // α.degree = Units.torsionOrder ℚ} :=
    ⟨Finsupp.single τ 2, (Finsupp.degree_single τ 2).trans hm.symm⟩
  have hcoord (z : ComplexEmbedding.Extension ℚ σ → ℂ) :
      blockTorsionMonomialMap σ z α = z τ ^ 2 := by
    rw [blockTorsionMonomialMap_apply, MvPolynomial.eval_monomial, one_mul]
    exact Finsupp.prod_single_index (pow_zero _)
  have hsign : blockUnitAct ℚ ℚ σ u.val 1 = -1 := by
    funext i
    simp only [u, blockUnitAct, Units.val_neg, Units.val_one, map_neg, map_one, Pi.smul_apply,
      Pi.one_apply, Pi.neg_apply, smul_eq_mul, mul_one]
  refine ⟨hm, τ, u, α, rfl, hsign, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have he : (1 : ℂ) = -1 := congrFun h τ
    exact (by norm_num : (1 : ℂ) ≠ -1) he
  · exact (blockTorsionMonomialMap_eq_iff σ 1 (-1)).mpr ⟨u, hsign.symm⟩
  · intro h
    have he := congrFun h α
    rw [hcoord, hcoord, Pi.zero_apply, Pi.one_apply, zero_pow (by decide), one_pow] at he
    exact zero_ne_one he
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) τ).analyticAt _).pow 2
  · intro v
    exact Eventually.of_forall fun z ↦ by
      have he := (blockTorsionMonomialMap_eq_iff σ z (blockUnitAct ℚ ℚ σ v.val z)).mpr ⟨v, rfl⟩
      simpa only [Function.comp_apply, hcoord] using (congrFun he α).symm
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) α).analyticAt _
  · exact Eventually.of_forall hcoord

end Masullo.ADIII
