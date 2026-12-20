module

public import Masullo.PartIII.Chapter3.AnalyticGroups.ArchimedeanLogarithm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Masullo.PartIII.Chapter3.AnalyticGroups.BoundedChart_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §§11.1.1–11.1.2, p. 38 (TeX lines 3650–3755). The bounded group chart on a block,
the local `A`-module law and the action of the isogenies (Definition 11.6, Lemmas 11.7–11.8),
the cyclotomic exponential (Example 11.1.1) and the absence of division points in the chart.

Standing hypotheses: `g : Ground F H`, `c : CoherentGenerators g` (condition (1.1.2)), and the
data of Definition 11.6 bundled as `BoundedChart c`: the bound (11.1.2) with constant `C`, a radius
`ρ` as in Lemma 11.5, and `0 < r < ρ/2`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain Filter
open scoped Topology nonZeroDivisors

section Sec11bHelpers

open scoped Classical

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

private theorem archLog_zero' (τ : H →+* ℂ) : archLog c τ 0 = 0 := by
  have h : ∀ 𝔞 : (Ideal (𝓞 F))⁰,
      (0 : ℂ) ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) = 0 := by
    intro 𝔞
    have hne : Ideal.absNorm 𝔞.val ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
    rw [zero_pow hne, zero_div]
  simp only [archLog, h, tsum_zero]

private theorem archLogVec_single (τ : H →+* ℂ) (t : ℂ) :
    archLogVec c (Pi.single τ t) = Pi.single τ (archLog c τ t) := by
  funext j
  exact Pi.apply_single (fun j x ↦ archLog c j x) (fun j ↦ archLog_zero' c j) τ t j

private theorem archExp_spec' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {z : ℂ}
    (hz : ‖z‖ < ρ / 2) : ‖archExp c ρ τ z‖ ≤ ρ ∧ archLog c τ (archExp c ρ τ z) = z := by
  have hz' : ‖(Pi.single τ z : (H →+* ℂ) → ℂ)‖ < ρ / 2 := by rwa [Pi.norm_single]
  obtain ⟨T, ⟨hT, hLT⟩, -⟩ := ((isInverseRadius_iff c).mp hρ).2.2.1 _ hz'
  have hex : ∃ t : ℂ, ‖t‖ ≤ ρ ∧ archLog c τ t = z :=
    ⟨T τ, (norm_le_pi_norm T τ).trans hT, by
      have := congrFun hLT τ
      simpa only [archLogVec, Pi.single_eq_same] using this⟩
  exact Classical.epsilon_spec hex

private theorem archExp_unique' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {z t : ℂ}
    (hz : ‖z‖ < ρ / 2) (ht : ‖t‖ ≤ ρ) (hl : archLog c τ t = z) : t = archExp c ρ τ z := by
  have hz' : ‖(Pi.single τ z : (H →+* ℂ) → ℂ)‖ < ρ / 2 := by rwa [Pi.norm_single]
  obtain ⟨hs, hls⟩ := archExp_spec' c hρ τ hz
  have h := (((isInverseRadius_iff c).mp hρ).2.2.1 _ hz').unique (y₁ := Pi.single τ t) (y₂ := Pi.single τ (archExp c ρ τ z))
    ⟨by rwa [Pi.norm_single], by rw [archLogVec_single, hl]⟩
    ⟨by rwa [Pi.norm_single], by rw [archLogVec_single, hls]⟩
  exact Pi.single_injective τ h

private theorem archExp_archLog' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {t : ℂ}
    (ht : ‖t‖ ≤ ρ) (hl : ‖archLog c τ t‖ < ρ / 2) : archExp c ρ τ (archLog c τ t) = t :=
  (archExp_unique' c hρ τ hl ht rfl).symm

private theorem archExp_zero' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) :
    archExp c ρ τ 0 = 0 := by
  have h := archExp_archLog' c hρ τ (t := 0) (by simpa using ((isInverseRadius_iff c).mp hρ).1.le)
    (by rw [archLog_zero', norm_zero]; linarith [((isInverseRadius_iff c).mp hρ).1])
  rwa [archLog_zero'] at h

private theorem archExp_differentiableOn' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) :
    DifferentiableOn ℂ (archExp c ρ τ) (Metric.ball 0 (ρ / 2)) := by
  have hs : Differentiable ℂ (fun w : ℂ ↦ (Pi.single τ w : (H →+* ℂ) → ℂ)) := by
    rw [differentiable_pi]
    intro j
    by_cases hj : j = τ
    · subst hj
      simp only [Pi.single_eq_same]
      exact differentiable_fun_id
    · simpa only [Pi.single_eq_of_ne hj] using differentiable_const (0 : ℂ)
  have hm : Set.MapsTo (fun w : ℂ ↦ (Pi.single τ w : (H →+* ℂ) → ℂ)) (Metric.ball 0 (ρ / 2))
      (Metric.ball 0 (ρ / 2)) := by
    intro w hw
    simpa only [Metric.mem_ball, dist_zero_right, Pi.norm_single] using hw
  have h := (differentiableOn_pi.mp (((isInverseRadius_iff c).mp hρ).2.2.2.comp hs.differentiableOn hm)) τ
  refine h.congr fun w _ ↦ ?_
  simp only [Function.comp_apply, archExpVec, Pi.single_eq_same]

private theorem archExp_analyticOnNhd' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) :
    AnalyticOnNhd ℂ (archExp c ρ τ) (Metric.ball 0 (ρ / 2)) :=
  (archExp_differentiableOn' c hρ τ).analyticOnNhd Metric.isOpen_ball

private theorem archExp_isOpen_image' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ)
    {s : Set ℂ} (hs : s ⊆ Metric.ball 0 (ρ / 2)) (ho : IsOpen s) :
    IsOpen (archExp c ρ τ '' s) := by
  have hρ0 := ((isInverseRadius_iff c).mp hρ).1
  rcases (archExp_analyticOnNhd' c hρ τ).is_constant_or_isOpen
    (convex_ball (0 : ℂ) (ρ / 2)).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 2) := Metric.mem_ball_self (by linarith)
    have h1 : ((ρ / 4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have e0 := (archExp_spec' c hρ τ (z := 0) (by simpa using h0)).2
    have e1 := (archExp_spec' c hρ τ (z := ((ρ / 4 : ℝ) : ℂ)) (by simpa using h1)).2
    rw [hw 0 h0] at e0
    rw [hw _ h1, e0] at e1
    have : (ρ / 4 : ℝ) = 0 := by exact_mod_cast e1.symm
    linarith
  · exact h s hs ho

private theorem archExp_norm_lt' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {z : ℂ}
    (hz : ‖z‖ < ρ / 2) : ‖archExp c ρ τ z‖ < ρ := by
  have ho := archExp_isOpen_image' c hρ τ le_rfl Metric.isOpen_ball
  have hsub : archExp c ρ τ '' Metric.ball 0 (ρ / 2) ⊆ Metric.closedBall 0 ρ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (archExp_spec' c hρ τ (by simpa using hw)).1
  have hmem : archExp c ρ τ z ∈ interior (Metric.closedBall (0 : ℂ) ρ) :=
    interior_maximal hsub ho ⟨z, by simpa using hz, rfl⟩
  rw [interior_closedBall _ ((isInverseRadius_iff c).mp hρ).1.ne', Metric.mem_ball, dist_zero_right] at hmem
  exact hmem

end Sec11bHelpers


section BlockHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

private theorem blockLog_zero' (σ : F →+* ℂ) : archBlockLog c σ 0 = 0 :=
  funext fun τ ↦ archLog_zero' c τ.1

private theorem blockExp_zero' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (σ : F →+* ℂ) :
    archBlockExp c ρ σ 0 = 0 :=
  funext fun τ ↦ archExp_zero' c hρ τ.1

private theorem blockLog_blockExp' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (σ : F →+* ℂ)
    {z : ComplexEmbedding.Extension H σ → ℂ} (hz : ‖z‖ < ρ / 2) :
    archBlockLog c σ (archBlockExp c ρ σ z) = z :=
  funext fun τ ↦ (archExp_spec' c hρ τ.1 ((norm_le_pi_norm z τ).trans_lt hz)).2

private theorem blockExp_coord_lt' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (σ : F →+* ℂ)
    {z : ComplexEmbedding.Extension H σ → ℂ} (hz : ‖z‖ < ρ / 2)
    (τ : ComplexEmbedding.Extension H σ) : ‖archBlockExp c ρ σ z τ‖ < ρ :=
  archExp_norm_lt' c hρ τ.1 ((norm_le_pi_norm z τ).trans_lt hz)

end BlockHelpers

section Chart

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H}

/-- Paper: Complete Definition III.3.2.1.6, p. 289. The data of the bounded group chart: principalizers obeying
the bound (11.1.2) with constant `C`, a radius `ρ` as in Lemma 11.5 (so `e` is defined), and a
chart radius `0 < r < ρ/2`. -/
structure BoundedChart (c : CoherentGenerators g) where
  /-- The constant of (11.1.2). -/
  C : ℝ
  bound : PrincipalizerBound c C
  /-- The radius of Lemma 11.5. -/
  ρ : ℝ
  inverse : IsInverseRadius c ρ
  /-- The chart radius. -/
  r : ℝ
  r_pos : 0 < r
  r_lt : r < ρ / 2

end Chart

section ChartHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (S : BoundedChart c) (σ : F →+* ℂ)

private theorem BoundedChart.log_exp' {z : ComplexEmbedding.Extension H σ → ℂ} (hz : ‖z‖ < S.r) :
    archBlockLog c σ (archBlockExp c S.ρ σ z) = z :=
  blockLog_blockExp' c S.inverse σ (hz.trans S.r_lt)

private theorem BoundedChart.spec' {X : ComplexEmbedding.Extension H σ → ℂ}
    (hX : X ∈ archBlockExp c S.ρ σ '' Metric.ball 0 S.r) :
    ‖archBlockLog c σ X‖ < S.r ∧ archBlockExp c S.ρ σ (archBlockLog c σ X) = X ∧
      ∀ τ, ‖X τ‖ < S.ρ := by
  obtain ⟨z, hz, rfl⟩ := hX
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [S.log_exp' σ hz]
  exact ⟨hz, rfl, blockExp_coord_lt' c S.inverse σ (hz.trans S.r_lt)⟩

private theorem BoundedChart.mem_domain' {z : ComplexEmbedding.Extension H σ → ℂ}
    (hz : ‖z‖ < S.r) : archBlockExp c S.ρ σ z ∈ archBlockExp c S.ρ σ '' Metric.ball 0 S.r :=
  ⟨z, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩

end ChartHelpers

section Chart

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H}

variable {c : CoherentGenerators g} (S : BoundedChart c) (σ : F →+* ℂ)

local notation "Vσ" => ComplexEmbedding.Extension H σ → ℂ

/-- Paper: Complete Definition III.3.2.1.6, p. 289, (III.3.2.1.6). The chart `U_σ = e_σ(B_r)`, the image of the open
ball `B_r = {z ∈ V_σ : ‖z‖ < r}` (sup norm) under the inverse logarithm on the block. -/
@[expose] def BoundedChart.domain : Set Vσ := archBlockExp c S.ρ σ '' Metric.ball 0 S.r

/-- Paper: Complete Definition III.3.2.1.6, p. 289, (III.3.2.1.6). The sum `X ⊕ Y = e_σ(L_σ(X) + L_σ(Y))`. It is
meaningful when the argument of `e_σ` lies in `B_r`. -/
@[expose] def BoundedChart.add (X Y : Vσ) : Vσ :=
  archBlockExp c S.ρ σ (archBlockLog c σ X + archBlockLog c σ Y)

/-- Paper: Complete Definition III.3.2.1.6, p. 289, (III.3.2.1.6). The action `[a]X = e_σ(σ(a) L_σ(X))` of `a ∈ A`.
It is meaningful when the argument of `e_σ` lies in `B_r`. -/
@[expose] def BoundedChart.smul (a : 𝓞 F) (X : Vσ) : Vσ :=
  archBlockExp c S.ρ σ (σ (a : F) • archBlockLog c σ X)

/-- Paper: Complete Proof of Lemma III.3.2.1.7, p. 289. The inverse of `X = e_σ(z)` is `e_σ(-z)`. -/
@[expose] def BoundedChart.neg (X : Vσ) : Vσ := archBlockExp c S.ρ σ (-archBlockLog c σ X)

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The identity of the local law is zero: `e_σ(0) = 0`. -/
theorem BoundedChart.archBlockExp_zero : archBlockExp c S.ρ σ 0 = 0 := by
  exact blockExp_zero' c S.inverse σ

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The chart `U_σ` is an open neighbourhood of zero. -/
theorem BoundedChart.isOpen_domain : IsOpen (S.domain σ) := by
  have hr := S.r_pos
  have heq : S.domain σ = ⋂ τ : ComplexEmbedding.Extension H σ,
      (fun X : Vσ ↦ X τ) ⁻¹' (archExp c S.ρ τ.1 '' Metric.ball 0 S.r) := by
    ext X
    rw [BoundedChart.domain]
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩ τ
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact ⟨z τ, by
        rw [Metric.mem_ball, dist_zero_right]; exact (norm_le_pi_norm z τ).trans_lt hz, rfl⟩
    · intro h
      choose z hz hzX using h
      refine ⟨z, ?_, funext hzX⟩
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
      intro τ
      simpa only [Metric.mem_ball, dist_zero_right] using hz τ
  rw [heq]
  exact isOpen_iInter_of_finite fun τ ↦
    (archExp_isOpen_image' c S.inverse τ.1 (Metric.ball_subset_ball S.r_lt.le)
      Metric.isOpen_ball).preimage (continuous_apply τ)

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. On the chart, `e_σ ∘ L_σ` is the identity and `L_σ` maps the chart
into `B_r`, so `L_σ : U_σ → B_r` is a bijection with inverse `e_σ`. -/
theorem BoundedChart.archBlockExp_archBlockLog {X : Vσ} (hX : X ∈ S.domain σ) :
    archBlockLog c σ X ∈ Metric.ball 0 S.r ∧ archBlockExp c S.ρ σ (archBlockLog c σ X) = X := by
  obtain ⟨h1, h2, -⟩ := S.spec' σ hX
  exact ⟨by rwa [Metric.mem_ball, dist_zero_right], h2⟩

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The chart map `L_σ` is analytic on `U_σ`. -/
theorem BoundedChart.archBlockLog_analyticOnNhd :
    AnalyticOnNhd ℂ (archBlockLog c σ) (S.domain σ) := by
  intro X hX
  obtain ⟨-, -, hlt⟩ := S.spec' σ hX
  have hρ1 := ((isInverseRadius_iff c).mp S.inverse).2.1
  refine (analyticAt_pi_iff (f := fun τ X ↦ archBlockLog c σ X τ)).mpr fun τ ↦ ?_
  have hτ : X τ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hlt τ).trans hρ1
  exact ((archLog_differentiableOn c S.bound τ.1).analyticOnNhd Metric.isOpen_ball _ hτ).comp_of_eq
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ComplexEmbedding.Extension H σ ↦ ℂ)
      τ).analyticAt X) rfl

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The inverse chart map `e_σ` is analytic on `B_r`. -/
theorem BoundedChart.archBlockExp_analyticOnNhd :
    AnalyticOnNhd ℂ (archBlockExp c S.ρ σ) (Metric.ball 0 S.r) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  refine (analyticAt_pi_iff (f := fun τ z ↦ archBlockExp c S.ρ σ z τ)).mpr fun τ ↦ ?_
  have hτ : z τ ∈ Metric.ball (0 : ℂ) (S.ρ / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_pi_norm z τ).trans_lt (hz.trans S.r_lt)
  exact (archExp_analyticOnNhd' c S.inverse τ.1 _ hτ).comp_of_eq
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ComplexEmbedding.Extension H σ ↦ ℂ)
      τ).analyticAt z) rfl

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. Zero is a right identity of the law on the chart. -/
theorem BoundedChart.add_zero {X : Vσ} (hX : X ∈ S.domain σ) : S.add σ X 0 = X := by
  obtain ⟨-, h2, -⟩ := S.spec' σ hX
  rw [BoundedChart.add, blockLog_zero', _root_.add_zero, h2]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The law is commutative. -/
theorem BoundedChart.add_comm (X Y : Vσ) : S.add σ X Y = S.add σ Y X := by
  simp only [BoundedChart.add, _root_.add_comm]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The sum of two chart points is in the chart whenever it is
defined, i.e. the sum of their logarithms lies in `B_r`. -/
theorem BoundedChart.add_mem {X Y : Vσ} (hX : X ∈ S.domain σ) (hY : Y ∈ S.domain σ)
    (h : ‖archBlockLog c σ X + archBlockLog c σ Y‖ < S.r) : S.add σ X Y ∈ S.domain σ := by
  exact S.mem_domain' σ h

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. Associativity on the common domain of definition. -/
theorem BoundedChart.add_assoc {X Y Z : Vσ} (hX : X ∈ S.domain σ) (hY : Y ∈ S.domain σ)
    (hZ : Z ∈ S.domain σ)
    (h : ‖archBlockLog c σ X‖ + ‖archBlockLog c σ Y‖ + ‖archBlockLog c σ Z‖ < S.r) :
    S.add σ (S.add σ X Y) Z = S.add σ X (S.add σ Y Z) := by
  obtain ⟨hx, -, -⟩ := S.spec' σ hX
  obtain ⟨hy, -, -⟩ := S.spec' σ hY
  obtain ⟨hz, -, -⟩ := S.spec' σ hZ
  have hxy : ‖archBlockLog c σ X + archBlockLog c σ Y‖ < S.r :=
    (norm_add_le _ _).trans_lt (by linarith [norm_nonneg (archBlockLog c σ Z)])
  have hyz : ‖archBlockLog c σ Y + archBlockLog c σ Z‖ < S.r :=
    (norm_add_le _ _).trans_lt (by linarith [norm_nonneg (archBlockLog c σ X)])
  simp only [BoundedChart.add, S.log_exp' σ hxy, S.log_exp' σ hyz, _root_.add_assoc]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. In the logarithm parameter the local sum is addition:
`L_σ(X ⊕ Y) = L_σ(X) + L_σ(Y)` whenever the sum of the logarithms lies in `B_r`, i.e. whenever the
sum is defined. -/
theorem BoundedChart.log_add (X Y : Vσ)
    (h : ‖archBlockLog c σ X + archBlockLog c σ Y‖ < S.r) :
    archBlockLog c σ (S.add σ X Y) = archBlockLog c σ X + archBlockLog c σ Y := by
  rw [BoundedChart.add, S.log_exp' σ h]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. In the logarithm parameter the action of `a ∈ A` is
multiplication by `σ(a)`: `L_σ([a]X) = σ(a) L_σ(X)` whenever `σ(a) L_σ(X)` lies in `B_r`, i.e.
whenever the action is defined. -/
theorem BoundedChart.log_smul (a : 𝓞 F) (X : Vσ)
    (h : ‖σ (a : F) • archBlockLog c σ X‖ < S.r) :
    archBlockLog c σ (S.smul σ a X) = σ (a : F) • archBlockLog c σ X := by
  rw [BoundedChart.smul, S.log_exp' σ h]

/-- Paper: Complete Proof of Lemma III.3.2.1.7, p. 289. Every chart point has an inverse `e_σ(-z)` in the chart,
throughout the chart. -/
theorem BoundedChart.neg_mem_add_neg {X : Vσ} (hX : X ∈ S.domain σ) :
    S.neg σ X ∈ S.domain σ ∧ S.add σ X (S.neg σ X) = 0 := by
  obtain ⟨hx, -, -⟩ := S.spec' σ hX
  have hn : ‖-archBlockLog c σ X‖ < S.r := by rwa [norm_neg]
  refine ⟨S.mem_domain' σ hn, ?_⟩
  rw [BoundedChart.add, BoundedChart.neg, S.log_exp' σ hn, add_neg_cancel]
  exact blockExp_zero' c S.inverse σ

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The unit of `A` acts trivially. -/
theorem BoundedChart.one_smul {X : Vσ} (hX : X ∈ S.domain σ) : S.smul σ 1 X = X := by
  obtain ⟨-, h2, -⟩ := S.spec' σ hX
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [BoundedChart.smul, h1, map_one, _root_.one_smul, h2]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. `[a]([b]X) = [ab]X` where both sides are defined. -/
theorem BoundedChart.smul_smul (a b : 𝓞 F) {X : Vσ} (hX : X ∈ S.domain σ)
    (hb : ‖σ (b : F) • archBlockLog c σ X‖ < S.r)
    (hab : ‖σ ((a * b : 𝓞 F) : F) • archBlockLog c σ X‖ < S.r) :
    S.smul σ a (S.smul σ b X) = S.smul σ (a * b) X := by
  have hm : ((a * b : 𝓞 F) : F) = (a : F) * b := rfl
  simp only [BoundedChart.smul]
  rw [S.log_exp' σ hb, _root_.smul_smul, hm, map_mul]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. `[a + b]X = [a]X ⊕ [b]X` where both sides are defined. -/
theorem BoundedChart.add_smul (a b : 𝓞 F) {X : Vσ} (hX : X ∈ S.domain σ)
    (h : ‖σ (a : F) • archBlockLog c σ X‖ + ‖σ (b : F) • archBlockLog c σ X‖ < S.r) :
    S.smul σ (a + b) X = S.add σ (S.smul σ a X) (S.smul σ b X) := by
  have hm : ((a + b : 𝓞 F) : F) = (a : F) + b := rfl
  simp only [BoundedChart.smul, BoundedChart.add]
  rw [S.log_exp' σ ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt h),
    S.log_exp' σ ((le_add_of_nonneg_left (norm_nonneg _)).trans_lt h), hm, map_add,
    _root_.add_smul]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. `[a](X ⊕ Y) = [a]X ⊕ [a]Y` where both sides are defined. -/
theorem BoundedChart.smul_add (a : 𝓞 F) {X Y : Vσ} (hX : X ∈ S.domain σ) (hY : Y ∈ S.domain σ)
    (h : ‖archBlockLog c σ X‖ + ‖archBlockLog c σ Y‖ < S.r)
    (ha : ‖σ (a : F)‖ * (‖archBlockLog c σ X‖ + ‖archBlockLog c σ Y‖) < S.r) :
    S.smul σ a (S.add σ X Y) = S.add σ (S.smul σ a X) (S.smul σ a Y) := by
  have hxy : ‖archBlockLog c σ X + archBlockLog c σ Y‖ < S.r := (norm_add_le _ _).trans_lt h
  have hn : ∀ W : ComplexEmbedding.Extension H σ → ℂ, ‖W‖ ≤ ‖archBlockLog c σ X‖ + ‖archBlockLog c σ Y‖ →
      ‖σ (a : F) • W‖ < S.r := fun W hW ↦ by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans_lt ha
  rw [BoundedChart.smul, BoundedChart.add, BoundedChart.add, BoundedChart.smul, BoundedChart.smul,
    S.log_exp' σ hxy,
    S.log_exp' σ (hn _ (le_add_of_nonneg_right (norm_nonneg _))),
    S.log_exp' σ (hn _ (le_add_of_nonneg_left (norm_nonneg _))), _root_.smul_add]

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. The sum is analytic on its domain of definition in `U_σ × U_σ`. -/
theorem BoundedChart.add_analyticOnNhd :
    AnalyticOnNhd ℂ (fun p : Vσ × Vσ ↦ S.add σ p.1 p.2)
      {p | p.1 ∈ S.domain σ ∧ p.2 ∈ S.domain σ ∧
        ‖archBlockLog c σ p.1 + archBlockLog c σ p.2‖ < S.r} := by
  rintro ⟨X, Y⟩ ⟨hX, hY, h⟩
  have hL := S.archBlockLog_analyticOnNhd σ
  have hin := ((hL X hX).comp (analyticAt_fst (p := (X, Y)))).add
    ((hL Y hY).comp (analyticAt_snd (p := (X, Y))))
  have he := S.archBlockExp_analyticOnNhd σ (archBlockLog c σ X + archBlockLog c σ Y)
    (by rwa [Metric.mem_ball, dist_zero_right])
  exact he.comp_of_eq hin rfl

/-- Paper: Complete Lemma III.3.2.1.7, p. 289. Each `[a]` is analytic on its domain of definition in `U_σ`. -/
theorem BoundedChart.smul_analyticOnNhd (a : 𝓞 F) :
    AnalyticOnNhd ℂ (S.smul σ a)
      {X | X ∈ S.domain σ ∧ ‖σ (a : F) • archBlockLog c σ X‖ < S.r} := by
  rintro X ⟨hX, h⟩
  have hin := (analyticAt_const (v := σ (a : F))).smul (S.archBlockLog_analyticOnNhd σ X hX)
  exact (S.archBlockExp_analyticOnNhd σ _ (by rwa [Metric.mem_ball, dist_zero_right])).comp_of_eq
    hin rfl

/-- Paper: Complete §III.3.2.1.2. Multiplication by a nonzero `a ∈ A` kills only zero in the chart,
wherever the multiplication is defined. -/
theorem BoundedChart.smul_eq_zero_iff {a : 𝓞 F} (ha : a ≠ 0) {X : Vσ} (hX : X ∈ S.domain σ)
    (h : ‖σ (a : F) • archBlockLog c σ X‖ < S.r) : S.smul σ a X = 0 ↔ X = 0 := by
  obtain ⟨-, h2, -⟩ := S.spec' σ hX
  have hσa : σ (a : F) ≠ 0 := (map_ne_zero σ).mpr (by exact_mod_cast ha)
  constructor
  · intro h0
    have hL := congrArg (archBlockLog c σ) h0
    rw [BoundedChart.smul, S.log_exp' σ h, blockLog_zero', smul_eq_zero] at hL
    rw [← h2, hL.resolve_left hσa]
    exact blockExp_zero' c S.inverse σ
  · rintro rfl
    rw [BoundedChart.smul, blockLog_zero', smul_zero]
    exact blockExp_zero' c S.inverse σ

/-- Paper: Complete Lemma III.3.2.1.8, p. 289. In positive dimension, the partial law (III.3.2.1.6) does not extend
to a holomorphic group law on the whole bounded chart `U_σ`: there is no map `m` on `U_σ × U_σ`
with values in `U_σ`, holomorphic there, associative with identity zero and inverses in `U_σ`,
and agreeing with `⊕` wherever `⊕` is defined. -/
theorem BoundedChart.not_exists_holomorphic_groupLaw
    (hpos : 0 < Fintype.card (ComplexEmbedding.Extension H σ)) :
    ¬ ∃ m : Vσ → Vσ → Vσ,
      (∀ X ∈ S.domain σ, ∀ Y ∈ S.domain σ, m X Y ∈ S.domain σ) ∧
      DifferentiableOn ℂ (fun p : Vσ × Vσ ↦ m p.1 p.2) (S.domain σ ×ˢ S.domain σ) ∧
      (∀ X ∈ S.domain σ, m X 0 = X ∧ m 0 X = X) ∧
      (∀ X ∈ S.domain σ, ∀ Y ∈ S.domain σ, ∀ Z ∈ S.domain σ, m (m X Y) Z = m X (m Y Z)) ∧
      (∀ X ∈ S.domain σ, ∃ Y ∈ S.domain σ, m X Y = 0) ∧
      (∀ X ∈ S.domain σ, ∀ Y ∈ S.domain σ,
        ‖archBlockLog c σ X + archBlockLog c σ Y‖ < S.r → m X Y = S.add σ X Y) := by
  rintro ⟨m, hmaps, hdiff, -, -, -, hagree⟩
  have : Nonempty (ComplexEmbedding.Extension H σ) := Fintype.card_pos_iff.mp hpos
  have hr := S.r_pos
  let v : Vσ := fun _ ↦ 1
  have hvn : ‖v‖ = 1 := by simp only [v, pi_norm_const, norm_one]
  have hnorm : ∀ t : ℂ, ‖t • v‖ = ‖t‖ := fun t ↦ by rw [norm_smul, hvn, mul_one]
  let γ : ℂ → Vσ := fun t ↦ archBlockExp c S.ρ σ (t • v)
  have hγmem : ∀ t ∈ Metric.ball (0 : ℂ) S.r, γ t ∈ S.domain σ := fun t ht ↦
    S.mem_domain' σ (by rw [hnorm]; simpa only [Metric.mem_ball, dist_zero_right] using ht)
  have hγ : DifferentiableOn ℂ γ (Metric.ball 0 S.r) := by
    refine (S.archBlockExp_analyticOnNhd σ).differentiableOn.comp
      ((differentiable_fun_id.smul_const v).differentiableOn) ?_
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rwa [hnorm]
  let f : ℂ → Vσ := fun t ↦ m (γ t) (γ t)
  have hfmem : ∀ t ∈ Metric.ball (0 : ℂ) S.r, f t ∈ S.domain σ := fun t ht ↦
    hmaps _ (hγmem t ht) _ (hγmem t ht)
  have hf : DifferentiableOn ℂ f (Metric.ball 0 S.r) :=
    hdiff.comp (hγ.prodMk hγ) fun t ht ↦ ⟨hγmem t ht, hγmem t ht⟩
  let Fn : ℂ → Vσ := fun t ↦ archBlockLog c σ (f t)
  have hF : AnalyticOnNhd ℂ Fn (Metric.ball 0 S.r) :=
    ((S.archBlockLog_analyticOnNhd σ).differentiableOn.comp hf hfmem).analyticOnNhd
      Metric.isOpen_ball
  have hG : AnalyticOnNhd ℂ (fun t : ℂ ↦ (2 * t) • v) (Metric.ball 0 S.r) := fun _ _ ↦
    (analyticAt_const.mul analyticAt_id).smul analyticAt_const
  have hev : Fn =ᶠ[𝓝 0] fun t ↦ (2 * t) • v := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hr)] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have htr : ‖t • v‖ < S.r := by rw [hnorm]; linarith
    have h2 : ‖t • v + t • v‖ < S.r := by
      rw [← two_smul ℂ (t • v), norm_smul, hnorm, Complex.norm_two]; linarith
    have hm : γ t ∈ S.domain σ := hγmem t (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hLγ : archBlockLog c σ (γ t) = t • v := S.log_exp' σ htr
    show archBlockLog c σ (m (γ t) (γ t)) = (2 * t) • v
    rw [hagree _ hm _ hm (by rw [hLγ]; exact h2), BoundedChart.add, hLγ, S.log_exp' σ h2, two_mul,
      _root_.add_smul]
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball (0 : ℂ) S.r).isPreconnected
    (Metric.mem_ball_self hr) hev
  have ht0 : ((3 * S.r / 4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) S.r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have h1 := (S.spec' σ (hfmem _ ht0)).1
  have h2 : Fn ((3 * S.r / 4 : ℝ) : ℂ) = (2 * ((3 * S.r / 4 : ℝ) : ℂ)) • v := heq ht0
  change ‖Fn ((3 * S.r / 4 : ℝ) : ℂ)‖ < S.r at h1
  rw [h2, hnorm, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h1
  linarith

end Chart

section ChartWitness

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Definition III.3.2.1.6, p. 289; non-vacuity. Under the bound (III.3.2.1.2), the chart data exist
(take `ρ` from Lemma 11.5 and `r = ρ/4`). -/
theorem boundedChart_nonempty {C : ℝ} (hC : PrincipalizerBound c C) :
    Nonempty (BoundedChart c) := by
  obtain ⟨ρ, hρ⟩ := exists_isInverseRadius c hC
  have hρ0 : 0 < ρ := ((isInverseRadius_iff c).mp hρ).1
  exact ⟨⟨C, hC, ρ, hρ, ρ / 4, by linarith, by linarith⟩⟩

/-- Paper: Complete Definition III.3.2.1.6, p. 289; joint non-vacuity witness over `F = H = ℚ`. -/
theorem rational_boundedChart :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g), Nonempty (BoundedChart c) := by
  obtain ⟨g, c, -, hC⟩ := rational_principalizerBound
  exact ⟨g, c, boundedChart_nonempty c hC⟩

end ChartWitness

section ScalarExpansion

open PowerSeries

-- Keep the same coefficients for analytic germs and formal substitution.
private def Expands (f : ℂ → ℂ) (P : PowerSeries ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ coeff n P * z ^ n) (f z)

variable {f u : ℂ → ℂ} {P Q : PowerSeries ℂ}

private theorem expands_iff :
    Expands f P ↔ HasFPowerSeriesAt f (.ofScalars ℂ (fun n ↦ coeff n P)) 0 := by
  simp only [Expands, hasFPowerSeriesAt_iff, FormalMultilinearSeries.coeff_ofScalars,
    smul_eq_mul, zero_add, mul_comm]

private theorem exists_expansion (hf : AnalyticAt ℂ f 0) : ∃ P, Expands f P := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨mk p.coeff, ?_⟩
  simpa only [Expands, coeff_mk, smul_eq_mul, zero_add, mul_comm] using
    hasFPowerSeriesAt_iff.mp hp

private theorem Expands.unique (hf : Expands f P) (hu : Expands u Q)
    (h : f =ᶠ[𝓝 0] u) : P = Q := by
  have e := (expands_iff.mp hf).eq_formalMultilinearSeries_of_eventually (expands_iff.mp hu) h
  ext n
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) e

private theorem Expands.constant (hf : Expands f P) : P.constantCoeff = f 0 := by
  have h : (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ coeff n P)).coeff 0 = f 0 :=
    (expands_iff.mp hf).coeff_zero 1
  rwa [FormalMultilinearSeries.coeff_ofScalars, coeff_zero_eq_constantCoeff_apply] at h

private theorem Expands.tail (hf : Expands f P) :
    Expands (dslope f 0) (mk fun n ↦ coeff (n + 1) P) := by
  simpa only [Expands, coeff_mk, smul_eq_mul, zero_add, mul_comm,
    FormalMultilinearSeries.coeff_fslope, FormalMultilinearSeries.coeff_ofScalars] using
    hasFPowerSeriesAt_iff.mp (expands_iff.mp hf).dslope_fslope

private theorem Expands.mul_add_const (hf : Expands f P) (hu : Expands u Q) (a : ℂ) :
    Expands (fun z ↦ f z * u z + a) (P * Q + C a) := by
  filter_upwards [hf, hu] with z hz hw
  have hm := hasSum_sum_range_mul_of_summable_norm hz.summable.norm hw.summable.norm
  rw [hz.tsum_eq, hw.tsum_eq] at hm
  have hc : HasSum (fun n ↦ coeff n (C a) * z ^ n) a := by
    simpa only [coeff_zero_C, pow_zero, mul_one] using
      (hasSum_single (f := fun n ↦ coeff n (C a) * z ^ n) 0
        (fun n hn ↦ by rw [coeff_C, ite_eq_right hn, zero_mul]))
  convert hm.add hc using 1
  funext n
  rw [map_add, add_mul, coeff_mul, Finset.sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i P * coeff j Q * z ^ n)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have he : z ^ n = z ^ k * z ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [he]
  ring

-- Split off the outer constant term. Since P has no constant term, the
-- coefficient of degree n uses the composed tail only in degrees below n.
private theorem Expands.subst (hf : Expands f P) (hf0 : f 0 = 0) (hu : Expands u Q)
    {R : PowerSeries ℂ} (hr : Expands (u ∘ f) R) : R = Q.subst P := by
  have hP := hf.constant.trans hf0
  have hs := HasSubst.of_constantCoeff_zero' hP
  ext n
  induction n using Nat.strong_induction_on generalizing u Q R with
  | ind n ih =>
    obtain ⟨T, ht⟩ := exists_expansion
      ((expands_iff.mp hu.tail).analyticAt.comp_of_eq
        (expands_iff.mp hf).analyticAt hf0)
    have er : R = P * T + C (u 0) := by
      refine hr.unique (hf.mul_add_const ht (u 0)) (Eventually.of_forall fun z ↦ ?_)
      simpa only [Function.comp_apply, sub_zero, smul_eq_mul, sub_add_cancel] using
        (congrArg (· + u 0) (sub_smul_dslope u 0 (f z))).symm
    have eq : Q.subst P = P * (mk (fun k ↦ coeff (k + 1) Q)).subst P + C (u 0) := by
      refine (congrArg (fun A : PowerSeries ℂ ↦ A.subst P) (eq_X_mul_shift_add_const Q)).trans ?_
      rw [subst_add hs, subst_mul hs, subst_X hs, subst_C, hu.constant, PowerSeries.C_apply]
    rw [er, eq, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    obtain ⟨i, j⟩ := ij
    have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp only [hi, coeff_zero_eq_constantCoeff_apply, hP, zero_mul]
    · exact congrArg (coeff i P * ·) (ih j (by omega) hu.tail ht)

private theorem cancel_log_subst {L : PowerSeries ℂ} (hL : L.constantCoeff = 0)
    (h1 : coeff 1 L = 1) (hp : P.constantCoeff = 0) (hq : Q.constantCoeff = 0)
    (he : L.subst P = L.subst Q) : P = Q := by
  have hu : IsUnit (coeff 1 L) := h1.symm ▸ isUnit_one
  have hs := HasSubst.of_constantCoeff_zero' hL
  have ht := HasSubst.of_constantCoeff_zero' hp
  have hv := HasSubst.of_constantCoeff_zero' hq
  have h := congrArg (fun A : PowerSeries ℂ ↦ (L.substInvOfIsUnit hu).subst A) he
  rwa [← subst_comp_subst_apply hs ht, ← subst_comp_subst_apply hs hv,
    subst_substInvOfIsUnit_left L hL, subst_X ht, subst_X hv] at h

end ScalarExpansion

section IsogenyHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

private theorem sec11b_isogeny_input_zero (I : (Ideal (𝓞 F))⁰) :
    (((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
  rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]

private theorem sec11b_twistedLog_zero (σ : Gal(H/F)) :
    ((idealLog c).map σ.toRingHom).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff, map_zero]

private theorem sec11b_isogeny_constantCoeff (I : (Ideal (𝓞 F))⁰) :
    (isogenySeries c I).constantCoeff = 0 := by
  rw [isogenySeries, PowerSeries.constantCoeff_subst_of_constantCoeff_zero'
    (sec11b_isogeny_input_zero c I), PowerSeries.constantCoeff_substInvOfIsUnit, map_zero]

private theorem sec11b_isogeny_log (I : (Ideal (𝓞 F))⁰) :
    ((idealLog c).map (g.sigma I).toRingHom).subst (isogenySeries c I) =
      ((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c := by
  rw [isogenySeries, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.substInvOfIsUnit _ _)
    (.of_constantCoeff_zero' (sec11b_isogeny_input_zero c I)),
    PowerSeries.subst_substInvOfIsUnit_right _ (sec11b_twistedLog_zero c (g.sigma I))]
  exact PowerSeries.subst_X (.of_constantCoeff_zero' (sec11b_isogeny_input_zero c I))

end IsogenyHelpers

section Isogeny

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Lemma III.3.2.1.7, p. 289 (evaluation of a complex power series). The value at `T` of a
power series over `ℂ`, as the unconditional sum `∑ₙ aₙ Tⁿ` (zero where not summable). -/
@[expose] def seriesEval (P : PowerSeries ℂ) (T : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n P * T ^ n

/-- Paper: Complete Lemma III.3.2.1.7, p. 289, (III.3.2.1.7), as an identity of formal power series over `ℂ`.
Applying `τ` to the coefficients of the defining identity of the isogeny `Φ_𝔞`
(Definition 1.8) gives `ℓ_{τ∘σ_𝔞}(τ(Φ_𝔞)(T)) = τ(π_𝔞) ℓ_τ(T)`. -/
theorem isogeny_archLogSeries (τ : H →+* ℂ) (𝔞 : (Ideal (𝓞 F))⁰) :
    (archLogSeries c (τ.comp ((g.sigma 𝔞 : Gal(H/F)) : H →+* H))).subst
        ((isogenySeries c 𝔞).map τ) =
      τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) • archLogSeries c τ := by
  have hΦ := PowerSeries.HasSubst.of_constantCoeff_zero' (sec11b_isogeny_constantCoeff c 𝔞)
  have hm : archLogSeries c (τ.comp ((g.sigma 𝔞 : Gal(H/F)) : H →+* H)) =
      ((idealLog c).map (g.sigma 𝔞).toRingHom).map τ := by
    rw [archLogSeries, PowerSeries.map_comp]
    rfl
  have hs := PowerSeries.map_subst hΦ (h := τ) ((idealLog c).map (g.sigma 𝔞).toRingHom)
  rw [sec11b_isogeny_log] at hs
  have hsm : PowerSeries.map τ (((idealPrincipalizer c 𝔞 : 𝓞 H) : H) • idealLog c) =
      τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) • PowerSeries.map τ (idealLog c) := by
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, map_mul]
  rw [hm, archLogSeries, ← hsm]
  exact hs.symm

/-- Paper: Complete Lemma III.3.2.1.7, p. 289, (III.3.2.1.7), on germs. Under the bound (III.3.2.1.2), near `T = 0`, the
analytic function `τ(Φ_𝔞)` satisfies `ℓ_{τ∘σ_𝔞}(τ(Φ_𝔞)(T)) = τ(π_𝔞) ℓ_τ(T)`. -/
theorem isogeny_archLog_germ {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ)
    (𝔞 : (Ideal (𝓞 F))⁰) :
    ∀ᶠ T in 𝓝 (0 : ℂ),
      archLog c (τ.comp ((g.sigma 𝔞 : Gal(H/F)) : H →+* H))
          (seriesEval ((isogenySeries c 𝔞).map τ) T) =
        τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) * archLog c τ T := by
  obtain ⟨ρ, hρ⟩ := exists_isInverseRadius c hC
  have hpos := half_pos ((isInverseRadius_iff c).mp hρ).1
  let σ := τ.comp ((g.sigma 𝔞 : Gal(H/F)) : H →+* H)
  let a := τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)
  let u : ℂ → ℂ := fun z ↦ a * archLog c τ z
  have hu : Expands u (a • archLogSeries c τ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    simpa only [u, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc] using
      (archLog_eq_tsum_coeff c hC τ hz).mul_left a
  have hu0 : u 0 = 0 := by simp only [u, archLog_zero', mul_zero]
  have hua := (expands_iff.mp hu).analyticAt
  -- Construct the analytic isogeny first, then identify its Taylor series by
  -- cancelling the twisted logarithm in the formal identity.
  let f := archExp c ρ σ ∘ u
  have hf0 : f 0 = 0 := by simp only [f, Function.comp_apply, hu0, archExp_zero' c hρ]
  obtain ⟨P, hp⟩ := exists_expansion
    ((archExp_analyticOnNhd' c hρ σ 0 (Metric.mem_ball_self hpos)).comp_of_eq hua hu0)
  have he : archLog c σ ∘ f =ᶠ[𝓝 0] u := by
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      simpa only [hu0] using hua.continuousAt.tendsto
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : ℂ) hpos)] with z hz
    rw [dist_zero_right] at hz
    exact (archExp_spec' c hρ σ hz).2
  have hl : Expands (archLog c σ) (archLogSeries c σ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact archLog_eq_tsum_coeff c hC σ (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hr : Expands (archLog c σ ∘ f) (a • archLogSeries c τ) :=
    expands_iff.mpr ((expands_iff.mp hu).congr he.symm)
  have hP : P = (isogenySeries c 𝔞).map τ := by
    refine cancel_log_subst (hl.constant.trans (archLog_zero' c σ)) ?_
      (hp.constant.trans hf0) ?_ ((hp.subst hf0 hl hr).symm.trans (isogeny_archLogSeries c τ 𝔞).symm)
    · rw [archLogSeries, PowerSeries.coeff_map, idealLog_linear, map_one]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, sec11b_isogeny_constantCoeff, map_zero]
  rw [← hP]
  filter_upwards [hp, he] with z hz hez
  rw [seriesEval, hz.tsum_eq]
  exact hez

end Isogeny

section CyclotomicHelpers

private theorem sec11b_rat_gal_subsingleton : Subsingleton Gal(ℚ/ℚ) :=
  ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    have hσ := σ.commutes x
    have hτ := τ.commutes x
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hσ hτ
    rw [hσ, hτ]⟩

private theorem sec11b_mapAlgEquiv_rat (σ : Gal(ℚ/ℚ)) (x : 𝓞 ℚ) :
    RingOfIntegers.mapAlgEquiv σ x = x := by
  have : Subsingleton Gal(ℚ/ℚ) := sec11b_rat_gal_subsingleton
  rw [Subsingleton.elim σ 1]
  ext
  rfl

private theorem sec11b_finrank_rat : Module.finrank ℤ (𝓞 ℚ) = 1 := by
  have e : 𝓞 ℚ ≃ₗ[ℤ] ℤ := AddEquiv.toIntLinearEquiv Rat.ringOfIntegersEquiv.toAddEquiv
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

private theorem sec11b_absNorm_span_natCast (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, sec11b_finrank_rat, pow_one]

private theorem sec11b_ideal_eq_span_absNorm (I : Ideal (𝓞 ℚ)) :
    I = Ideal.span {(Ideal.absNorm I : 𝓞 ℚ)} := by
  have : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
      Rat.ringOfIntegersEquiv.symm.surjective
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal I
  set k : ℤ := Rat.ringOfIntegersEquiv x
  have hspan : Ideal.span {x} = Ideal.span {(k.natAbs : 𝓞 ℚ)} := by
    rcases Int.natAbs_eq k with h | h
    · have hx' : x = (k.natAbs : 𝓞 ℚ) := by
        apply Rat.ringOfIntegersEquiv.injective
        rw [map_natCast]
        exact h
      rw [hx']
    · have hx' : x = -(k.natAbs : 𝓞 ℚ) := by
        apply Rat.ringOfIntegersEquiv.injective
        rw [map_neg, map_natCast]
        exact h
      rw [hx', Ideal.span_singleton_neg]
  have hI : I = Ideal.span {(k.natAbs : 𝓞 ℚ)} := by
    rw [hx]
    exact hspan
  rw [hI, sec11b_absNorm_span_natCast]

private theorem sec11b_absNorm_injective :
    Function.Injective fun I : (Ideal (𝓞 ℚ))⁰ ↦ Ideal.absNorm I.val := by
  intro I J h
  apply Subtype.ext
  rw [sec11b_ideal_eq_span_absNorm I.val, sec11b_ideal_eq_span_absNorm J.val]
  simp only at h
  rw [h]

private theorem sec11b_principalizer_eq {g : Ground ℚ ℚ} (c : CoherentGenerators g)
    (hc : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) (I : (Ideal (𝓞 ℚ))⁰) :
    idealPrincipalizer c I = (Ideal.absNorm I.val : 𝓞 ℚ) := by
  obtain ⟨I, hI⟩ := I
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun I : Ideal (𝓞 ℚ) ↦
    ∀ hI : I ∈ (Ideal (𝓞 ℚ))⁰, idealPrincipalizer c ⟨I, hI⟩ = (Ideal.absNorm I : 𝓞 ℚ))
    I ?_ ?_ ?_ hI
  · intro h0
    exact absurd h0 (zero_notMem_nonZeroDivisors)
  · intro u hu hu0
    have hu1 : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu1
    have h := congrArg Prod.fst (primePairProduct_eq c ⟨⊤, hu0⟩ [] (Subtype.ext (by
      simp only [List.map_nil, List.prod_nil, OneMemClass.coe_one, Ideal.one_eq_top])))
    rw [Ideal.absNorm_top, Nat.cast_one]
    exact h.symm
  · intro a q ha hq ih hqa
    have ha' : a ∈ (Ideal (𝓞 ℚ))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr ha
    have hq0 : q ≠ ⊥ := hq.ne_zero
    let v : HeightOneSpectrum (𝓞 ℚ) := ⟨q, Ideal.isPrime_of_prime hq, hq0⟩
    have hv : idealPrincipalizer c (primeIdeal v) = c.pi v := by
      have h := congrArg Prod.fst (primePairProduct_eq c (primeIdeal v) [v] (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]))
      change c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) 1 =
        idealPrincipalizer c (primeIdeal v) at h
      rw [map_one, mul_one] at h
      exact h.symm
    have hsplit : (⟨q * a, hqa⟩ : (Ideal (𝓞 ℚ))⁰) = primeIdeal v * ⟨a, ha'⟩ := Subtype.ext rfl
    rw [hsplit, idealPrincipalizer_mul, sec11b_mapAlgEquiv_rat, hv, ih ha', hc, map_mul,
      Nat.cast_mul]

end CyclotomicHelpers

section Cyclotomic

open Complex

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g}

/-- Paper: Complete Example III.3.2.1.9, p. 290, (ADIII 11.1.8), first formula. For `F = ℚ` with `π_p = p`, on the
open unit disk `ℓ(T) = ∑_{n ≥ 1} Tⁿ/n = -log(1 - T)`. -/
theorem cyclotomic_archLog (hc : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) (τ : ℚ →+* ℂ)
    {T : ℂ} (hT : ‖T‖ < 1) : archLog c τ T = -Complex.log (1 - T) := by
  have hterm : ∀ I : (Ideal (𝓞 ℚ))⁰,
      T ^ Ideal.absNorm I.val / τ ((idealPrincipalizer c I : 𝓞 ℚ) : ℚ) =
        (fun n : ℕ ↦ T ^ n / n) ((fun I : (Ideal (𝓞 ℚ))⁰ ↦ Ideal.absNorm I.val) I) := by
    intro I
    rw [sec11b_principalizer_eq c hc I, RingOfIntegers.coe_eq_algebraMap, map_natCast,
      map_natCast]
  have hsupp : Function.support (fun n : ℕ ↦ T ^ n / n) ⊆
      Set.range fun I : (Ideal (𝓞 ℚ))⁰ ↦ Ideal.absNorm I.val := by
    intro n hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [Function.mem_support, pow_zero, Nat.cast_zero, div_zero, ne_eq,
        not_true_eq_false] at hn
    have hne : Ideal.span {(n : 𝓞 ℚ)} ≠ ⊥ := by
      intro hbot
      have h0 := congrArg Ideal.absNorm hbot
      rw [sec11b_absNorm_span_natCast, Ideal.absNorm_bot] at h0
      exact hn0 h0
    exact ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩,
      sec11b_absNorm_span_natCast n⟩
  rw [archLog, tsum_congr hterm]
  exact (sec11b_absNorm_injective.tsum_eq hsupp).trans
    (Complex.hasSum_taylorSeries_neg_log hT).tsum_eq

/-- Paper: Complete Example III.3.2.1.9, p. 290, (ADIII 11.1.8), second formula. For `F = ℚ` with `π_p = p`, the
inverse of Lemma 11.5 is `e(z) = 1 - exp(-z)` on its domain. -/
theorem cyclotomic_archExp (hc : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) {ρ : ℝ}
    (hρ : IsInverseRadius c ρ) (τ : ℚ →+* ℂ) {z : ℂ} (hz : ‖z‖ < ρ / 2) :
    archExp c ρ τ z = 1 - Complex.exp (-z) := by
  have hρ1 := ((isInverseRadius_iff c).mp hρ).2.1
  obtain ⟨ht, hl⟩ := archExp_spec' c hρ τ hz
  generalize archExp c ρ τ z = t at ht hl ⊢
  have ht1 : ‖t‖ < 1 := ht.trans_lt hρ1
  rw [cyclotomic_archLog hc τ ht1] at hl
  have hne : 1 - t ≠ 0 := by
    intro h0
    have h1 : t = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at ht1
    exact lt_irrefl _ ht1
  have he : Complex.exp (-z) = 1 - t := by
    rw [← hl, neg_neg, Complex.exp_log hne]
  rw [he, sub_sub_cancel]

/-- Paper: Complete Example III.3.2.1.9, p. 290, (ADIII 11.1.8), third formula. For `F = ℚ` with `π_p = p`, the
transported addition on the chart is `X ⊕ Y = X + Y - XY`. -/
theorem cyclotomic_add (hc : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) (S : BoundedChart c)
    (σ : ℚ →+* ℂ) {X Y : ComplexEmbedding.Extension ℚ σ → ℂ} (hX : X ∈ S.domain σ)
    (hY : Y ∈ S.domain σ) (h : ‖archBlockLog c σ X + archBlockLog c σ Y‖ < S.r) :
    S.add σ X Y = X + Y - X * Y := by
  obtain ⟨-, -, hXlt⟩ := S.spec' σ hX
  obtain ⟨-, -, hYlt⟩ := S.spec' σ hY
  have hρ1 := ((isInverseRadius_iff c).mp S.inverse).2.1
  funext τ
  have hτ : ‖(archBlockLog c σ X + archBlockLog c σ Y) τ‖ < S.ρ / 2 :=
    (norm_le_pi_norm _ τ).trans_lt (h.trans S.r_lt)
  have hX1 : ‖X τ‖ < 1 := (hXlt τ).trans hρ1
  have hY1 : ‖Y τ‖ < 1 := (hYlt τ).trans hρ1
  have hXne : 1 - X τ ≠ 0 := fun h0 ↦ by
    rw [← sub_eq_zero.mp h0, norm_one] at hX1; exact lt_irrefl _ hX1
  have hYne : 1 - Y τ ≠ 0 := fun h0 ↦ by
    rw [← sub_eq_zero.mp h0, norm_one] at hY1; exact lt_irrefl _ hY1
  change archExp c S.ρ τ.1 ((archBlockLog c σ X + archBlockLog c σ Y) τ) = X τ + Y τ - X τ * Y τ
  rw [cyclotomic_archExp hc S.inverse τ.1 hτ, Pi.add_apply]
  change 1 - Complex.exp (-(archLog c τ.1 (X τ) + archLog c τ.1 (Y τ))) = _
  rw [cyclotomic_archLog hc τ.1 hX1, cyclotomic_archLog hc τ.1 hY1, neg_add, neg_neg, neg_neg,
    Complex.exp_add, Complex.exp_log hXne, Complex.exp_log hYne]
  ring

/-- Paper: Complete Example III.3.2.1.9, p. 290. The entire extension `z ↦ 1 - exp(-z)` of `e` has period
group `2πiℤ`. -/
theorem cyclotomic_periods :
    {w : ℂ | Function.Periodic (fun z : ℂ ↦ 1 - Complex.exp (-z)) w} =
      (AddSubgroup.zmultiples (2 * Real.pi * I) : Set ℂ) := by
  ext w
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · intro h
    have h0 := h 0
    simp only [zero_add, neg_zero, Complex.exp_zero, sub_self, sub_eq_zero] at h0
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h0.symm
    refine ⟨-k, ?_⟩
    rw [Int.cast_neg, neg_mul, ← hk, neg_neg]
  · rintro ⟨k, rfl⟩ z
    have h1 : Complex.exp (-((k : ℂ) * (2 * Real.pi * I))) = 1 := by
      rw [← neg_mul, ← Int.cast_neg]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    simp only [neg_add, Complex.exp_add, h1, mul_one]

/-- Paper: Complete Example III.3.2.1.9, p. 290. For `n ≥ 2`, the class of `z = 2πi/n` in `ℂ/2πiℤ` has
order `n`. -/
theorem cyclotomic_addOrderOf {n : ℕ} (hn : 2 ≤ n) :
    addOrderOf ((2 * Real.pi * I / n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 * Real.pi * I)) = n := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have key : ∀ m : ℕ, m • ((2 * Real.pi * I / n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 * Real.pi * I))
      = 0 ↔ ∃ k : ℤ, (k : ℂ) * n = m := by
    intro m
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul, nsmul_eq_mul]
    refine exists_congr fun k ↦ ?_
    constructor
    · intro h
      field_simp at h
      linear_combination h
    · intro h
      rw [← h]
      field_simp
  rw [addOrderOf_eq_iff hn0]
  refine ⟨(key n).mpr ⟨1, by simp⟩, fun m hm hm0 h ↦ ?_⟩
  obtain ⟨k, hk⟩ := (key m).mp h
  have hk' : k * (n : ℤ) = m := by exact_mod_cast hk
  rcases le_or_gt k 0 with hk0 | hk0
  · nlinarith
  · nlinarith

/-- Paper: Complete Example III.3.2.1.9, p. 290. For `n ≥ 2` and `z = 2πi/n`, `1 - e(z) = exp(-2πi/n)` is a
primitive `n`-th root of unity. -/
theorem cyclotomic_isPrimitiveRoot {n : ℕ} (hn : 2 ≤ n) :
    IsPrimitiveRoot (1 - (1 - Complex.exp (-(2 * Real.pi * I / n)))) n := by
  rw [sub_sub_cancel, Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp n (by omega)).inv

/-- Paper: Complete Example III.3.2.1.9, p. 290. For `n ≥ 2` and `z = 2πi/n`, `ℚ(e(z)) = ℚ(ζₙ)` inside `ℂ`,
for any primitive `n`-th root of unity `ζₙ`. -/
theorem cyclotomic_adjoin {n : ℕ} (hn : 2 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    IntermediateField.adjoin ℚ {1 - Complex.exp (-(2 * Real.pi * I / n))} =
      IntermediateField.adjoin ℚ {ζ} := by
  have hη : IsPrimitiveRoot (Complex.exp (-(2 * Real.pi * I / n))) n := by
    have h := cyclotomic_isPrimitiveRoot hn
    rwa [sub_sub_cancel] at h
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hη.pow_eq_one
    rw [← hi]
    exact sub_mem (one_mem _) (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i)
  · rw [IntermediateField.adjoin_simple_le_iff]
    obtain ⟨i, -, hi⟩ := hη.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [← hi]
    have hmem : Complex.exp (-(2 * Real.pi * I / n)) ∈
        IntermediateField.adjoin ℚ {1 - Complex.exp (-(2 * Real.pi * I / n))} := by
      have h1 := sub_mem (one_mem _)
        (IntermediateField.mem_adjoin_simple_self ℚ (1 - Complex.exp (-(2 * Real.pi * I / n))))
      rwa [sub_sub_cancel] at h1
    exact pow_mem hmem i

end Cyclotomic

end Masullo.ADIII
