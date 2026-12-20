module

public import Masullo.PartIII.Chapter3.AnalyticGroups.ArchimedeanLogarithm
public import Masullo.PartIII.Chapter2.PointField.Stabilizers
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
import Masullo.PartIII.Chapter3.AnalyticGroups.ComplexMultiplication_Imports
import Masullo.Meta.StandardResult

/-! Complete, Part III, Chapter 3.

ADIII v1, §11.1.3, pp. 39–40 (TeX lines 3755–3919). Comparison with elliptic curves with
complex multiplication: the CM period lattice (Definition 11.9), the analytic comparison
(Proposition 11.10), the Weber function on a chart (Definition 11.11, Lemma 11.12), the class
number one remark, Example 11.1.2 and the integral comparison (Lemma 11.13).

Interfaces. Mathlib has no theory of complex multiplication or of the analytic uniformization of
an elliptic curve. Definition 11.9 is therefore a structure `CMUniformization E τ` recording the
load-bearing data: the period lattice (a Mathlib `PeriodPair`), the uniformization
`exp_{E,τ} : ℂ → E_τ(ℂ)` as a surjective additive map with kernel `Λ_τ` given off `Λ_τ` by the
Weierstrass functions attached to the invariant differential `dx/(2y + a₁x + a₃)` of the model,
the action `[a]_{E_τ}` normalized by `exp(σ(a) z) = [a] exp(z)`, and the exact multiplier ring
`σ(A)` of `Λ_τ`. The `H`-rationality of the endomorphisms is not recorded; it enters only through
the cited reciprocity theorem in Lemma 11.12. The Weber function of Definition 11.11 is the
structure `CMWeber`, whose `H`-rationality is recorded (a polynomial in the coordinates, since its
only pole is at the origin).

Standing hypotheses: `F` imaginary quadratic (`[F : ℚ] = 2`, totally complex), `g : Ground F H`,
`c : CoherentGenerators g`, the archimedean bound (11.1.2) and a radius as in Lemma 11.5, passed
explicitly to each statement. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain Filter PeriodPair
open scoped Topology nonZeroDivisors

section Interface

variable (F : Type*) {H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Definition III.3.2.1.10, p. 290, (III.3.2.1.9). Interface for the chosen CM period lattice at an
embedding `τ : H → ℂ` (with `σ = τ|_F`) of an elliptic curve `E/H` with CM by `A = 𝓞 F`. The
uniformization `exp_{E,τ} : ℂ → E_τ(ℂ)` is surjective and additive with kernel `Λ_τ`
(so `ℂ/Λ_τ ≅ E_τ(ℂ)`); off `Λ_τ` it is `z ↦ (℘(z) - b₂/12, (℘'(z) - a₁x - a₃)/2)`, the
uniformization belonging to the invariant differential of the model. The endomorphism `[a]_E` acts
on the tangent line by `a`: `[a] exp(z) = exp(σ(a) z)`; and the multipliers of `Λ_τ` are exactly
`σ(A)` (CM by the full ring `A`). -/
structure CMUniformization (E : WeierstrassCurve H) (τ : H →+* ℂ) where
  /-- A basis of the period lattice `Λ_τ`. -/
  periods : PeriodPair
  /-- The uniformization `exp_{E,τ}`. -/
  exp : ℂ →+ (E.map τ).toAffine.Point
  exp_surjective : Function.Surjective exp
  exp_eq_zero_iff (z : ℂ) : exp z = 0 ↔ z ∈ periods.lattice
  exp_weierstrass (z : ℂ) (hz : z ∉ periods.lattice) :
    ∃ h : (E.map τ).toAffine.Nonsingular (℘[periods] z - (E.map τ).b₂ / 12)
        ((℘'[periods] z - (E.map τ).a₁ * (℘[periods] z - (E.map τ).b₂ / 12) - (E.map τ).a₃) / 2),
      exp z = .some _ _ h
  /-- The endomorphisms `[a]_{E_τ}` on the complex points. -/
  endo : 𝓞 F → AddMonoid.End (E.map τ).toAffine.Point
  endo_exp (a : 𝓞 F) (z : ℂ) : endo a (exp z) = exp (τ (algebraMap F H (a : F)) * z)
  multiplier_iff (α : ℂ) :
    (∀ l ∈ periods.lattice, α * l ∈ periods.lattice) ↔ ∃ a : 𝓞 F, α = τ (algebraMap F H (a : F))

/-- Paper: Complete Definition III.3.2.1.10, p. 290. Existence of the CM data: for `F` imaginary quadratic and its
ordinary Hilbert class field `H`, there is an elliptic curve `E/H` with CM by `A` together with
the uniformization data at every embedding.
Standard result: J. H. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, Ch. II,
§§4–5 (`j(A)` generates `H` over `F`), with the uniformization theorem (Silverman, The Arithmetic
of Elliptic Curves, Ch. VI, Thm. 5.1 and Prop. 3.6) for the period lattice. -/
public standard_result exists_cmUniformization (g : Ground F H) (hF : Module.finrank ℚ F = 2)
    [IsTotallyComplex F] :
    ∃ E : WeierstrassCurve H, E.IsElliptic ∧ ∀ τ : H →+* ℂ, Nonempty (CMUniformization F E τ)

variable {F}

/-- Paper: Complete Proposition III.3.2.1.11, p. 290. The local parameter `t = -x/y` of `E_τ` at the origin,
with value `0` at the origin. -/
@[expose] def ellParam {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | .zero => 0
  | .some x y _ => -x / y

/-- Paper: Complete Definition III.3.2.1.12, p. 291. A Weber function `w_E : E → E/A^× ≅ ℙ¹` over `H` with its pole
at the origin, viewed through `τ`: its value is `none` exactly at the origin; on affine points
it is a polynomial over `H` in the coordinates (pushed through `τ`); its fibres are exactly the
orbits of the units acting through `[u]_E`. -/
structure CMWeber {E : WeierstrassCurve H} {τ : H →+* ℂ} (U : CMUniformization F E τ) where
  /-- The function `w_E^τ` on `E_τ(ℂ)`; `none` is the pole. -/
  weber : (E.map τ).toAffine.Point → Option ℂ
  weber_eq_none_iff (P : (E.map τ).toAffine.Point) : weber P = none ↔ P = 0
  rational : ∃ p : MvPolynomial (Fin 2) H, ∀ (x y : ℂ) (h : (E.map τ).toAffine.Nonsingular x y),
    weber (.some x y h) = some (MvPolynomial.eval₂ τ ![x, y] p)
  fibers (P Q : (E.map τ).toAffine.Point) :
    weber P = weber Q ↔ ∃ u : (𝓞 F)ˣ, Q = U.endo (u : 𝓞 F) P

section WeberHelpers

open WeierstrassCurve.Affine

private theorem cm_unit_torsion (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    (u : (𝓞 F)ˣ) : u ∈ Units.torsion F := by
  have hcard : Fintype.card (InfinitePlace F) = 1 := by
    have h := IsTotallyComplex.finrank (K := F)
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
    omega
  have : Subsingleton (InfinitePlace F) := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  refine (Units.mem_torsion F).mpr fun w ↦ ?_
  have h := InfinitePlace.prod_eq_abs_norm (u : F)
  rw [Fintype.prod_subsingleton _ w, IsTotallyComplex.mult_eq, Units.norm, Rat.cast_one] at h
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) two_ne_zero).mp h

private theorem cm_pow_orbit (σ : F →+* ℂ) {k : ℕ} (hk : Units.torsionOrder F = 2 * k)
    {x y : ℂ} (he : x ^ k = y ^ k) : ∃ u : (𝓞 F)ˣ, x = σ (u : F) ^ 2 * y := by
  have hk0 : k ≠ 0 := by
    have h := Units.torsionOrder_pos F
    omega
  by_cases hy : y = 0
  · rw [hy, zero_pow hk0] at he
    exact ⟨1, by rw [hy, mul_zero, (pow_eq_zero_iff hk0).mp he]⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) two_pos
  have hpow : ζ ^ Units.torsionOrder F = 1 := by
    rw [hk, pow_mul, hζ, div_pow, he, div_self (pow_ne_zero k hy)]
  have hz : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (Units.torsionOrder_pos F).ne'] at hpow
    exact zero_ne_one hpow
  have hm : Units.mk0 ζ hz ∈ rootsOfUnity (Units.torsionOrder F) ℂ := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using hpow)
  rw [← Units.map_complexEmbedding_torsion F σ] at hm
  obtain ⟨u, _, hu⟩ := Subgroup.mem_map.mp hm
  have hu' : σ (u : F) = ζ := congrArg Units.val hu
  exact ⟨u, by rw [hu', hζ, div_mul_cancel₀ _ hy]⟩

variable {E : WeierstrassCurve H} {τ : H →+* ℂ} (U : CMUniformization F E τ)

-- Multiplication by a unit permutes the periods, so reindexing the defining
-- sum of ℘ gives its weight without any choice of a lattice basis.
private theorem cm_scale_wp (u : (𝓞 F)ˣ) (z : ℂ) :
    let σ := τ.comp (algebraMap F H)
    σ (u : F) ^ 2 * ℘[U.periods] (σ (u : F) * z) = ℘[U.periods] z ∧
      (σ (u : F) * z ∈ U.periods.lattice ↔ z ∈ U.periods.lattice) := by
  intro σ
  have hm (v : (𝓞 F)ˣ) := (U.multiplier_iff (σ (v : F))).mpr ⟨v, rfl⟩
  have hi (v : (𝓞 F)ˣ) (w : ℂ) : σ (v⁻¹ : (𝓞 F)ˣ) * (σ (v : F) * w) = w := by
    rw [← mul_assoc, ← map_mul, ← Units.coe_mul, inv_mul_cancel, Units.coe_one, map_one, one_mul]
  let e : U.periods.lattice ≃ U.periods.lattice :=
    { toFun := fun l ↦ ⟨σ (u : F) * l.val, hm u _ l.property⟩
      invFun := fun l ↦ ⟨σ (u⁻¹ : (𝓞 F)ˣ) * l.val, hm u⁻¹ _ l.property⟩
      left_inv := fun l ↦ Subtype.ext (hi u l.val)
      right_inv := fun l ↦ Subtype.ext (by simpa only [inv_inv] using hi u⁻¹ l.val) }
  refine ⟨?_, fun h ↦ by simpa only [hi] using hm u⁻¹ _ h, hm u z⟩
  have hn := pow_ne_zero 2 ((map_ne_zero_iff σ σ.injective).mpr (Units.coe_ne_zero u))
  simp only [weierstrassP]
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  have hel : (e l).val = σ (u : F) * l.val := rfl
  rw [hel, ← mul_sub, mul_pow, mul_pow, mul_sub, ← mul_div_assoc, ← mul_div_assoc,
    mul_div_mul_left _ _ hn, mul_div_mul_left _ _ hn]

private def cmXPower (W : WeierstrassCurve ℂ) (k : ℕ) : W.toAffine.Point → Option ℂ
  | .zero => none
  | .some x _ _ => some ((x + W.b₂ / 12) ^ k)

private theorem cmXPower_exp (k : ℕ) {z : ℂ} (hz : z ∉ U.periods.lattice) :
    cmXPower (E.map τ) k (U.exp z) = some (℘[U.periods] z ^ k) := by
  obtain ⟨h, he⟩ := U.exp_weierstrass z hz
  rw [he, cmXPower, sub_add_cancel]

private theorem cmXPower_invariant (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    {k : ℕ} (hk : Units.torsionOrder F = 2 * k) (u : (𝓞 F)ˣ) (z : ℂ) :
    cmXPower (E.map τ) k (U.exp z) = cmXPower (E.map τ) k (U.endo u (U.exp z)) := by
  by_cases hz : z ∈ U.periods.lattice
  · rw [(U.exp_eq_zero_iff _).mpr hz, map_zero]
  let σ := τ.comp (algebraMap F H)
  have hu : σ (u : F) ^ (2 * k) = 1 := by
    rw [← hk, ← map_pow, ← Units.coe_pow, Units.pow_torsionOrder_eq_one F (cm_unit_torsion hF u),
      Units.coe_one, map_one]
  obtain ⟨hs, hm⟩ := cm_scale_wp U u z
  rw [U.endo_exp, cmXPower_exp U k hz]
  refine Eq.trans ?_ (cmXPower_exp U k (mt hm.mp hz)).symm
  rw [← hs, mul_pow, ← pow_mul, hu, one_mul]

private theorem cmXPower_separates {k : ℕ} (hk : Units.torsionOrder F = 2 * k)
    {z w : ℂ} (hz : z ∉ U.periods.lattice) (hw : w ∉ U.periods.lattice)
    (he : ℘[U.periods] z ^ k = ℘[U.periods] w ^ k) :
    ∃ u : (𝓞 F)ˣ, U.exp w = U.endo u (U.exp z) := by
  let σ := τ.comp (algebraMap F H)
  obtain ⟨u, hu⟩ := cm_pow_orbit σ hk he
  obtain ⟨hs, hm⟩ := cm_scale_wp U u z
  have hn := (map_ne_zero_iff σ σ.injective).mpr (Units.coe_ne_zero u)
  have hx := mul_left_cancel₀ (pow_ne_zero 2 hn) (hs.trans hu)
  obtain ⟨h₁, h₁'⟩ := U.exp_weierstrass w hw
  obtain ⟨h₂, h₂'⟩ := U.exp_weierstrass _ (mt hm.mp hz)
  have h : U.exp w = U.exp (σ (u : F) * z) ∨ U.exp w = -U.exp (σ (u : F) * z) := by
    rw [h₁', h₂', ← Point.X_eq_iff]
    exact congrArg (fun x ↦ x - (E.map τ).b₂ / 12) hx.symm
  rcases h with h | h
  · exact ⟨u, by rw [U.endo_exp]; exact h⟩
  · refine ⟨-u, ?_⟩
    have hn : (((-u : (𝓞 F)ˣ) : 𝓞 F) : F) = -(u : F) := rfl
    rw [U.endo_exp, hn, map_neg, map_neg, neg_mul, map_neg]
    exact h

end WeberHelpers

/-- Paper: Complete Definition III.3.2.1.12, p. 291; non-vacuity of `CMWeber`. Every CM uniformization of an
elliptic curve over `H` admits an `H`-rational Weber function, e.g. `(x + b₂/12)^k = ℘^k` with
`k = |μ(F)| / 2 ∈ {1, 2, 3}` (since `℘(uz) = u⁻²℘(z)`). -/
theorem exists_cmWeber (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ) :
    Nonempty (CMWeber U) := by
  obtain ⟨k, hk⟩ := (Units.even_torsionOrder F).two_dvd
  have hp (P : (E.map τ).toAffine.Point) : cmXPower (E.map τ) k P = none ↔ P = 0 := by
    cases P with
    | zero => exact iff_of_true rfl rfl
    | some x y h =>
      exact iff_of_false (by intro h'; cases h') (WeierstrassCurve.Affine.Point.some_ne_zero h)
  refine ⟨⟨cmXPower (E.map τ) k, hp, ?_, ?_⟩⟩
  · refine ⟨(MvPolynomial.X 0 + MvPolynomial.C (E.b₂ / 12)) ^ k, fun x y h ↦ ?_⟩
    simp only [cmXPower, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_C, map_div₀, map_ofNat, E.map_b₂, Matrix.cons_val_zero]
  · intro P Q
    obtain ⟨z, rfl⟩ := U.exp_surjective P
    constructor
    · intro he
      have hzero : U.exp z = 0 ↔ Q = 0 := by rw [← hp, ← hp Q, he]
      by_cases hz : z ∈ U.periods.lattice
      · have h := (U.exp_eq_zero_iff z).mpr hz
        exact ⟨1, by rw [hzero.mp h, h, map_zero]⟩
      obtain ⟨w, rfl⟩ := U.exp_surjective Q
      have hw : w ∉ U.periods.lattice := fun h ↦
        hz ((U.exp_eq_zero_iff z).mp (hzero.mpr ((U.exp_eq_zero_iff w).mpr h)))
      rw [cmXPower_exp U k hz, cmXPower_exp U k hw, Option.some.injEq] at he
      exact cmXPower_separates U hk hz hw he
    · rintro ⟨u, rfl⟩
      exact cmXPower_invariant U hF hk u z

/-- Paper: Complete Definition III.3.2.1.12, p. 291. The scale `c`: a positive integer such that the fundamental
parallelogram `{sω₁ + tω₂ : 0 ≤ s, t < 1}` of `Λ_τ`, divided by `c`, lies in the open disk of
radius `r`. -/
def IsWeberScale (L : PeriodPair) (r : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 →
    ‖(s * L.ω₁ + t * L.ω₂) / k‖ < r

/-- Paper: Complete Definition III.3.2.1.12, p. 291. Characterizing lemma for `IsWeberScale`. -/
theorem isWeberScale_iff (L : PeriodPair) (r : ℝ) (k : ℕ) :
    IsWeberScale L r k ↔ 0 < k ∧ ∀ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 →
      ‖(s * L.ω₁ + t * L.ω₂) / k‖ < r :=
  Iff.rfl

/-- Paper: Complete Definition III.3.2.1.12, p. 291; non-vacuity. The parallelogram is bounded, so a scale exists
for every radius `r > 0`. -/
theorem exists_isWeberScale (L : PeriodPair) {r : ℝ} (hr : 0 < r) : ∃ k, IsWeberScale L r k := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((‖L.ω₁‖ + ‖L.ω₂‖) / r)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (by positivity) hr.le) hk
  refine ⟨k, Nat.cast_pos.1 hk0, fun s t hs ht ↦ ?_⟩
  have hle : ∀ (a : ℝ) (ω : ℂ), a ∈ Set.Ico (0 : ℝ) 1 → ‖(a : ℂ) * ω‖ ≤ ‖ω‖ := by
    intro a ω ha
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ha.2.le
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hk0]
  calc ‖(s : ℂ) * L.ω₁ + t * L.ω₂‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖ :=
        (norm_add_le _ _).trans (add_le_add (hle s _ hs) (hle t _ ht))
    _ < r * k := by rwa [div_lt_iff₀ hr, mul_comm] at hk

end Interface

section Sweep292Helpers
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

private theorem archLog_zero' (τ : H →+* ℂ) : archLog c τ 0 = 0 := by
  have h : ∀ 𝔞 : (Ideal (𝓞 F))⁰,
      (0 : ℂ) ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) = 0 := by
    intro 𝔞
    have h0 : Ideal.absNorm 𝔞.val ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact nonZeroDivisors.coe_ne_zero 𝔞
    rw [zero_pow h0, zero_div]
  simp only [archLog, h, tsum_zero]

private theorem archLog_tendsto {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ) :
    Tendsto (archLog c τ) (𝓝 0) (𝓝 0) := by
  have h := ((archLog_differentiableOn c hC τ).continuousOn.continuousAt
    (Metric.ball_mem_nhds 0 one_pos)).tendsto
  rwa [archLog_zero'] at h

private theorem archExp_spec' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {w : ℂ}
    (hw : ‖w‖ < ρ / 2) : ‖archExp c ρ τ w‖ ≤ ρ ∧ archLog c τ (archExp c ρ τ w) = w := by
  obtain ⟨T, ⟨hT, hTL⟩, -⟩ := ((isInverseRadius_iff c).1 hρ).2.2.1 (fun _ ↦ w) (lt_of_le_of_lt (pi_norm_const_le w) hw)
  have h : ‖T τ‖ ≤ ρ ∧ archLog c τ (T τ) = w := ⟨(norm_le_pi_norm T τ).trans hT, congrFun hTL τ⟩
  exact Classical.epsilon_spec (p := fun t ↦ ‖t‖ ≤ ρ ∧ archLog c τ t = w) ⟨T τ, h⟩

private theorem archLog_injective' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {t t' : ℂ}
    (ht : ‖t‖ ≤ ρ) (ht' : ‖t'‖ ≤ ρ) (h : archLog c τ t = archLog c τ t')
    (hs : ‖archLog c τ t‖ < ρ / 2) : t = t' := by
  classical
  obtain ⟨T, ⟨hT, hTL⟩, huniq⟩ :=
    ((isInverseRadius_iff c).1 hρ).2.2.1 (fun _ ↦ archLog c τ t) (lt_of_le_of_lt (pi_norm_const_le _) hs)
  have key : ∀ s : ℂ, ‖s‖ ≤ ρ → archLog c τ s = archLog c τ t →
      Function.update T τ s = T := by
    intro s hs1 hsw
    refine huniq _ ⟨?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg ((isInverseRadius_iff c).1 hρ).1.le).2 fun i ↦ ?_
      by_cases hi : i = τ
      · rw [hi, Function.update_self]; exact hs1
      · rw [Function.update_of_ne hi]; exact (norm_le_pi_norm T i).trans hT
    · funext i
      by_cases hi : i = τ
      · rw [hi]; simp only [archLogVec, Function.update_self, hsw]
      · simp only [archLogVec, Function.update_of_ne hi]
        exact congrFun hTL i
  have := congrFun ((key t ht rfl).trans (key t' ht' h.symm).symm) τ
  rwa [Function.update_self, Function.update_self] at this
private theorem lattice_eq_zero_of_small (L : PeriodPair) :
    ∃ δ > 0, ∀ z ∈ L.lattice, ‖z‖ < δ → z = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  refine ⟨δ, hδ, fun z hz hzδ ↦ ?_⟩
  by_contra hne
  exact hball (mem_ball_zero_iff.2 hzδ) ⟨hz, hne⟩

private theorem norm_sq_eq_abs_norm {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ^ 2 = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    have h := IsTotallyComplex.finrank (K := K)
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
    omega
  have : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  have h := InfinitePlace.prod_eq_abs_norm x
  rw [Fintype.prod_subsingleton _ (InfinitePlace.mk σ), IsTotallyComplex.mult_eq,
    InfinitePlace.apply] at h
  rw [h, Rat.cast_abs]

private theorem norm_unit_eq_one {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (u : (𝓞 K)ˣ) :
    ‖σ ((u : 𝓞 K) : K)‖ = 1 := by
  have h := norm_sq_eq_abs_norm hK σ ((u : 𝓞 K) : K)
  rw [← Rat.cast_abs, NumberField.Units.norm, Rat.cast_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

end Sweep292Helpers

section CMGerm

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

-- Clear the poles of x and y by multiplying by z² and z³ respectively.
private theorem cm_param_regularized (L : PeriodPair) (z a b d : ℂ) (hz : z ≠ 0) :
    let X := 1 + z ^ 2 * (L.weierstrassPExcept 0 z - b)
    let Y := (z ^ 3 * (L.derivWeierstrassPExcept 0 z - d) - 2 - a * z * X) / 2
    (-(℘[L] z - b)) / ((℘'[L] z - a * (℘[L] z - b) - d) / 2) = z * (-X / Y) := by
  intro X Y
  have hx : X = z ^ 2 * (℘[L] z - b) := by
    dsimp only [X]
    rw [← L.weierstrassPExcept_add 0, Submodule.coe_zero, sub_zero, zero_pow two_ne_zero,
      div_zero, sub_zero]
    field_simp
    ring
  have hy : Y = z ^ 3 * ((℘'[L] z - a * (℘[L] z - b) - d) / 2) := by
    dsimp only [Y]
    rw [hx, ← L.derivWeierstrassPExcept_sub 0, Submodule.coe_zero, sub_zero]
    field_simp
    ring
  rw [hy, hx, ← mul_neg (z ^ 2), ← mul_div_assoc, ← mul_assoc z (z ^ 2), ← pow_succ' z 2,
    mul_div_mul_left _ _ (pow_ne_zero 3 hz)]

private theorem cm_param_germ {E : WeierstrassCurve H} {τ : H →+* ℂ}
    (U : CMUniformization F E τ) :
    AnalyticAt ℂ (fun z ↦ ellParam (U.exp z)) 0 ∧
      HasDerivAt (fun z ↦ ellParam (U.exp z)) 1 0 := by
  let X := fun z : ℂ ↦ 1 + z ^ 2 * (U.periods.weierstrassPExcept 0 z - (E.map τ).b₂ / 12)
  let Y := fun z : ℂ ↦ (z ^ 3 * (U.periods.derivWeierstrassPExcept 0 z - (E.map τ).a₃) - 2 -
    (E.map τ).a₁ * z * X z) / 2
  have hx : AnalyticAt ℂ X 0 := by
    dsimp only [X]
    fun_prop
  have hy : AnalyticAt ℂ Y 0 := by
    dsimp only [Y]
    fun_prop
  have hx0 : X 0 = 1 := by simp [X]
  have hy0 : Y 0 = -1 := by norm_num [Y]
  have hq : AnalyticAt ℂ (fun z ↦ -X z / Y z) 0 :=
    hx.neg.div hy (by rw [hy0]; exact neg_ne_zero.mpr one_ne_zero)
  have he : (fun z ↦ ellParam (U.exp z)) =ᶠ[𝓝 0] fun z ↦ z * (-X z / Y z) := by
    filter_upwards [U.periods.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases h : z = 0
    · rw [h, map_zero, zero_mul]
      rfl
    obtain ⟨hp, he⟩ := U.exp_weierstrass z (fun hl ↦ hz ⟨hl, h⟩)
    rw [he, ellParam]
    exact cm_param_regularized U.periods z _ _ _ h
  refine ⟨(analyticAt_id.fun_mul hq).congr he.symm, HasDerivAt.congr_of_eventuallyEq ?_ he⟩
  simpa only [hx0, hy0, neg_div_neg_eq, div_one, one_mul, zero_mul, add_zero] using
    (hasDerivAt_id' (0 : ℂ)).fun_mul hq.differentiableAt.hasDerivAt

end CMGerm

section Comparison

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, (III.3.2.1.10), group law. Near the origin, `T ↦ exp_{E,τ}(ℓ_τ(T))`
carries the transported law `e_τ(ℓ_τ(X) + ℓ_τ(Y))` to the group law of `E_τ(ℂ)`. -/
theorem cm_germ_add (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) {E : WeierstrassCurve H}
    [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ) :
    ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      U.exp (archLog c τ (archExp c ρ τ (archLog c τ p.1 + archLog c τ p.2))) =
        U.exp (archLog c τ p.1) + U.exp (archLog c τ p.2) := by
  have ht : Tendsto (fun p : ℂ × ℂ ↦ archLog c τ p.1 + archLog c τ p.2) (𝓝 ((0 : ℂ), (0 : ℂ)))
      (𝓝 0) := by
    have h1 := (archLog_tendsto c hC τ).comp (continuous_fst.tendsto ((0 : ℂ), (0 : ℂ)))
    have h2 := (archLog_tendsto c hC τ).comp (continuous_snd.tendsto ((0 : ℂ), (0 : ℂ)))
    simpa only [add_zero, Function.comp_def] using h1.add h2
  filter_upwards [ht (Metric.ball_mem_nhds 0 (half_pos ((isInverseRadius_iff c).1 hρ).1))] with p hp
  rw [(archExp_spec' c hρ τ (mem_ball_zero_iff.1 hp)).2, map_add]

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, module structure. Near the origin, `T ↦ exp_{E,τ}(ℓ_τ(T))`
carries `[a]_G = e_τ(σ(a) ℓ_τ(·))` to `[a]_{E_τ}`. -/
theorem cm_germ_smul (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) {E : WeierstrassCurve H}
    [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ) (a : 𝓞 F) :
    ∀ᶠ T in 𝓝 (0 : ℂ),
      U.exp (archLog c τ (archExp c ρ τ (τ (algebraMap F H (a : F)) * archLog c τ T))) =
        U.endo a (U.exp (archLog c τ T)) := by
  have ht : Tendsto (fun T ↦ τ (algebraMap F H (a : F)) * archLog c τ T) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (archLog_tendsto c hC τ).const_mul (τ (algebraMap F H (a : F)))
  filter_upwards [ht (Metric.ball_mem_nhds 0 (half_pos ((isInverseRadius_iff c).1 hρ).1))] with T hT
  rw [(archExp_spec' c hρ τ (mem_ball_zero_iff.1 hT)).2, U.endo_exp]

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, isomorphism of germs. In the local parameter `t = -x/y` of
`E_τ` at the origin, `T ↦ t(exp_{E,τ}(ℓ_τ(T)))` is analytic at `0` with derivative `1` there, so
by the holomorphic inverse function theorem the map is a local analytic isomorphism onto the germ
of `E_τ(ℂ)` at the origin. -/
theorem cm_germ_hasDerivAt (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C : ℝ}
    (hC : PrincipalizerBound c C) {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ}
    (U : CMUniformization F E τ) :
    AnalyticAt ℂ (fun T ↦ ellParam (U.exp (archLog c τ T))) 0 ∧
      HasDerivAt (fun T ↦ ellParam (U.exp (archLog c τ T))) 1 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n (archLogSeries c τ))
  have hp : HasFPowerSeriesAt (archLog c τ) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    simpa only [p, FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm]
      using archLog_eq_tsum_coeff c hC τ (mem_ball_zero_iff.mp hz)
  have hd : HasDerivAt (archLog c τ) (p.coeff 1) 0 := hp.hasDerivAt
  rw [FormalMultilinearSeries.coeff_ofScalars, archLogSeries, PowerSeries.coeff_map,
    idealLog_linear, map_one] at hd
  obtain ⟨ha, hu⟩ := cm_param_germ U
  refine ⟨ha.comp_of_eq hp.analyticAt (archLog_zero' c τ), ?_⟩
  simpa only [one_mul, Function.comp_def] using
    hu.comp_of_eq 0 hd (archLog_zero' c τ).symm

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, isomorphism of germs. `T ↦ exp_{E,τ}(ℓ_τ(T))` is injective
near the origin. -/
theorem cm_germ_injOn (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C : ℝ}
    (hC : PrincipalizerBound c C) {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ}
    (U : CMUniformization F E τ) :
    ∃ N ∈ 𝓝 (0 : ℂ), Set.InjOn (fun T ↦ U.exp (archLog c τ T)) N := by
  obtain ⟨ρ, hρ⟩ := exists_isInverseRadius c hC
  obtain ⟨δ, hδ, hL⟩ := lattice_eq_zero_of_small U.periods
  set ε := min (ρ / 2) (δ / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos ((isInverseRadius_iff c).1 hρ).1) (half_pos hδ)
  refine ⟨Metric.ball 0 ρ ∩ archLog c τ ⁻¹' Metric.ball 0 ε,
    Filter.inter_mem (Metric.ball_mem_nhds 0 ((isInverseRadius_iff c).1 hρ).1) (archLog_tendsto c hC τ
      (Metric.ball_mem_nhds 0 hε0)), ?_⟩
  rintro T ⟨hT, hTL⟩ T' ⟨hT', hTL'⟩ heq
  rw [Set.mem_preimage, mem_ball_zero_iff] at hTL hTL'
  rw [mem_ball_zero_iff] at hT hT'
  have hsub : archLog c τ T - archLog c τ T' ∈ U.periods.lattice := by
    rw [← U.exp_eq_zero_iff, map_sub, sub_eq_zero]
    exact heq
  have hsmall : ‖archLog c τ T - archLog c τ T'‖ < δ := by
    calc ‖archLog c τ T - archLog c τ T'‖ ≤ ‖archLog c τ T‖ + ‖archLog c τ T'‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hTL.trans_le (min_le_right _ _))
          (hTL'.trans_le (min_le_right _ _))
      _ = δ := add_halves δ
  have hLeq : archLog c τ T = archLog c τ T' := sub_eq_zero.1 (hL _ hsub hsmall)
  exact archLog_injective' c hρ τ hT.le hT'.le hLeq (hTL.trans_le (min_le_left _ _))

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, last assertion. For fixed `σ`, the product over `τ|_F = σ`
identifies the germ of dimension `[H : F]` with the germ of `∏_{τ|_F = σ} E_τ(ℂ)` at the origin:
in the local parameters the product map is analytic at `0` with derivative the identity there. -/
theorem cm_block_hasFDerivAt (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C : ℝ}
    (hC : PrincipalizerBound c C) {E : WeierstrassCurve H} [E.IsElliptic] (σ : F →+* ℂ)
    (U : ∀ τ : ComplexEmbedding.Extension H σ, CMUniformization F E τ.1) :
    AnalyticAt ℂ (fun (T : ComplexEmbedding.Extension H σ → ℂ) τ ↦
        ellParam ((U τ).exp (archLog c τ.1 (T τ)))) 0 ∧
      HasFDerivAt (fun (T : ComplexEmbedding.Extension H σ → ℂ) τ ↦
          ellParam ((U τ).exp (archLog c τ.1 (T τ))))
        (ContinuousLinearMap.id ℂ (ComplexEmbedding.Extension H σ → ℂ)) 0 := by
  let pr := fun τ ↦ ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : ComplexEmbedding.Extension H σ ↦ ℂ) τ
  constructor
  · refine (analyticAt_pi_iff (f := fun τ (T : ComplexEmbedding.Extension H σ → ℂ) ↦
      ellParam ((U τ).exp (archLog c τ.1 (T τ))))).mpr fun τ ↦ ?_
    exact (cm_germ_hasDerivAt c hF hC (U τ)).1.comp_of_eq ((pr τ).analyticAt 0) rfl
  · refine hasFDerivAt_pi'.mpr fun τ ↦ ?_
    have hd := (cm_germ_hasDerivAt c hF hC (U τ)).2.comp_hasFDerivAt
      (0 : ComplexEmbedding.Extension H σ → ℂ) (pr τ).hasFDerivAt
    rw [one_smul] at hd
    exact hd

/-- Paper: Complete Definition III.3.2.1.12, p. 291, (III.3.2.1.11). The Weber function on the chart,
`𝒲_{τ,c}(T) = w_E^τ(exp_{E,τ}(c ℓ_τ(T)))` (the scale is written `k`). -/
@[expose] def cmWeberChart {E : WeierstrassCurve H} {τ : H →+* ℂ}
    {U : CMUniformization F E τ} (w : CMWeber U) (k : ℕ) (T : ℂ) : Option ℂ :=
  w.weber (U.exp (k * archLog c τ T))

/-- Paper: Complete Lemma III.3.2.1.13, p. 291, first assertion. The meromorphic germ `𝒲_{τ,c}` separates the unit
orbits sufficiently near zero, the unit `u` acting on the germ by `[u]_G = e_τ(σ(u) ℓ_τ(·))`. -/
theorem cmWeberChart_separates (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ r : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) (hr : 0 < r) (hrρ : r ≤ ρ / 2)
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} {U : CMUniformization F E τ}
    (w : CMWeber U) {k : ℕ} (hk : IsWeberScale U.periods r k) :
    ∃ N ∈ 𝓝 (0 : ℂ), ∀ T ∈ N, ∀ T' ∈ N,
      (cmWeberChart c w k T = cmWeberChart c w k T' ↔
        ∃ u : (𝓞 F)ˣ, T' = archExp c ρ τ (τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T)) := by
  have hρ' := (isInverseRadius_iff c).1 hρ
  obtain ⟨δ, hδ, hL⟩ := lattice_eq_zero_of_small U.periods
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk.1
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.1.ne'
  have hunit : ∀ u : (𝓞 F)ˣ, ‖τ (algebraMap F H ((u : 𝓞 F) : F))‖ = 1 := fun u ↦
    norm_unit_eq_one hF (τ.comp (algebraMap F H)) u
  set ε := min (ρ / 2) (δ / (2 * k)) with hε
  have hε0 : 0 < ε := lt_min (half_pos hρ'.1) (div_pos hδ (by positivity))
  refine ⟨Metric.ball 0 ρ ∩ archLog c τ ⁻¹' Metric.ball 0 ε,
    Filter.inter_mem (Metric.ball_mem_nhds 0 hρ'.1) (archLog_tendsto c hC τ
      (Metric.ball_mem_nhds 0 hε0)), ?_⟩
  rintro T ⟨hT, hTL⟩ T' ⟨hT', hTL'⟩
  rw [Set.mem_preimage, mem_ball_zero_iff] at hTL hTL'
  rw [mem_ball_zero_iff] at hT hT'
  have hTLρ : ‖archLog c τ T‖ < ρ / 2 := hTL.trans_le (min_le_left _ _)
  have hTLρ' : ‖archLog c τ T'‖ < ρ / 2 := hTL'.trans_le (min_le_left _ _)
  simp only [cmWeberChart]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (w.fibers _ _).1 h
    rw [U.endo_exp] at hu
    have hsub : (k : ℂ) * archLog c τ T' -
        τ (algebraMap F H ((u : 𝓞 F) : F)) * (k * archLog c τ T) ∈ U.periods.lattice := by
      rw [← U.exp_eq_zero_iff, map_sub, sub_eq_zero]
      exact hu
    have hsmall : ‖(k : ℂ) * archLog c τ T' -
        τ (algebraMap F H ((u : 𝓞 F) : F)) * (k * archLog c τ T)‖ < δ := by
      have hb : ∀ x : ℂ, ‖x‖ < ε → k * ‖x‖ < δ / 2 := by
        intro x hx
        have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * k)).1 (hx.trans_le (min_le_right _ _))
        linarith
      calc _ ≤ ‖(k : ℂ) * archLog c τ T'‖ +
              ‖τ (algebraMap F H ((u : 𝓞 F) : F)) * (k * archLog c τ T)‖ := norm_sub_le _ _
        _ = k * ‖archLog c τ T'‖ + k * ‖archLog c τ T‖ := by
            rw [norm_mul, norm_mul, norm_mul, hunit, one_mul, Complex.norm_natCast]
        _ < δ / 2 + δ / 2 := add_lt_add (hb _ hTL') (hb _ hTL)
        _ = δ := add_halves δ
    have heq : archLog c τ T' = τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T := by
      have h0 := sub_eq_zero.1 (hL _ hsub hsmall)
      apply mul_left_cancel₀ hkC
      rw [h0]; ring
    have hsm : ‖τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T‖ < ρ / 2 := by
      rwa [norm_mul, hunit, one_mul]
    obtain ⟨hsp1, hsp2⟩ := archExp_spec' c hρ τ hsm
    exact ⟨u, archLog_injective' c hρ τ hT'.le hsp1 (heq.trans hsp2.symm) hTLρ'⟩
  · rintro ⟨u, hu⟩
    have hsm : ‖τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T‖ < ρ / 2 := by
      rwa [norm_mul, hunit, one_mul]
    have heq : archLog c τ T' = τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T := by
      rw [hu]; exact (archExp_spec' c hρ τ hsm).2
    refine (w.fibers _ _).2 ⟨u, ?_⟩
    rw [U.endo_exp, heq]
    ring_nf

/-- Paper: Complete Lemma III.3.2.1.13, p. 291. `z` represents a generator of the `A`-module
`σ(I)⁻¹Λ_τ / Λ_τ` of `I`-division classes: `σ(a) z ∈ Λ_τ` for all `a ∈ I`, and every such class
is an `A`-multiple of `z` modulo `Λ_τ`. -/
def IsDivisionGenerator (τ : H →+* ℂ) (L : PeriodPair) (I : (Ideal (𝓞 F))⁰) (z : ℂ) : Prop :=
  (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z ∈ L.lattice) ∧
    ∀ z' : ℂ, (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z' ∈ L.lattice) →
      ∃ a : 𝓞 F, z' - τ (algebraMap F H (a : F)) * z ∈ L.lattice

/-- Paper: Complete Lemma III.3.2.1.13, p. 291. Characterizing lemma for `IsDivisionGenerator`. -/
theorem isDivisionGenerator_iff (τ : H →+* ℂ) (L : PeriodPair) (I : (Ideal (𝓞 F))⁰) (z : ℂ) :
    IsDivisionGenerator τ L I z ↔
      (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z ∈ L.lattice) ∧
        ∀ z' : ℂ, (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z' ∈ L.lattice) →
          ∃ a : 𝓞 F, z' - τ (algebraMap F H (a : F)) * z ∈ L.lattice :=
  Iff.rfl

section DivisionHelpers

variable {R : Type*} [CommRing R] (σ : R →+* ℂ) (L : PeriodPair)

-- The multiples of the first period have full integral rank. The index
-- therefore clears denominators for every period simultaneously.
private theorem cm_period_index (hσ : Function.Injective σ)
    (hm : ∀ a : R, ∀ z ∈ L.lattice, σ a * z ∈ L.lattice)
    (hr : Module.finrank ℤ R = 2) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ z ∈ L.lattice, ∃ a : R, σ a * L.ω₁ = n * z := by
  have hω : L.ω₁ ≠ 0 := L.basis_zero ▸ L.basis.ne_zero 0
  let f : R →+ L.lattice :=
    { toFun := fun a ↦ ⟨σ a * L.ω₁, hm a _ L.ω₁_mem_lattice⟩
      map_zero' := Subtype.ext (by simp only [map_zero, zero_mul, Submodule.coe_zero])
      map_add' := fun a b ↦ Subtype.ext (by simp only [map_add, add_mul, Submodule.coe_add]) }
  have hi : Function.Injective f.toIntLinearMap := by
    intro a b h
    have he : σ a * L.ω₁ = σ b * L.ω₁ := congrArg Subtype.val h
    exact hσ (mul_right_cancel₀ hω he)
  let N := f.toIntLinearMap.range
  let := Module.Free.of_basis L.latticeBasis
  let := Module.Finite.of_basis L.latticeBasis
  have hN : Module.finrank ℤ N = Module.finrank ℤ L.lattice :=
    (LinearMap.finrank_range_of_inj hi).trans (hr.trans L.finrank_lattice.symm)
  let := Submodule.finiteQuotientOfFreeOfRankEq N hN
  let := Fintype.ofFinite (L.lattice ⧸ N)
  let n := Fintype.card (L.lattice ⧸ N)
  refine ⟨n, Fintype.card_pos.ne', fun z hz ↦ ?_⟩
  let l : L.lattice := ⟨z, hz⟩
  have hl : n • l ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact card_nsmul_eq_zero
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hl
  refine ⟨a, ?_⟩
  have he : σ a * L.ω₁ = (n • l : L.lattice).val := congrArg Subtype.val ha
  rwa [Submodule.coe_smul_of_tower, nsmul_eq_mul] at he

private theorem cm_division_denominator [IsDomain R] [CharZero R]
    (hσ : Function.Injective σ) (hm : ∀ a : R, ∀ z ∈ L.lattice, σ a * z ∈ L.lattice)
    (hr : Module.finrank ℤ R = 2) (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ δ : ℂ, (∃ b : R, b ≠ 0 ∧ σ b * δ ∈ L.lattice) ∧
      ∀ z : ℂ, (∀ a ∈ I, σ a * z ∈ L.lattice) → ∃ a : R, σ a * δ = z := by
  obtain ⟨n, hn, h⟩ := cm_period_index σ L hσ hm hr
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let b := (n : R) * d
  have hb : b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd0
  have hb' : σ b ≠ 0 := (map_ne_zero_iff σ hσ).mpr hb
  refine ⟨L.ω₁ / σ b, ⟨b, hb, ?_⟩, fun z hz ↦ ?_⟩
  · rw [mul_div_cancel₀ _ hb']
    exact L.ω₁_mem_lattice
  obtain ⟨a, ha⟩ := h _ (hz d hd)
  refine ⟨a, ?_⟩
  rw [← mul_div_assoc, div_eq_iff hb', ha, mul_comm z]
  simp only [b, map_mul, map_natCast, mul_assoc]

-- In the common coordinate δ the periods are an ideal J and the division
-- classes are (J : I) / J. A single extra generator suffices over J.
private theorem cm_division_cyclic [IsDedekindDomain R]
    (hm : ∀ a : R, ∀ z ∈ L.lattice, σ a * z ∈ L.lattice)
    (I : Ideal R) (δ : ℂ) (hb : ∃ b : R, b ≠ 0 ∧ σ b * δ ∈ L.lattice)
    (hδ : ∀ z : ℂ, (∀ a ∈ I, σ a * z ∈ L.lattice) → ∃ a : R, σ a * δ = z) :
    ∃ z : ℂ, (∀ a ∈ I, σ a * z ∈ L.lattice) ∧
      ∀ w : ℂ, (∀ a ∈ I, σ a * w ∈ L.lattice) → ∃ a : R, w - σ a * z ∈ L.lattice := by
  let J : Ideal R :=
    { carrier := {a | σ a * δ ∈ L.lattice}
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_mul, Submodule.zero_mem]
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, map_add, add_mul]
        exact L.lattice.add_mem ha hb
      smul_mem' := fun a b hb ↦ by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc]
        exact hm a _ hb }
  obtain ⟨b, hb0, hb⟩ := hb
  have hJ : J ≠ 0 := by
    intro h
    have hbj : b ∈ J := hb
    rw [h, Ideal.zero_eq_bot, Ideal.mem_bot] at hbj
    exact hb0 hbj
  obtain ⟨x, hx⟩ := exists_sup_span_eq (Ideal.le_colon (I := J) (S := ↑I)) hJ
  have hmem (x : R) : x ∈ J.colon (↑I : Set R) ↔ ∀ a ∈ I, σ a * (σ x * δ) ∈ L.lattice := by
    rw [Submodule.mem_colon]
    simp only [SetLike.mem_coe, smul_eq_mul, mul_comm x]
    exact forall_congr' fun a ↦ forall_congr' fun _ ↦ by
      rw [← mul_assoc, ← map_mul]
      rfl
  refine ⟨σ x * δ, (hmem x).mp ?_, fun w hw ↦ ?_⟩
  · rw [← hx]
    exact (Ideal.span_singleton_le_iff_mem _).mp le_sup_right
  obtain ⟨y, rfl⟩ := hδ w hw
  have hy := (hmem y).mpr hw
  rw [← hx] at hy
  obtain ⟨j, hj, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  refine ⟨a, ?_⟩
  rw [map_add, map_mul, add_mul, mul_assoc, add_sub_cancel_right]
  exact hj

end DivisionHelpers

/-- Paper: Complete Proof of Lemma III.3.2.1.13, p. 291; existence and joint non-vacuity of `IsDivisionGenerator`
with the parallelogram condition. Since `Λ_τ` has multiplier ring `σ(A)`, `σ(I)⁻¹Λ_τ / Λ_τ` is
a free rank-one `A/I`-module, so a generator exists in `{sω₁ + tω₂ : 0 ≤ s, t < 1}`. -/
theorem exists_isDivisionGenerator (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ)
    (I : (Ideal (𝓞 F))⁰) :
    ∃ z : ℂ, IsDivisionGenerator τ U.periods I z ∧
      ∃ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 ∧ t ∈ Set.Ico (0 : ℝ) 1 ∧
        z = s * U.periods.ω₁ + t * U.periods.ω₂ := by
  let σ := (τ.comp (algebraMap F H)).comp (algebraMap (𝓞 F) F)
  have hi : Function.Injective σ :=
    (τ.injective.comp (algebraMap F H).injective).comp RingOfIntegers.coe_injective
  have hm (a : 𝓞 F) := (U.multiplier_iff (σ a)).mpr ⟨a, rfl⟩
  obtain ⟨δ, hb, hδ⟩ := cm_division_denominator σ U.periods hi hm
    ((RingOfIntegers.rank F).trans hF) I.val (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨z, hz, hgen⟩ := cm_division_cyclic σ U.periods hm I.val δ hb hδ
  let B := U.periods.basis
  let l := (ZSpan.floor B z).val
  have hl : l ∈ U.periods.lattice := by
    rw [U.periods.lattice_eq_span_range_basis]
    exact (ZSpan.floor B z).property
  refine ⟨z - l, (isDivisionGenerator_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    rw [mul_sub]
    exact U.periods.lattice.sub_mem (hz a ha) (hm a _ hl)
  · intro w hw
    obtain ⟨a, ha⟩ := hgen w hw
    refine ⟨a, ?_⟩
    rw [mul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact U.periods.lattice.add_mem ha (hm a _ hl)
  · have h := (ZSpan.mem_fundamentalDomain B).mp (ZSpan.fract_mem_fundamentalDomain B z)
    refine ⟨_, _, h 0, h 1, ?_⟩
    simpa only [l, B, ZSpan.fract_apply, Fin.sum_univ_two, Complex.real_smul, basis_zero,
      basis_one] using (B.sum_repr (ZSpan.fract B z)).symm

/-- Paper: Complete Lemma III.3.2.1.13, p. 291, (III.3.2.1.12). For a nonzero proper ideal `I` and a generator `z_I` of
`σ(I)⁻¹Λ_τ/Λ_τ` in the chosen parallelogram, the inverse logarithm is defined at `z_I/c` and
`𝒲_{τ,c}(e_τ(z_I/c)) = w_E^τ(exp_{E,τ}(z_I))`. -/
theorem cmWeberChart_value (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ r : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) (hr : 0 < r) (hrρ : r ≤ ρ / 2)
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} {U : CMUniformization F E τ}
    (w : CMWeber U) {k : ℕ} (hk : IsWeberScale U.periods r k) {I : (Ideal (𝓞 F))⁰}
    (hI : I.val ≠ ⊤) {z : ℂ} (hz : IsDivisionGenerator τ U.periods I z)
    (hpar : ∃ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 ∧ t ∈ Set.Ico (0 : ℝ) 1 ∧
      z = s * U.periods.ω₁ + t * U.periods.ω₂) :
    cmWeberChart c w k (archExp c ρ τ (z / k)) = w.weber (U.exp z) := by
  obtain ⟨s, t, hs, ht, hzst⟩ := hpar
  have hsmall : ‖z / k‖ < ρ / 2 := by
    rw [hzst]; exact (hk.2 s t hs ht).trans_le hrρ
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.1.ne'
  simp only [cmWeberChart]
  rw [(archExp_spec' c hρ τ hsmall).2, mul_div_cancel₀ _ hk0]

/-- Paper: Complete Lemma III.3.2.1.13, p. 291, last assertion. The Weber value `w_E^τ(exp_{E,τ}(z_I))` is finite
and generates `F_{I,∅}` over `H`, viewed in `ℂ` through an extension of `τ`: with `ℂ` an
`F`-algebra through `σ = τ|_F`, the field generated over `F` by `τ(H)` and the value is the image
in `ℂ` of a ray class field of modulus `(I, ∅)` in the algebraic closure of `F` in `ℂ`.
Standard result: J. H. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, Ch. II,
Thm. 5.6 (main theorem of complex multiplication for ray class fields). -/
public standard_result cmWeberValue_generates (g : Ground F H) (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} {U : CMUniformization F E τ}
    (w : CMWeber U) {I : (Ideal (𝓞 F))⁰} (hI : I.val ≠ ⊤) {z : ℂ}
    (hz : IsDivisionGenerator τ U.periods I z) :
    letI : Algebra F ℂ := (τ.comp (algebraMap F H)).toAlgebra
    ∃ v : ℂ, w.weber (U.exp z) = some v ∧
      ∃ K : IntermediateField F (algebraicClosure F ℂ), IsSignedRayField I ∅ K ∧
        IntermediateField.adjoin F (Set.range τ ∪ {v}) =
          K.map (algebraicClosure F ℂ).val

/-- Paper: Complete Remark after Lemma III.3.2.1.13, p. 291. If `F` is imaginary quadratic of class number one,
then `|σ(π_𝔞)|² = N𝔞`, so every choice of principalizers satisfies the archimedean bound
(11.1.2) with `C = 1`. -/
theorem classNumberOne_principalizerBound (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    (hh : NumberField.classNumber F = 1) : PrincipalizerBound c 1 := by
  have hgal : IsGalois F H := g.abelian.toIsGalois
  have hFH : Module.finrank F H = 1 := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr g.artin.toEquiv, Nat.card_eq_fintype_card]
    exact hh
  have hH2 : Module.finrank ℚ H = 2 := by rw [← Module.finrank_mul_finrank ℚ F H, hF, hFH]
  have : IsTotallyComplex H := isTotallyComplex_of_algebra F H
  have hO : Module.finrank (𝓞 F) (𝓞 H) = 1 :=
    (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 H) H).symm.trans hFH
  have key : ∀ (v : HeightOneSpectrum (𝓞 F)) (τ : H →+* ℂ),
      ‖τ ((c.pi v : 𝓞 H) : H)‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v τ
    have hN := Ideal.absNorm_span_singleton (c.pi v)
    rw [c.generates v, Ideal.absNorm_algebraMap, hO, pow_one] at hN
    rw [norm_sq_eq_abs_norm hH2 τ, ← Algebra.coe_norm_int, hN, Nat.cast_natAbs, Int.cast_abs,
      Rat.cast_intCast]
  refine (principalizerBound_iff c).2 ⟨le_rfl, fun v τ ↦ ?_⟩
  have hv : ‖τ ((c.pi v : 𝓞 H) : H)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) := by
    rw [hF, ← key v τ, Nat.cast_ofNat, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [inv_one, one_mul, ← hv]
  exact ⟨le_rfl, le_rfl⟩

end Comparison

section Gaussian

open Complex

/-- Paper: Complete Example III.3.2.1.14, p. 291. The curve `E : y² = x³ - x` over `ℂ`. -/
@[expose] def gaussianCurve : WeierstrassCurve ℂ := ⟨0, 0, 0, -1, 0⟩

/-- Paper: Complete Example III.3.2.1.14, p. 291. `w_E = x²` separates the orbits of `μ₄ = {±1, ±i}` acting by
`[-1](x, y) = (x, -y)` and `[i](x, y) = (-x, iy)`: two affine points have the same `x²` exactly
when they lie in one orbit. -/
theorem gaussian_weber_fibers {x y x' y' : ℂ} (h : gaussianCurve.toAffine.Equation x y)
    (h' : gaussianCurve.toAffine.Equation x' y') :
    x ^ 2 = x' ^ 2 ↔ (x' = x ∧ (y' = y ∨ y' = -y)) ∨ (x' = -x ∧ (y' = I * y ∨ y' = -(I * y))) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h h'
  simp only [gaussianCurve] at h h'
  constructor
  · intro hx
    have hx' : (x' - x) * (x' + x) = 0 := by linear_combination -hx
    rcases mul_eq_zero.1 hx' with h1 | h1
    · have hxe : x' = x := sub_eq_zero.1 h1
      subst hxe
      have hy : (y' - y) * (y' + y) = 0 := by linear_combination h' - h
      refine Or.inl ⟨rfl, ?_⟩
      rcases mul_eq_zero.1 hy with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · have hxe : x' = -x := eq_neg_of_add_eq_zero_left h1
      subst hxe
      have hy : (y' - I * y) * (y' + I * y) = 0 := by
        linear_combination h' + h - y ^ 2 * I_sq
      refine Or.inr ⟨rfl, ?_⟩
      rcases mul_eq_zero.1 hy with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · rfl
    · ring

section Sweep292Gaussian

open WeierstrassCurve.Affine

private theorem gaussian_negY (x y : ℂ) : gaussianCurve.toAffine.negY x y = -y := by
  simp only [negY, gaussianCurve]
  ring

/-- `3 P = 0` for an affine point `P = (x, y)` of `y² = x³ - x` iff `y ≠ 0` and `x` is a root of
the `3`-division polynomial `3x⁴ - 6x² - 1`. -/
private theorem gaussian_three_nsmul_iff {x y : ℂ} (h : gaussianCurve.toAffine.Nonsingular x y) :
    3 • (Point.some x y h) = 0 ↔ y ≠ 0 ∧ 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 := by
  have heq := (equation_iff _ _).1 h.1
  simp only [gaussianCurve] at heq
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, add_eq_zero_iff_eq_neg,
    Point.neg_some]
  by_cases hy : y = gaussianCurve.toAffine.negY x y
  · rw [Point.add_self_of_Y_eq hy]
    have hy0 : y = 0 := by
      rw [gaussian_negY] at hy
      linear_combination hy / 2
    refine iff_of_false (fun h' ↦ Point.some_ne_zero _ h'.symm) fun h' ↦ h'.1 hy0
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact hy (by rw [gaussian_negY, neg_zero])
    have hℓ : gaussianCurve.toAffine.slope x x y y * (2 * y) = 3 * x ^ 2 - 1 := by
      rw [slope_of_Y_ne rfl hy, gaussian_negY]
      simp only [gaussianCurve]
      field_simp
      ring
    have haddX : gaussianCurve.toAffine.addX x x (gaussianCurve.toAffine.slope x x y y) =
        gaussianCurve.toAffine.slope x x y y ^ 2 - 2 * x := by
      simp only [addX, gaussianCurve]
      ring
    set ℓ := gaussianCurve.toAffine.slope x x y y with hℓdef
    rw [Point.add_self_of_Y_ne hy, Point.some.injEq]
    constructor
    · rintro ⟨hx, -⟩
      rw [haddX] at hx
      refine ⟨hy0, ?_⟩
      linear_combination (-4 * y ^ 2) * hx + (2 * ℓ * y + 3 * x ^ 2 - 1) * hℓ - 12 * x * heq
    · rintro ⟨-, hq⟩
      have h4 : 4 * y ^ 2 * (ℓ ^ 2 - 3 * x) = 0 := by
        linear_combination (2 * y * ℓ + 3 * x ^ 2 - 1) * hℓ - hq - 12 * x * heq
      have hl : ℓ ^ 2 - 3 * x = 0 :=
        (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
      have hx : gaussianCurve.toAffine.addX x x ℓ = x := by
        rw [haddX]
        linear_combination hl
      refine ⟨hx, ?_⟩
      rcases Y_eq_of_X_eq (nonsingular_add h h fun hxy ↦ hy hxy.2).1 h.1 hx with h1 | h1
      · exfalso
        have hPP : Point.some x y h + Point.some x y h = Point.some x y h := by
          rw [Point.add_self_of_Y_ne hy, Point.some.injEq]
          exact ⟨hx, h1⟩
        exact Point.some_ne_zero _ (add_left_cancel (hPP.trans (add_zero _).symm))
      · exact h1

/-- The roots of `3x⁴ - 6x² - 1` are exactly the `x` with `x² = 1 ± 2/√3`. -/
private theorem gaussian_quartic_iff (x : ℂ) :
    3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 ↔
      x ^ 2 = 1 + 2 / (Real.sqrt 3 : ℂ) ∨ x ^ 2 = 1 - 2 / (Real.sqrt 3 : ℂ) := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    rintro h0
    rw [h0] at hs
    norm_num at hs
  have hfac : 3 * x ^ 4 - 6 * x ^ 2 - 1 =
      3 * ((x ^ 2 - (1 + 2 / (Real.sqrt 3 : ℂ))) * (x ^ 2 - (1 - 2 / (Real.sqrt 3 : ℂ)))) := by
    field_simp
    linear_combination (-(4 : ℂ)) * hs
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left three_ne_zero, Or.inr⟩

end Sweep292Gaussian

/-- Paper: Complete Example III.3.2.1.14, p. 291 (computation of §A.9). The Weber values `x²` of the primitive
`3`-division points of `y² = x³ - x` are `1 ± 2/√3`, and both occur. -/
theorem gaussian_level_three_values :
    (∀ (x y : ℂ) (h : gaussianCurve.toAffine.Nonsingular x y),
        3 • (WeierstrassCurve.Affine.Point.some x y h) = 0 →
          x ^ 2 = 1 + 2 / Real.sqrt 3 ∨ x ^ 2 = 1 - 2 / Real.sqrt 3) ∧
      (∀ v ∈ ({1 + 2 / (Real.sqrt 3 : ℂ), 1 - 2 / (Real.sqrt 3 : ℂ)} : Set ℂ),
        ∃ (x y : ℂ) (h : gaussianCurve.toAffine.Nonsingular x y),
          3 • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ x ^ 2 = v) := by
  refine ⟨fun x y h h3 ↦ (gaussian_quartic_iff x).1 ((gaussian_three_nsmul_iff h).1 h3).2,
    fun v hv ↦ ?_⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq v two_pos
  have hq : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 := (gaussian_quartic_iff x).2 (by rw [hx]; exact hv)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) two_pos
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h0 : x * (x ^ 2 - 1) = 0 := by linear_combination -hy
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rw [h1] at hq; norm_num at hq
    · have h1' : x ^ 2 = 1 := sub_eq_zero.1 h1
      have : 3 * x ^ 4 - 6 * x ^ 2 - 1 = -4 := by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h1']; norm_num
      rw [this] at hq; norm_num at hq
  have hns : gaussianCurve.toAffine.Nonsingular x y := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    simp only [gaussianCurve]
    refine ⟨by linear_combination hy, Or.inr ?_⟩
    simp [hy0]
  exact ⟨x, y, hns, (gaussian_three_nsmul_iff hns).2 ⟨hy0, hq⟩, hx⟩

/-- Paper: Complete Example III.3.2.1.14, p. 291. The two primitive Weber values at level `(3)` generate
`ℚ(i, √3)`. -/
theorem gaussian_level_three_field :
    IntermediateField.adjoin ℚ {I, 1 + 2 / (Real.sqrt 3 : ℂ), 1 - 2 / (Real.sqrt 3 : ℂ)} =
      IntermediateField.adjoin ℚ {I, (Real.sqrt 3 : ℂ)} := by
  have h2 : ∀ K : IntermediateField ℚ ℂ, (2 : ℂ) ∈ K := fun K ↦ by
    simp only [ofNat_mem]
  apply le_antisymm
  · set K := IntermediateField.adjoin ℚ {I, (Real.sqrt 3 : ℂ)}
    have hI : I ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have hs : (Real.sqrt 3 : ℂ) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have hq : 2 / (Real.sqrt 3 : ℂ) ∈ K := K.div_mem (h2 K) hs
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl)
    · exact hI
    · exact K.add_mem K.one_mem hq
    · exact K.sub_mem K.one_mem hq
  · set K := IntermediateField.adjoin ℚ {I, 1 + 2 / (Real.sqrt 3 : ℂ), 1 - 2 / (Real.sqrt 3 : ℂ)}
    have hI : I ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have ha : 1 + 2 / (Real.sqrt 3 : ℂ) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have hs : (Real.sqrt 3 : ℂ) ∈ K := by
      have h := K.div_mem (h2 K) (K.sub_mem ha K.one_mem)
      rwa [add_sub_cancel_left, div_div_cancel₀ two_ne_zero] at h
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact hI
    · exact hs

end Gaussian

section Integral

variable {F : Type*} [Field F] [NumberField F]

/-- Paper: Complete Proof of Lemma III.3.2.1.15, p. 291; joint non-vacuity witness for the hypotheses of
`cm_integral_comparison`.
Standard result: J. H. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, Ch. II,
§§9–10 (a CM elliptic curve over an imaginary quadratic field of class number one admits a
Weierstrass equation smooth outside a finite set `Σ` whose formal `A`-module has
Frobenius-lifting endomorphisms at every `𝔭 ∉ Σ`). -/
public standard_result exists_cm_integral_data (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    (hh : NumberField.classNumber F = 1) :
    ∃ (Sig : Set (HeightOneSpectrum (𝓞 F))), Sig.Finite ∧
      ∃ (W : WeierstrassCurve (Sig.integer F)), IsUnit W.Δ ∧
        ∃ (ρE : TauCeti.FormalModule (𝓞 F) W.formalGroup),
          ∀ v ∉ Sig, ∃ π : 𝓞 F, Ideal.span {π} = v.asIdeal ∧ ∀ n : ℕ,
            PowerSeries.coeff n ((ρE.act π).toPowerSeries -
                PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈
              v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))

section CMIntegralHelpers

open TauCeti IsLocalRing

-- In one variable the uniqueness clause of Lubin–Tate interpolation
-- identifies the characteristic-zero intertwiner with an integral series.
private theorem cm_interpolate {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {π : O} (hπ : Irreducible π) {f g : PowerSeries O}
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
    (P : PowerSeries K) (h₀ : P.constantCoeff = 0) (h₁ : PowerSeries.coeff 1 P = 1)
    (he : (f.map (algebraMap O K)).subst P = P.subst (g.map (algebraMap O K))) :
    ∃ Q : PowerSeries O, P = Q.map (algebraMap O K) := by
  have := hf.finite_residueField
  obtain ⟨Q, _, _, hu⟩ := exists_lubinTate_interpolation hπ hf hg K (fun _ : Unit ↦ 1)
  refine ⟨Q, hu P h₀ ?_ ?_⟩
  · rintro ⟨⟩
    rw [map_one]
    exact h₁
  · simpa only [← PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_unit,
      ← PowerSeries.subst_def] using he

private theorem cm_local_series {S K O D : Type*} [CommRing S] [Field K] [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field D] [Algebra O D] [IsFractionRing O D]
    (j : S →+* K) (i : S →+* O) (e : K →+* D) (hs : e.comp j = (algebraMap O D).comp i)
    {π : O} (hπ : Irreducible π) {f g : PowerSeries S}
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) (f.map i))
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) (g.map i))
    (hg₀ : g.constantCoeff = 0)
    (P : PowerSeries K) (h₀ : P.constantCoeff = 0) (h₁ : PowerSeries.coeff 1 P = 1)
    (he : (f.map j).subst P = P.subst (g.map j)) :
    ∃ Q : PowerSeries O, P.map e = Q.map (algebraMap O D) := by
  have hmap (u : PowerSeries S) :
      (u.map j).map e = (u.map i).map (algebraMap O D) := by
    simpa only [PowerSeries.map_comp, RingHom.comp_apply] using
      congrArg (fun r ↦ u.map r) hs
  refine cm_interpolate hπ hf hg _ (by rw [PowerSeries.constantCoeff_map, h₀, map_zero])
    (by rw [PowerSeries.coeff_map, h₁, map_one]) ?_
  have hg' : (g.map j).constantCoeff = 0 := by rw [PowerSeries.constantCoeff_map, hg₀, map_zero]
  rw [← hmap, ← hmap]
  exact (PowerSeries.map_subst (h := e) (.of_constantCoeff_zero' h₀) (f.map j)).symm.trans
    ((congrArg (PowerSeries.map e) he).trans
      (PowerSeries.map_subst (h := e) (.of_constantCoeff_zero' hg') P))

private theorem cm_lubin_tate {A S O : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing O] [IsLocalRing O] (i : S →+* O) {I : Ideal A}
    (hi : (I.map (algebraMap A S)).map i = maximalIdeal O)
    {π : A} {d : O} (hd : i (algebraMap A S π) = d)
    {q : ℕ} (hq : Nat.card (ResidueField O) = q)
    {G : FormalGroup S} (ρ : FormalModule A G)
    (h : ∀ n : ℕ, PowerSeries.coeff n ((ρ.act π).toPowerSeries - PowerSeries.X ^ q) ∈
      I.map (algebraMap A S)) :
    IsLubinTateSeries d (Nat.card (ResidueField O)) ((ρ.act π).toPowerSeries.map i) := by
  refine ⟨by rw [PowerSeries.constantCoeff_map, (ρ.act π).zero_constantCoeff, map_zero],
    by rw [PowerSeries.coeff_map, ρ.coeff_one_act, hd], ?_⟩
  have hx : PowerSeries.map (residue O) (PowerSeries.X ^ q) = PowerSeries.X ^ q := by
    rw [map_pow, PowerSeries.map_X]
  rw [hq, ← sub_eq_zero, ← hx, ← map_sub]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, ← hi]
  have hm := Ideal.mem_map_of_mem i (h n)
  rwa [← PowerSeries.coeff_map, map_sub, map_pow, PowerSeries.map_X] at hm

private theorem cm_generic_commute {A S K : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [Field K] [Algebra ℚ K] (j : S →+* K) {G H : FormalGroup S}
    (ρ : FormalModule A G) (τ : FormalModule A H)
    (u : FormalGroupHom (G.map j) (H.map j)) (a : A) :
    u.comp ((ρ.act a).map j) = ((τ.act a).map j).comp u := by
  apply FormalGroupHom.coeff_one_injective
  simp only [FormalGroupHom.coeff_one_comp, FormalGroupHom.map_toPowerSeries,
    PowerSeries.coeff_map, FormalModule.coeff_one_act]
  exact mul_comm _ _

-- Descend the homomorphism equation along the injection S → K. The unit
-- linear coefficient gives the inverse directly over S.
private theorem cm_descend {A S K : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [Field K] [Algebra ℚ K] (j : S →+* K) (hj : Function.Injective j)
    {G H : FormalGroup S} (ρ : FormalModule A G) (τ : FormalModule A H)
    (u : FormalGroupHom (G.map j) (H.map j)) (hu : PowerSeries.coeff 1 u.toPowerSeries = 1)
    (P : PowerSeries S) (hP : P.map j = u.toPowerSeries) :
    ∃ (f : ρ.Hom τ) (f' : τ.Hom ρ),
      f'.comp f = FormalModule.Hom.id _ ∧ f.comp f' = FormalModule.Hom.id _ := by
  have hzero : P.constantCoeff = 0 :=
    hj (by rw [← PowerSeries.constantCoeff_map, hP, u.zero_constantCoeff, map_zero])
  have hone : PowerSeries.coeff 1 P = 1 :=
    hj (by rw [← PowerSeries.coeff_map, hP, hu, map_one])
  have hhom : G.homDefect H P = 0 := by
    have hm : MvPowerSeries.map j (G.homDefect H P) = MvPowerSeries.map j 0 := by
      rw [FormalGroup.map_homDefect hzero j, hP, u.homDefect_toPowerSeries, map_zero]
    exact MvPowerSeries.ext fun m ↦ hj (congrArg (MvPowerSeries.coeff m) hm)
  let f := FormalGroupHom.ofHomDefectEqZero hzero hhom
  have hf : f.toPowerSeries = P := FormalGroupHom.ofHomDefectEqZero_toPowerSeries _ _
  let e := f.toIso (by rw [hf, hone]; exact isUnit_one)
  have he : e.toHom.map j = u := by
    apply FormalGroupHom.ext
    dsimp only [e]
    rw [FormalGroupHom.map_toPowerSeries, FormalGroupHom.toIso_toHom, hf, hP]
  have hc (a : A) : e.toHom.comp (ρ.act a) = (τ.act a).comp e.toHom := by
    apply FormalGroupHom.ext
    apply PowerSeries.map_injective j hj
    rw [← FormalGroupHom.map_toPowerSeries, ← FormalGroupHom.map_toPowerSeries,
      FormalGroupHom.map_comp, FormalGroupHom.map_comp, he, cm_generic_commute j ρ τ]
  refine ⟨⟨e.toHom, hc⟩, ⟨e.symm.toHom, ρ.comp_act_symm e hc⟩, ?_, ?_⟩
  · apply FormalModule.Hom.ext
    simp only [FormalModule.Hom.comp_toFormalGroupHom, FormalModule.Hom.id_toFormalGroupHom,
      FormalGroupIso.symm_toHom, FormalGroupIso.invHom_comp_toHom]
  · apply FormalModule.Hom.ext
    simp only [FormalModule.Hom.comp_toFormalGroupHom, FormalModule.Hom.id_toFormalGroupHom,
      FormalGroupIso.symm_toHom, FormalGroupIso.toHom_comp_invHom]

variable {g : Ground F F} {c : CoherentGenerators g}

-- For H = F the Artin twist is trivial, so the relative prime isogeny
-- is exactly the scalar action of the chosen generator.
private theorem cm_prime_action (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) :
    (M.action.act (c.pi v)).toPowerSeries = (M.idealHom (primeIdeal v)).toPowerSeries := by
  have hp : idealPrincipalizer c (primeIdeal v) = c.pi v := by
    have h := congrArg Prod.fst (primePairProduct_eq c (primeIdeal v) [v] (by simp))
    have he : c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) 1 =
        idealPrincipalizer c (primeIdeal v) := h
    rw [map_one, mul_one] at he
    exact he.symm
  have ht : (idealLog c).map (g.sigma (primeIdeal v)).toRingHom = idealLog c := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, Subsingleton.elim (g.sigma (primeIdeal v)) 1]
    rfl
  apply PowerSeries.map_injective _ RingOfIntegers.coe_injective
  rw [M.action_map, M.idealHom_map, isogenySeries, scalarSeries]
  dsimp only
  rw [hp, RingOfIntegers.coe_eq_algebraMap]
  congr 1
  exact PowerSeries.substInvOfIsUnit_congr ht.symm _ _

private theorem cm_model_frob (M : IntegralModel c) (S : Type*) [CommRing S] [Algebra (𝓞 F) S]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    PowerSeries.coeff n (((M.action.map (Algebra.ofId (𝓞 F) S)).act (c.pi v)).toPowerSeries -
      PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈ v.asIdeal.map (algebraMap (𝓞 F) S) := by
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  have hm : PowerSeries.coeff n ((M.action.act (c.pi v)).toPowerSeries -
      PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map, map_sub, map_pow,
      PowerSeries.map_X, cm_prime_action, M.primeHom_reduction v v hw, sub_self, map_zero]
  have h := Ideal.mem_map_of_mem (algebraMap (𝓞 F) S) hm
  rw [← PowerSeries.coeff_map, map_sub, map_pow, PowerSeries.map_X] at h
  have he : ((M.action.map (Algebra.ofId (𝓞 F) S)).act (c.pi v)).toPowerSeries =
      (M.action.act (c.pi v)).toPowerSeries.map (algebraMap (𝓞 F) S) :=
    (congrArg FormalGroupHom.toPowerSeries
      (M.action.map_act (Algebra.ofId (𝓞 F) S) (c.pi v))).trans
      (FormalGroupHom.map_toPowerSeries (M.action.act (c.pi v)) (algebraMap (𝓞 F) S))
  exact (congrArg (fun P : PowerSeries S ↦ PowerSeries.coeff n
    (P - PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈ v.asIdeal.map (algebraMap (𝓞 F) S)) he).mpr h

private theorem cm_coefficient_integral (c : CoherentGenerators g)
    {Sig : Set (HeightOneSpectrum (𝓞 F))} {G H : FormalGroup (Sig.integer F)}
    (ρ : FormalModule (𝓞 F) G) (τ : FormalModule (𝓞 F) H)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ Sig)
    (hρ : ∀ n : ℕ, PowerSeries.coeff n ((ρ.act (c.pi v)).toPowerSeries -
        PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈ v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F)))
    (hτ : ∀ n : ℕ, PowerSeries.coeff n ((τ.act (c.pi v)).toPowerSeries -
        PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈ v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F)))
    (u : FormalGroupHom (G.map (Sig.integer F).val.toRingHom) (H.map (Sig.integer F).val.toRingHom))
    (hu : PowerSeries.coeff 1 u.toPowerSeries = 1) (n : ℕ) :
    v.valuation F (PowerSeries.coeff n u.toPowerSeries) ≤ 1 := by
  let j := (Sig.integer F).val.toRingHom
  let e := algebraMap F (v.adicCompletion F)
  let i := (e.comp j).codRestrict (v.adicCompletionIntegers F) fun x ↦
    (v.algebraMap_mem_adicCompletionIntegers_iff _).mpr (x.property v hv)
  let d := algebraMap (𝓞 F) (v.adicCompletionIntegers F)
  have hd : i.comp (algebraMap (𝓞 F) (Sig.integer F)) = d := by
    exact RingHom.ext fun a ↦ Subtype.ext
      (v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := F) a)
  have hi : (v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))).map i =
      maximalIdeal (v.adicCompletionIntegers F) := by
    rw [Ideal.map_map, hd]
    exact v.map_asIdeal_adicCompletionIntegers
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  have hπ : Irreducible (d (c.pi v)) := primeGenerator_uniformizer c hw
  have hq := v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := F)
  have hd' : i (algebraMap (𝓞 F) (Sig.integer F) (c.pi v)) = d (c.pi v) :=
    DFunLike.congr_fun hd _
  have he := congrArg FormalGroupHom.toPowerSeries (cm_generic_commute j ρ τ u (c.pi v)).symm
  simp only [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries] at he
  obtain ⟨Q, hQ⟩ := cm_local_series j i e rfl hπ (cm_lubin_tate i hi hd' hq τ hτ)
    (cm_lubin_tate i hi hd' hq ρ hρ) (ρ.act _).zero_constantCoeff
    u.toPowerSeries u.zero_constantCoeff hu he
  apply (v.algebraMap_mem_adicCompletionIntegers_iff _).mp
  rw [← PowerSeries.coeff_map, hQ, PowerSeries.coeff_map]
  exact (PowerSeries.coeff n Q).property

private theorem cm_compare_model (M : IntegralModel c)
    {Sig : Set (HeightOneSpectrum (𝓞 F))} {H : FormalGroup (Sig.integer F)}
    (τ : FormalModule (𝓞 F) H)
    (hτ : ∀ v ∉ Sig, ∀ n : ℕ, PowerSeries.coeff n ((τ.act (c.pi v)).toPowerSeries -
        PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈ v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))) :
    let ρ := M.action.map (Algebra.ofId (𝓞 F) (Sig.integer F))
    ∃ (f : ρ.Hom τ) (f' : τ.Hom ρ),
      f'.comp f = FormalModule.Hom.id _ ∧ f.comp f' = FormalModule.Hom.id _ := by
  intro ρ
  let j := (Sig.integer F).val.toRingHom
  let G := M.law.map (Algebra.ofId (𝓞 F) (Sig.integer F)).toRingHom
  -- This is exp_H ∘ log_G over F. The same series is integral at each v outside Sig.
  let u := FormalGroupHom.ofCoeffOne (G.map j) (H.map j) 1
  have hu : PowerSeries.coeff 1 u.toPowerSeries = 1 := FormalGroupHom.coeff_one_ofCoeffOne 1
  have h (n : ℕ) : PowerSeries.coeff n u.toPowerSeries ∈ Sig.integer F := by
    intro v hv
    exact cm_coefficient_integral c ρ τ v hv (cm_model_frob M _ v) (hτ v hv) u hu n
  refine cm_descend j Subtype.val_injective ρ τ u hu
    (PowerSeries.mk fun n ↦ ⟨_, h n⟩) ?_
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rfl

end CMIntegralHelpers

/-- Paper: Complete Lemma III.3.2.1.15, p. 291. Let `F` be imaginary quadratic of class number one (so `H = F`),
`Σ` a finite set of primes, `W` a Weierstrass equation over `𝒪_{F,Σ}` smooth away from `Σ`
(`Δ` a unit) with its normalized differential, and `ρ_E` the formal `A`-module structure on `Ê`
given by complex multiplication. Assume, as supplied by complex multiplication
(Silverman, Advanced Topics, Ch. II, §§9–10), that each `𝔭 ∉ Σ` has a generator `π` whose
series `[π]_{Ê}` reduces to `T^{N𝔭}` modulo `𝔭`. Then the principalizers can be chosen to be
such Frobenius lifts at every `𝔭 ∉ Σ`, and for them `G ≅ Ê` as formal `A`-modules over `𝒪_{F,Σ}`.
The Frobenius-lift hypothesis is the cited input of the printed proof, made explicit. -/
theorem cm_integral_comparison (g : Ground F F) (hF : Module.finrank ℚ F = 2)
    [IsTotallyComplex F] (hh : NumberField.classNumber F = 1)
    (Sig : Set (HeightOneSpectrum (𝓞 F))) (hSig : Sig.Finite)
    (W : WeierstrassCurve (Sig.integer F)) (hW : IsUnit W.Δ)
    (ρE : TauCeti.FormalModule (𝓞 F) W.formalGroup)
    (hfrob : ∀ v ∉ Sig, ∃ π : 𝓞 F, Ideal.span {π} = v.asIdeal ∧ ∀ n : ℕ,
      PowerSeries.coeff n ((ρE.act π).toPowerSeries -
          PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈
        v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))) :
    ∃ (c : CoherentGenerators g) (M : IntegralModel c),
      (∀ v ∉ Sig, ∀ n : ℕ,
        PowerSeries.coeff n ((ρE.act (c.pi v)).toPowerSeries -
            PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈
          v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))) ∧
      ∃ (f : TauCeti.FormalModule.Hom (M.action.map (Algebra.ofId (𝓞 F) (Sig.integer F))) ρE)
        (f' : TauCeti.FormalModule.Hom ρE (M.action.map (Algebra.ofId (𝓞 F) (Sig.integer F)))),
        f'.comp f = TauCeti.FormalModule.Hom.id _ ∧ f.comp f' = TauCeti.FormalModule.Hom.id _ := by
  have := NumberField.classNumber_eq_one_iff.mp hh
  have hgen (v : HeightOneSpectrum (𝓞 F)) :
      ∃ π : 𝓞 F, Ideal.span {π} = v.asIdeal ∧ (v ∉ Sig → ∀ n : ℕ,
        PowerSeries.coeff n ((ρE.act π).toPowerSeries - PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈
          v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))) := by
    by_cases hv : v ∈ Sig
    · exact ⟨_, Submodule.IsPrincipal.span_singleton_generator v.asIdeal, fun h ↦ (h hv).elim⟩
    obtain ⟨π, hp, he⟩ := hfrob v hv
    exact ⟨π, hp, fun _ ↦ he⟩
  choose π hπ hf using hgen
  have hfix (σ : Gal(F/F)) (x : 𝓞 F) : RingOfIntegers.mapAlgEquiv σ x = x := by
    rw [Subsingleton.elim σ 1]
    exact RingOfIntegers.ext rfl
  let c : CoherentGenerators g :=
    { pi := π
      generates := fun v ↦ by
        rw [hπ]
        refine (Ideal.map_id v.asIdeal).symm.trans (congrArg (fun f ↦ Ideal.map f v.asIdeal) ?_)
        exact RingHom.ext fun _ ↦ RingOfIntegers.ext rfl
      commute := fun v w ↦ by rw [hfix, hfix, mul_comm] }
  obtain ⟨M⟩ := globalRelativeFormalModule c
  exact ⟨c, M, hf, cm_compare_model M ρE hf⟩

end Integral

end Masullo.ADIII
