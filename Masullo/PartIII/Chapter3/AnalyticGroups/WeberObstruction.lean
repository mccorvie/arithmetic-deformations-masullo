module

public import Masullo.PartIII.Chapter3.AnalyticGroups.BoundedChart
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Masullo.PartIII.Chapter3.AnalyticGroups.WeberObstruction_Imports
import Masullo.Meta.StandardResult

/-! Complete, Part III, Chapter 3.

ADIII v1, §11.1.4, pp. 40–42 (TeX lines 3920–4148). Weber functions on the local analytic
groups and the unit orbits: Definitions 11.14, 11.15, 11.20, Lemmas 11.16, 11.17, 11.19, 11.21,
Proposition 11.18 and Examples 11.1.3, 11.1.4.

Conventions. As in the paper (Lemma 11.17, Proposition 11.18), statements about germs on a block
`V_σ` or on `V_H` are made in logarithm parameters, where Lemma 11.7 identifies the local group
with `(V, +)` near zero. There the global unit `u` acts on the block over `σ` by the scalar `σ(u)`
and on `V_H` diagonally by `(τ(u))_τ`. A meromorphic germ at zero is represented by a quotient
`num / den` of two germs analytic at zero with `den` not identically zero near zero.

Standing hypotheses: `g : Ground F H` and `c : CoherentGenerators g` where the formal group
enters (Definition 11.15, Lemma 11.16); the archimedean bound (11.1.2) and a radius of Lemma 11.5
where the analytic germ of `W_C` is used. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain Filter
open scoped Topology nonZeroDivisors

section Germs

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Paper: Complete Definition III.3.2.1.16, p. 292. A meromorphic germ at zero, represented as a quotient of two
germs analytic at zero whose denominator is not identically zero near zero. -/
structure MeromorphicQuotient where
  /-- The numerator. -/
  num : E → ℂ
  /-- The denominator. -/
  den : E → ℂ
  num_analyticAt : AnalyticAt ℂ num 0
  den_analyticAt : AnalyticAt ℂ den 0
  den_frequently_ne : ∃ᶠ z in 𝓝 (0 : E), den z ≠ 0

variable {E}

/-- Paper: Complete Definition III.3.2.1.16, p. 292. A meromorphic germ `P/Q` is invariant under an action when
`P(u·z) Q(z) = Q(u·z) P(z)` as germs at zero, for every `u`. -/
def MeromorphicQuotient.IsInvariant {G : Type*} (act : G → E → E) (f : MeromorphicQuotient E) :
    Prop :=
  ∀ u : G, ∀ᶠ z in 𝓝 (0 : E), f.num (act u z) * f.den z = f.den (act u z) * f.num z

/-- Paper: Complete Definition III.3.2.1.16, p. 292. A Weber tuple on the germ: a finite tuple of invariant
meromorphic germs whose fibres, near zero and wherever all of them are defined (nonzero
denominators), are exactly the orbits of the acting group. A Weber function is the case `k = 1`. -/
def IsWeberTuple {G : Type*} (act : G → E → E) {k : ℕ} (f : Fin k → MeromorphicQuotient E) :
    Prop :=
  (∀ i, (f i).IsInvariant act) ∧
    ∃ N ∈ 𝓝 (0 : E), ∀ z ∈ N, ∀ w ∈ N, (∀ i, (f i).den z ≠ 0) → (∀ i, (f i).den w ≠ 0) →
      ((∀ i, (f i).num z / (f i).den z = (f i).num w / (f i).den w) ↔ ∃ u : G, w = act u z)

/-- Paper: Complete Definition III.3.2.1.16, p. 292. Characterizing lemma for `MeromorphicQuotient.IsInvariant`. -/
theorem MeromorphicQuotient.isInvariant_iff {G : Type*} (act : G → E → E)
    (f : MeromorphicQuotient E) :
    f.IsInvariant act ↔
      ∀ u : G, ∀ᶠ z in 𝓝 (0 : E), f.num (act u z) * f.den z = f.den (act u z) * f.num z :=
  Iff.rfl

/-- Paper: Complete Definition III.3.2.1.16, p. 292. Characterizing lemma for `IsWeberTuple`. -/
theorem isWeberTuple_iff {G : Type*} (act : G → E → E) {k : ℕ}
    (f : Fin k → MeromorphicQuotient E) :
    IsWeberTuple act f ↔ (∀ i, (f i).IsInvariant act) ∧
      ∃ N ∈ 𝓝 (0 : E), ∀ z ∈ N, ∀ w ∈ N, (∀ i, (f i).den z ≠ 0) → (∀ i, (f i).den w ≠ 0) →
        ((∀ i, (f i).num z / (f i).den z = (f i).num w / (f i).den w) ↔
          ∃ u : G, w = act u z) :=
  Iff.rfl

/-- Paper: Complete Definition III.3.2.1.16, p. 292; non-vacuity witness. On `ℂ` with the action of `{±1}`
by multiplication, `z ↦ z²` is a Weber function. -/
theorem isWeberTuple_sq_witness :
    ∃ f : Fin 1 → MeromorphicQuotient ℂ,
      IsWeberTuple (fun (u : ℤˣ) (z : ℂ) ↦ ((u : ℤ) : ℂ) * z) f := by
  refine ⟨fun _ ↦ ⟨fun z ↦ z ^ 2, fun _ ↦ 1, by fun_prop, analyticAt_const,
    Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ ↦ one_ne_zero)⟩, ?_, ?_⟩
  · intro i u
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  · refine ⟨Set.univ, Filter.univ_mem, fun z _ w _ _ _ ↦ ?_⟩
    simp only [div_one]
    constructor
    · intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h 0) with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    · rintro ⟨u, rfl⟩ _
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp

end Germs

section UnitActions

variable (F H : Type*) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete §III.3.2.1.4 (proof of Proposition 11.18). In logarithm parameters on the block
over `σ`, the global unit `u` acts by the scalar `σ(u)` on every coordinate. -/
@[expose] def blockUnitAct (σ : F →+* ℂ) (u : (𝓞 F)ˣ)
    (z : ComplexEmbedding.Extension H σ → ℂ) : ComplexEmbedding.Extension H σ → ℂ :=
  σ ((u : 𝓞 F) : F) • z

/-- Paper: Complete §III.3.2.1.4 (Definition 11.20, Lemma 11.21). In logarithm parameters on `V_H`, the
global unit `u` acts diagonally by `(τ(u))_τ`. -/
@[expose] def fullUnitAct (u : (𝓞 F)ˣ) (z : (H →+* ℂ) → ℂ) : (H →+* ℂ) → ℂ :=
  fun τ ↦ τ (algebraMap F H ((u : 𝓞 F) : F)) * z τ

/-- Paper: Complete Definition III.3.2.1.23, p. 293, (III.3.2.1.17). The Zariski closure `D` in the diagonal torus
`(ℂˣ)^{H → ℂ}` of the image `{(τ(u))_τ : u ∈ A^×}`: the points of the torus at which every
polynomial vanishing on the unit image vanishes. -/
def unitClosure : Set ((H →+* ℂ) → ℂˣ) :=
  {t | ∀ p : MvPolynomial (H →+* ℂ) ℂ,
    (∀ u : (𝓞 F)ˣ, MvPolynomial.eval (fun τ ↦ τ (algebraMap F H ((u : 𝓞 F) : F))) p = 0) →
      MvPolynomial.eval (fun τ ↦ (t τ : ℂ)) p = 0}

/-- Paper: Complete Definition III.3.2.1.23, p. 293. Characterizing lemma for `unitClosure`. -/
theorem mem_unitClosure_iff (t : (H →+* ℂ) → ℂˣ) :
    t ∈ unitClosure F H ↔ ∀ p : MvPolynomial (H →+* ℂ) ℂ,
      (∀ u : (𝓞 F)ˣ, MvPolynomial.eval (fun τ ↦ τ (algebraMap F H ((u : 𝓞 F) : F))) p = 0) →
        MvPolynomial.eval (fun τ ↦ (t τ : ℂ)) p = 0 :=
  Iff.rfl

/-- Paper: Complete Definition III.3.2.1.23, p. 293; non-vacuity. Every diagonal unit image lies in `D`. -/
theorem unitImage_mem_unitClosure (u : (𝓞 F)ˣ) :
    ∃ t ∈ unitClosure F H, ∀ τ, (t τ : ℂ) = τ (algebraMap F H ((u : 𝓞 F) : F)) := by
  have hne : ∀ τ : H →+* ℂ, τ (algebraMap F H ((u : 𝓞 F) : F)) ≠ 0 := fun τ ↦ by
    rw [map_ne_zero, map_ne_zero]
    exact fun h ↦ u.ne_zero (RingOfIntegers.coe_eq_zero_iff.mp h)
  exact ⟨fun τ ↦ Units.mk0 _ (hne τ), fun p hp ↦ hp u, fun τ ↦ rfl⟩

end UnitActions

section TorsionInvariant

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete Definition III.3.2.1.17, p. 292. The roots of unity `C = μ(F)` form a finite group. -/
noncomputable instance instFintypeTorsionSec11d : Fintype (Units.torsion F) :=
  Fintype.ofFinite _

/-- Paper: Complete Definition III.3.2.1.17, p. 292, (III.3.2.1.13). `W_C(T) = ∏_{u ∈ C} [u]_G(T) ∈ B⟦T⟧`, `B = 𝓞_H`,
the ordinary product of the series `[u]_G` of the integral formal `A`-module (Theorem 1.9). -/
@[expose] def torsionInvariant (M : IntegralModel c) : PowerSeries (𝓞 H) :=
  ∏ u : Units.torsion F, (M.action.act ((u : (𝓞 F)ˣ) : 𝓞 F)).toPowerSeries

section InvariantExpansion

open PowerSeries

/-- Iterating division of the nonconstant part by W gives all coefficients. After n
steps the error is divisible by X^n, so the resulting substitution is exact. -/
private theorem expansion_of_division {R : Type*} [CommRing R] (S : Set (PowerSeries R))
    (W : PowerSeries R) (hW : W.constantCoeff = 0)
    (step : ∀ f : S, ∃ g : S, f.val = W * g.val + C f.val.constantCoeff)
    (f : S) : ∃ P : PowerSeries R, P.subst W = f.val := by
  choose next hn using step
  let P := fun a : S ↦ PowerSeries.mk fun i ↦ (next^[i] a).val.constantCoeff
  have hP (a : S) : P a = X * P (next a) + C a.val.constantCoeff := by
    simpa only [P, coeff_mk, constantCoeff_mk, Function.iterate_succ_apply,
      Function.iterate_zero_apply] using eq_X_mul_shift_add_const (P a)
  have hs := HasSubst.of_constantCoeff_zero' hW
  have he (a : S) : (P a).subst W - a.val = W * ((P (next a)).subst W - (next a).val) := by
    conv_lhs => rhs; rw [hn a]
    rw [hP a, subst_add hs, subst_mul hs, subst_X hs, subst_C, mul_sub]
    exact add_sub_add_right_eq_sub _ _ (C a.val.constantCoeff)
  have hd (n : ℕ) (a : S) : X ^ n ∣ (P a).subst W - a.val := by
    induction n generalizing a with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      rw [he, pow_succ']
      exact mul_dvd_mul (X_dvd_iff.mpr hW) (ih _)
  refine ⟨P f, sub_eq_zero.mp (PowerSeries.ext fun n ↦ ?_)⟩
  rw [map_zero]
  exact X_pow_dvd_iff.mp (hd (n+1) f) n (Nat.lt_succ_self n)

/-- The tangent character rules out positive orders below its order m. -/
private theorem invariant_X_pow_dvd {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} {U f : PowerSeries R} (hu : IsPrimitiveRoot U.constantCoeff m)
    (hf : f.constantCoeff = 0) (hi : f.subst (X * U) = f) : X ^ m ∣ f := by
  have hz : constantCoeff (X * U) = 0 := by rw [map_mul, constantCoeff_X, zero_mul]
  have hs := HasSubst.of_constantCoeff_zero' hz
  suffices ∀ n ≤ m, X ^ n ∣ f from this m le_rfl
  intro n
  induction n with
  | zero => intro _; rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    intro hn
    by_cases hn0 : n = 0
    · rw [hn0, Nat.zero_add, pow_one]; exact X_dvd_iff.mpr hf
    obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hn)
    rw [hp, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    rw [hp, subst_mul hs, subst_pow hs, subst_X hs, mul_pow, mul_assoc] at hi
    have he := mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R := R))) hi
    have hc : constantCoeff (p.subst (X * U)) = p.constantCoeff :=
      constantCoeff_subst_of_constantCoeff_zero hz p
    have he' := congrArg (constantCoeff (R := R)) he
    rw [map_mul, map_pow, hc] at he'
    by_contra h
    have hd := hu.dvd_of_pow_eq_one n (mul_right_cancel₀ h (he'.trans (one_mul _).symm))
    exact (Nat.not_le_of_lt hn) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)

private theorem torsion_product_fixed (M : IntegralModel c) (u : Units.torsion F) :
    (torsionInvariant M).subst (M.action.act ((u : (𝓞 F)ˣ) : 𝓞 F)).toPowerSeries =
      torsionInvariant M := by
  rw [torsionInvariant, ← coe_substAlgHom (M.action.act _).hasSubst, map_prod]
  apply Fintype.prod_equiv (Equiv.mulRight u)
  intro v
  rw [coe_substAlgHom, ← M.action.act_mul_toPowerSeries]
  rfl

private theorem torsion_product_factor (M : IntegralModel c) :
    ∃ U : PowerSeries (𝓞 H), IsUnit U ∧
      torsionInvariant M = X ^ Fintype.card (Units.torsion F) * U := by
  refine ⟨∏ u : Units.torsion F, M.scalarQuotient ((u : (𝓞 F)ˣ) : 𝓞 F), ?_, ?_⟩
  · apply IsUnit.prod_univ_iff.mpr
    intro u
    rw [PowerSeries.isUnit_iff_constantCoeff, (M.scalarQuotient_spec _).2]
    exact (u.val.isUnit.map (algebraMap (𝓞 F) (𝓞 H)))
  · simp only [torsionInvariant, ← (M.scalarQuotient_spec _).1, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]

private theorem torsion_product_dvd (M : IntegralModel c) {f : PowerSeries (𝓞 H)}
    (hf : ∀ u : Units.torsion F, f.subst (M.action.act ((u : (𝓞 F)ˣ) : 𝓞 F)).toPowerSeries = f) :
    torsionInvariant M ∣ f - C f.constantCoeff := by
  obtain ⟨u, hu⟩ : ∃ u : Units.torsion F, orderOf u = Nat.card (Units.torsion F) :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [Nat.card_eq_fintype_card, ← IsPrimitiveRoot.iff_orderOf,
    ← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff] at hu
  have hp := hu.map_of_injective (RingOfIntegers.algebraMap.injective F H)
  rw [← (M.scalarQuotient_spec _).2] at hp
  obtain ⟨U, hU, hfac⟩ := torsion_product_factor M
  rw [hfac]
  have hd : X ^ Fintype.card (Units.torsion F) ∣ f - C f.constantCoeff := by
    apply invariant_X_pow_dvd hp
    · rw [map_sub, constantCoeff_C, sub_self]
    · rw [(M.scalarQuotient_spec _).1, subst_sub (M.action.act _).hasSubst, hf u, subst_C]
      rfl
  obtain ⟨p, hp'⟩ := hd
  rw [hp']
  exact mul_dvd_mul_left _ hU.dvd

end InvariantExpansion

/-- Paper: Complete Lemma III.3.2.1.18, p. 292, (III.3.2.1.14). `B⟦T⟧^C = B⟦W_C(T)⟧`: a series over `B = 𝓞_H` is
invariant under substitution of every `[u]_G`, `u ∈ C`, exactly when it is a power series in
`W_C`. -/
theorem torsionInvariant_invariants (M : IntegralModel c) :
    {f : PowerSeries (𝓞 H) |
        ∀ u : Units.torsion F, f.subst (M.action.act ((u : (𝓞 F)ˣ) : 𝓞 F)).toPowerSeries = f} =
      Set.range fun P : PowerSeries (𝓞 H) ↦ P.subst (torsionInvariant M) := by
  obtain ⟨U, hU, hfac⟩ := torsion_product_factor M
  have hn : torsionInvariant M ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hU.ne_zero
  have hz : (torsionInvariant M).constantCoeff = 0 := by
    rw [hfac, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow Fintype.card_pos.ne', zero_mul]
  ext f
  constructor
  · intro hf
    refine expansion_of_division {p : PowerSeries (𝓞 H) | ∀ u : Units.torsion F,
      p.subst (M.action.act ((u : (𝓞 F)ˣ) : 𝓞 F)).toPowerSeries = p}
      _ hz ?_ ⟨f, hf⟩
    intro a
    obtain ⟨b, hb⟩ := torsion_product_dvd M a.property
    refine ⟨⟨b, ?_⟩, sub_eq_iff_eq_add.mp hb⟩
    intro u
    apply mul_left_cancel₀ hn
    have he := congrArg (PowerSeries.subst (M.action.act ((u : (𝓞 F)ˣ) : 𝓞 F)).toPowerSeries) hb
    rw [PowerSeries.subst_mul (M.action.act _).hasSubst, torsion_product_fixed,
      PowerSeries.subst_sub (M.action.act _).hasSubst, a.property u, PowerSeries.subst_C] at he
    exact he.symm.trans hb
  · rintro ⟨P, rfl⟩ u
    rw [PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hz)
      (M.action.act _).hasSubst, torsion_product_fixed]

section AnalyticTorsion

open TauCeti PowerSeries

private theorem weber_log_taylor {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ) :
    taylorSeries (archLog c τ) 0 = (idealLog c).map τ ∧ archLog c τ 0 = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ coeff n (archLogSeries c τ))
  have hp : HasFPowerSeriesAt (archLog c τ) p 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simpa only [p, FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul,
      mul_comm (z ^ _)] using archLog_eq_tsum_coeff c hC τ (mem_ball_zero_iff.mp hz)
  have ht : taylorSeries (archLog c τ) 0 = (idealLog c).map τ := by
    ext n
    rw [hp.coeff_taylorSeries]
    exact FormalMultilinearSeries.coeff_ofScalars
  refine ⟨ht, ?_⟩
  rw [← constantCoeff_taylorSeries (f := archLog c τ) (a := 0), ht,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff, map_zero]

/-- Restrict the inverse on the full product to the diagonal and project to τ. -/
private theorem weber_exp_germ {C ρ : ℝ} (hC : PrincipalizerBound c C)
    (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) :
    AnalyticAt ℂ (archExp c ρ τ) 0 ∧ archExp c ρ τ 0 = 0 ∧
      archLog c τ ∘ archExp c ρ τ =ᶠ[𝓝 0] fun z ↦ z := by
  obtain ⟨hr, -, huniq, hd⟩ := (isInverseRadius_iff c).mp hρ
  have hr' := half_pos hr
  let d : ℂ → (H →+* ℂ) → ℂ := fun z _ ↦ z
  have hm (z : ℂ) (hz : ‖z‖ < ρ / 2) : ‖d z‖ < ρ / 2 :=
    lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun _ ↦ le_rfl) hz
  have hmap : Set.MapsTo d (Metric.ball 0 (ρ / 2)) (Metric.ball 0 (ρ / 2)) :=
    fun z hz ↦ mem_ball_zero_iff.mpr (hm z (mem_ball_zero_iff.mp hz))
  have hdiff : Differentiable ℂ d := differentiable_pi.mpr fun _ ↦ differentiable_id
  have h0 : ‖(0 : (H →+* ℂ) → ℂ)‖ < ρ / 2 := by rwa [norm_zero]
  have hL0 : archLogVec c 0 = 0 := funext fun v ↦ (weber_log_taylor hC v).2
  have hz := (huniq 0 h0).unique (archExpVec_spec c hρ h0)
    ⟨by rw [norm_zero]; exact hr.le, hL0⟩
  refine ⟨(differentiableOn_pi.mp (hd.comp hdiff.differentiableOn hmap) τ).analyticAt
    (Metric.ball_mem_nhds _ hr'), congrFun hz τ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr'] with z hz'
  exact congrFun (archExpVec_spec c hρ (hm z (mem_ball_zero_iff.mp hz'))).2 τ

private theorem weber_taylor_comp {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    taylorSeries (f ∘ g) 0 = (taylorSeries f 0).subst (taylorSeries g 0) := by
  rw [taylorSeries_comp (by rwa [hg0]) hg, hg0, map_zero, sub_zero]

private theorem weber_exp_taylor {C ρ : ℝ} (hC : PrincipalizerBound c C)
    (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) :
    taylorSeries (archExp c ρ τ) 0 =
      ((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).map τ := by
  obtain ⟨he, he0, hi⟩ := weber_exp_germ hC hρ τ
  have hl := (archLog_differentiableOn c hC τ).analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)
  have ht := taylorSeries_congr hi
  rw [weber_taylor_comp hl he he0, (weber_log_taylor hC τ).1, taylorSeries_id] at ht
  let Q := (idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)
  have hs := HasSubst.of_constantCoeff_zero' (idealLog_constantCoeff c)
  have hq : (Q.map τ).subst ((idealLog c).map τ) = X := by
    have hmap : (Q.subst (idealLog c)).map τ = (Q.map τ).subst ((idealLog c).map τ) :=
      PowerSeries.map_subst hs Q
    have hleft : Q.subst (idealLog c) = X :=
      subst_substInvOfIsUnit_left _ (idealLog_constantCoeff c) _
    rw [← hmap, hleft]
    exact PowerSeries.map_X τ
  have hl' : HasSubst ((idealLog c).map τ) := HasSubst.of_constantCoeff_zero' (by
    rw [← (weber_log_taylor hC τ).1, constantCoeff_taylorSeries, (weber_log_taylor hC τ).2])
  have he' : HasSubst (taylorSeries (archExp c ρ τ) 0) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_taylorSeries.trans he0)
  have h := subst_comp_subst_apply hl' he' (Q.map τ)
  rw [hq, subst_X he', ht, X_subst] at h
  exact h

private theorem weber_action_taylor (M : IntegralModel c) {C ρ : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) (a : 𝓞 F) :
    taylorSeries (archExp c ρ τ ∘ (τ (algebraMap F H (a : F)) • archLog c τ)) 0 =
      (M.action.act a).toPowerSeries.map (τ.comp (algebraMap (𝓞 H) H)) := by
  have hl := (archLog_differentiableOn c hC τ).analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)
  have ha : AnalyticAt ℂ (τ (algebraMap F H (a : F)) • archLog c τ) 0 :=
    analyticAt_const.mul hl
  have h0 : (τ (algebraMap F H (a : F)) • archLog c τ) 0 = 0 := by
    rw [Pi.smul_apply, (weber_log_taylor hC τ).2, smul_zero]
  have hs : HasSubst (algebraMap (𝓞 F) H a • idealLog c) :=
    HasSubst.of_constantCoeff_zero' (by rw [constantCoeff_smul, idealLog_constantCoeff, smul_zero])
  let Q := (idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)
  have hm : (scalarSeries c a).map τ =
      (Q.map τ).subst ((algebraMap (𝓞 F) H a • idealLog c).map τ) := PowerSeries.map_subst hs Q
  rw [weber_taylor_comp (weber_exp_germ hC hρ τ).1 ha h0, weber_exp_taylor hC hρ τ,
    taylorSeries_const_smul _ hl, (weber_log_taylor hC τ).1, PowerSeries.map_comp,
    RingHom.comp_apply, M.action_map, hm, smul_eq_C_mul, map_mul, map_C,
    IsScalarTower.algebraMap_apply (𝓞 F) F H]

private theorem weber_eval_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    seriesEval (taylorSeries f 0) =ᶠ[𝓝 0] f := by
  obtain ⟨p, hp⟩ := hf
  filter_upwards [hasFPowerSeriesAt_iff.mp hp] with z hz
  simpa only [seriesEval, hp.coeff_taylorSeries, zero_add, smul_eq_mul, mul_comm (z ^ _)]
    using hz.tsum_eq

/-- In logarithm parameters the analytic product is the product of the rotated
inverse logarithms. In particular the evaluation in the statement converges. -/
private theorem weber_product_germ (M : IntegralModel c) {C ρ : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) :
    (fun z ↦ seriesEval ((torsionInvariant M).map (τ.comp (algebraMap (𝓞 H) H)))
      (archExp c ρ τ z)) =ᶠ[𝓝 0]
      (∏ u : Units.torsion F, fun z ↦ archExp c ρ τ
        (τ (algebraMap F H (((u : (𝓞 F)ˣ) : 𝓞 F) : F)) * z)) := by
  obtain ⟨he, he0, hi⟩ := weber_exp_germ hC hρ τ
  have hl := (archLog_differentiableOn c hC τ).analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)
  let A := fun u : Units.torsion F ↦ archExp c ρ τ ∘
    (τ (algebraMap F H (((u : (𝓞 F)ˣ) : 𝓞 F) : F)) • archLog c τ)
  have ha (u : Units.torsion F) (_ : u ∈ Finset.univ) : AnalyticAt ℂ (A u) 0 := by
    apply he.comp_of_eq
    · exact analyticAt_const.mul hl
    · rw [Pi.smul_apply, (weber_log_taylor hC τ).2, smul_zero]
  have h := weber_eval_taylor (Finset.analyticAt_prod _ ha)
  rw [taylorSeries_prod _ ha] at h
  simp only [A, weber_action_taylor M hC hρ τ] at h
  have ht : Tendsto (archExp c ρ τ) (𝓝 0) (𝓝 0) := by
    simpa only [he0] using he.continuousAt.tendsto
  filter_upwards [ht.eventually h, hi] with z hz hzi
  simp only [Function.comp_apply] at hzi
  simpa only [torsionInvariant, map_prod, Finset.prod_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, hzi] using hz

/-- Descending a rotation-invariant germ of order m through z ↦ z^m gives a
simple zero, hence a local coordinate. -/
private theorem weber_descend {m : ℕ} [NeZero m] {P : ℂ → ℂ} (ha : AnalyticAt ℂ P 0)
    (ho : analyticOrderAt P 0 = m)
    (hi : ∀ z : ℂ, ∀ ζ : rootsOfUnity m ℂ, P (ζ • z) = P z) :
    ∃ N ∈ 𝓝 (0 : ℂ), ∀ z ∈ N, ∀ w ∈ N, P z = P w ↔ z ^ m = w ^ m := by
  have hi' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ ζ : rootsOfUnity m ℂ, P (ζ • z) = P z :=
    .of_forall hi
  have hb := analyticAt_descendPow ha hi'
  have h := congrArg ENat.toNat ((analyticOrderAt_descendPow_mul ha hi').trans ho)
  rw [ENat.toNat_mul, ENat.toNat_natCast] at h
  have h1 : analyticOrderAt (descendPow m P) 0 = 1 := by
    have h' := (ENat.toNat_eq_iff (one_ne_zero : (1 : ℕ) ≠ 0)).mp
      (Nat.mul_right_cancel (Nat.pos_of_neZero m) (h.trans (one_mul m).symm))
    simpa only [Nat.cast_one] using h'
  have hz := (analyticOrderAt_ne_zero.mp (ne_of_eq_of_ne h1 one_ne_zero :
    analyticOrderAt (descendPow m P) 0 ≠ 0)).2
  have hd := hb.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp (by
    simpa only [hz, sub_zero] using h1)
  have ht : Tendsto (fun z : ℂ ↦ z ^ m) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (NeZero.ne m)] using (continuous_pow m).tendsto (0 : ℂ)
  obtain ⟨N, hN, hleft⟩ := (ht.eventually
    (hb.hasStrictDerivAt.eventually_left_inverse hd)).exists_mem
  refine ⟨N, hN, fun z hz' w hw ↦ ?_⟩
  rw [← descendPow_pow (hi z), ← descendPow_pow (hi w)]
  exact ⟨fun he ↦ (hleft z hz').symm.trans ((congrArg _ he).trans (hleft w hw)),
    congrArg _⟩

private theorem weber_rotations (σ : F →+* ℂ) (ζ : rootsOfUnity (Units.torsionOrder F) ℂ) :
    ∃ u : Units.torsion F, ∀ z : ℂ, ζ • z = σ (((u : (𝓞 F)ˣ) : 𝓞 F) : F) * z := by
  have hm : ζ.val ∈ (Units.torsion F).map (Units.complexEmbedding σ) := by
    rw [Units.map_complexEmbedding_torsion]
    exact ζ.property
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp hm
  refine ⟨⟨u, hu⟩, fun z ↦ ?_⟩
  exact congrArg (· * z) ((congrArg Units.val he.symm).trans (Units.complexEmbedding_apply σ u))

private theorem weber_product_separates (σ : F →+* ℂ) {E : ℂ → ℂ}
    (he : AnalyticAt ℂ E 0) (he0 : E 0 = 0) (hd : deriv E 0 ≠ 0) :
    ∃ N ∈ 𝓝 (0 : ℂ), ∀ z ∈ N, ∀ w ∈ N,
      ((∏ u : Units.torsion F, fun t ↦ E (σ (((u : (𝓞 F)ˣ) : 𝓞 F) : F) * t)) z =
       (∏ u : Units.torsion F, fun t ↦ E (σ (((u : (𝓞 F)ˣ) : 𝓞 F) : F) * t)) w ↔
       ∃ u : Units.torsion F, w = σ (((u : (𝓞 F)ˣ) : 𝓞 F) : F) * z) := by
  let s := fun u : Units.torsion F ↦ σ (((u : (𝓞 F)ˣ) : 𝓞 F) : F)
  let A := fun u : Units.torsion F ↦ E ∘ (fun z ↦ s u * z)
  let P := ∏ u, A u
  have ha (u : Units.torsion F) (_ : u ∈ Finset.univ) : AnalyticAt ℂ (A u) 0 :=
    he.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  have ho (u : Units.torsion F) : analyticOrderAt (A u) 0 = 1 := by
    have hn : s u ≠ 0 := (Units.complexEmbedding σ u.val).ne_zero
    have hd' : DifferentiableAt ℂ E (s u * 0) := by rw [mul_zero]; exact he.differentiableAt
    apply (ha u (Finset.mem_univ _)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp only [A, Function.comp_apply, mul_zero, he0]
    · have h := hd'.hasDerivAt.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_mul (s u))
      refine ne_of_eq_of_ne h.deriv ?_
      rw [mul_zero, mul_one]
      exact mul_ne_zero hd hn
  have hp : analyticOrderAt P 0 = Units.torsionOrder F := by
    rw [analyticOrderAt_prod ha]
    simp only [ho, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Units.torsionOrder, Nat.card_eq_fintype_card]
  have hinv (z : ℂ) (v : Units.torsion F) : P (s v * z) = P z := by
    simp only [P, Finset.prod_apply]
    apply Fintype.prod_equiv (Equiv.mulRight v)
    intro u
    have hmul : s (u * v) = s u * s v :=
      (map_mul (Units.complexEmbedding σ) u.val v.val |> congrArg Units.val)
    exact congrArg E ((mul_assoc _ _ _).symm.trans (congrArg (· * z) hmul.symm))
  obtain ⟨N, hN, hsep⟩ := weber_descend (Finset.analyticAt_prod _ ha) hp (by
    intro z ζ
    obtain ⟨v, hv⟩ := weber_rotations σ ζ
    rw [hv]
    exact hinv z v)
  refine ⟨N, hN, fun z hz w hw ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨ζ, hζ⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul
      (Units.torsionOrder_ne_zero F)).mp ((hsep z hz w hw).mp h)
    obtain ⟨u, hu⟩ := weber_rotations σ ζ
    exact ⟨u, hζ.symm.trans (hu z)⟩
  · rintro ⟨u, rfl⟩
    exact (hinv z u).symm

end AnalyticTorsion

/-- Paper: Complete Lemma III.3.2.1.18, p. 292, second assertion. Under the bound (III.3.2.1.2), at each complex
embedding `τ` the analytic germ of `W_C` separates the `C`-orbits near zero. In the logarithm
parameter `z` (with `T = e_τ(z)`), `C` acts by `z ↦ τ(u) z`. -/
theorem torsionInvariant_separates (M : IntegralModel c) {C ρ : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) :
    ∃ N ∈ 𝓝 (0 : ℂ), ∀ z ∈ N, ∀ w ∈ N,
      (seriesEval ((torsionInvariant M).map (τ.comp (algebraMap (𝓞 H) H))) (archExp c ρ τ z) =
          seriesEval ((torsionInvariant M).map (τ.comp (algebraMap (𝓞 H) H)))
            (archExp c ρ τ w) ↔
        ∃ u : Units.torsion F, w = τ (algebraMap F H (((u : (𝓞 F)ˣ) : 𝓞 F) : F)) * z) := by
  obtain ⟨he, he0, hi⟩ := weber_exp_germ hC hρ τ
  have hl := (archLog_differentiableOn c hC τ).analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)
  have hd : deriv (archExp c ρ τ) 0 ≠ 0 := by
    have hd' : DifferentiableAt ℂ (archLog c τ) (archExp c ρ τ 0) := by
      rw [he0]; exact hl.differentiableAt
    have h := hi.deriv_eq
    rw [deriv_comp _ hd' he.differentiableAt, deriv_id''] at h
    exact right_ne_zero_of_mul (ne_of_eq_of_ne h one_ne_zero)
  obtain ⟨N, hN, hs⟩ := weber_product_separates (τ.comp (algebraMap F H)) he he0 hd
  obtain ⟨V, hV, hv⟩ := (weber_product_germ M hC hρ τ).exists_mem
  refine ⟨N ∩ V, inter_mem hN hV, fun z hz w hw ↦ ?_⟩
  have hsep := hs z hz.1 w hw.1
  exact ⟨fun h ↦ hsep.mp ((hv hz.2).symm.trans (h.trans (hv hw.2))),
    fun h ↦ (hv hz.2).trans ((hsep.mpr h).trans (hv hw.2).symm)⟩

end TorsionInvariant

section BlockHelpers

open Metric

/-- A unit of a number field has nonzero image under any complex embedding. -/
private theorem unit_embedding_ne_zero {F : Type*} [Field F] [NumberField F] (σ : F →+* ℂ)
    (u : (𝓞 F)ˣ) : σ ((u : 𝓞 F) : F) ≠ 0 := by
  rw [map_ne_zero]
  exact fun h ↦ u.ne_zero (RingOfIntegers.coe_eq_zero_iff.mp h)

/-- If the unit rank is positive, every complex embedding sends some unit into the open unit
disk (Dirichlet: choose a unit small at all places but one other than the place of `σ`). -/
private theorem exists_unit_norm_lt_one {F : Type*} [Field F] [NumberField F]
    (hrank : 0 < Units.rank F) (σ : F →+* ℂ) :
    ∃ u : (𝓞 F)ˣ, ‖σ ((u : 𝓞 F) : F)‖ < 1 := by
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : InfinitePlace F, w₁ ≠ InfinitePlace.mk σ := by
    by_contra h
    push Not at h
    have : Fintype.card (InfinitePlace F) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    unfold Units.rank at hrank
    omega
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit F w₁
  refine ⟨u, ?_⟩
  have h := hu _ hw₁.symm
  rw [InfinitePlace.apply] at h
  exact (Real.log_neg_iff (norm_pos_iff.mpr (unit_embedding_ne_zero σ u))).mp h

/-- Contraction argument: a map continuous at `0` and invariant (inside a neighbourhood `N`) under
multiplication by a scalar `c` with `‖c‖ < 1` is constant near `0`. -/
private theorem eventually_eq_of_contract {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace Y] [T2Space Y] {N : Set E} (hN : N ∈ 𝓝 0) {f : E → Y}
    (hf : ContinuousAt f 0) {c : ℂ} (hc : ‖c‖ < 1)
    (hinv : ∀ z ∈ N, c • z ∈ N → f (c • z) = f z) : ∀ᶠ z in 𝓝 (0 : E), f z = f 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with z hz
  have hmem : ∀ n : ℕ, c ^ n • z ∈ Metric.ball (0 : E) ε := fun n ↦ by
    rw [mem_ball_zero_iff, norm_smul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hc.le)) (mem_ball_zero_iff.mp hz)
  have hiter : ∀ n : ℕ, f (c ^ n • z) = f z := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact (hinv _ (hball (hmem n))
        (by rw [← mul_smul, ← pow_succ']; exact hball (hmem _))).trans ih
  have hlim : Tendsto (fun n : ℕ ↦ c ^ n • z) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul_const z
    rwa [zero_smul] at this
  have h2 : Tendsto (fun n : ℕ ↦ f (c ^ n • z)) atTop (𝓝 (f 0)) := hf.tendsto.comp hlim
  simp only [hiter] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-- Every complex embedding of `F` extends to `H`, so the blocks are nonempty. -/
private theorem nonempty_extension {F H : Type*} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (σ : F →+* ℂ) : Nonempty (ComplexEmbedding.Extension H σ) := by
  let _ : Algebra F ℂ := σ.toAlgebra
  have : Algebra.IsAlgebraic F H := Algebra.IsAlgebraic.of_finite F H
  let φ : H →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨⟨φ.toRingHom, ComplexEmbedding.liesOver_iff.mpr (RingHom.ext fun x ↦ φ.commutes x)⟩⟩

/-- A function continuous at `x` and vanishing on a punctured neighbourhood of `x` vanishes at
`x`. -/
private theorem eq_zero_of_eventually_punctured {G : ℂ → ℂ} {x : ℂ} (hG : ContinuousAt G x)
    (h : ∀ᶠ t in 𝓝[≠] x, G t = 0) : G x = 0 :=
  tendsto_nhds_unique (hG.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ ht ↦ ht.symm))

/-- One-variable core of Proposition 11.18: if `a, b` are analytic on a disk of radius `R > 1`,
`b 1 ≠ 0`, and `a(ct) b(t) = b(ct) a(t)` near `0` for a scalar `0 < |c| < 1`, then `a / b` is
constant on the disk (compare orders at `0`, then apply the contraction argument to the unit
parts and the identity theorem). -/
private theorem one_var_ratio_const {a b : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (ha : AnalyticOnNhd ℂ a (ball 0 R)) (hb : AnalyticOnNhd ℂ b (ball 0 R)) (hb1 : b 1 ≠ 0)
    {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1)
    (hinv : ∀ᶠ t in 𝓝 (0 : ℂ), a (c * t) * b t = b (c * t) * a t) :
    ∀ t ∈ ball (0 : ℂ) R, a t * b 1 = b t * a 1 := by
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (by linarith)
  have h1R : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have hconn : IsPreconnected (ball (0 : ℂ) R) := (convex_ball _ _).isPreconnected
  -- `b` is not identically zero near `0`
  have hbnz : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), b t = 0 := fun h ↦
    hb1 (hb.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn h0R h h1R)
  by_cases haz : ∀ᶠ t in 𝓝 (0 : ℂ), a t = 0
  · have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn h0R haz
    intro t ht
    rw [this ht, this h1R]; simp
  obtain ⟨p, β, hβ, hβ0, hbe⟩ := ((hb 0 h0R).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hbnz
  obtain ⟨q, α, hα, hα0, hae⟩ := ((ha 0 h0R).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr haz
  simp only [sub_zero, smul_eq_mul] at hbe hae
  have hcT : Tendsto (fun t : ℂ ↦ c * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul c).tendsto (0 : ℂ)
  have hbe' := hcT.eventually hbe
  have hae' := hcT.eventually hae
  -- the identity for `α, β` on a punctured neighbourhood
  have hpunct : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      c ^ q * α (c * t) * β t - c ^ p * β (c * t) * α t = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hinv.and (hbe.and (hae.and (hbe'.and hae')))),
      self_mem_nhdsWithin] with t ⟨h, hb', ha', hbc, hac⟩ ht
    rw [hb', ha', hbc, hac] at h
    have htpq : t ^ (p + q) ≠ 0 := pow_ne_zero _ ht
    apply mul_left_cancel₀ htpq
    rw [mul_zero, mul_sub]
    rw [sub_eq_zero]
    calc t ^ (p + q) * (c ^ q * α (c * t) * β t)
        = (c * t) ^ q * α (c * t) * (t ^ p * β t) := by ring
      _ = (c * t) ^ p * β (c * t) * (t ^ q * α t) := h
      _ = t ^ (p + q) * (c ^ p * β (c * t) * α t) := by ring
  have hcontα : ContinuousAt (fun t ↦ α (c * t)) 0 :=
    (hα.continuousAt.comp_of_eq (continuous_const_mul c).continuousAt (by simp))
  have hcontβ : ContinuousAt (fun t ↦ β (c * t)) 0 :=
    (hβ.continuousAt.comp_of_eq (continuous_const_mul c).continuousAt (by simp))
  have hat0 := eq_zero_of_eventually_punctured
    (G := fun t ↦ c ^ q * α (c * t) * β t - c ^ p * β (c * t) * α t)
    (((continuousAt_const.mul hcontα).mul hβ.continuousAt).sub
      ((continuousAt_const.mul hcontβ).mul hα.continuousAt)) hpunct
  simp only [mul_zero] at hat0
  have hpq : q = p := by
    have : c ^ q = c ^ p := by
      have h' : (c ^ q - c ^ p) * (α 0 * β 0) = 0 := by linear_combination hat0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (mul_ne_zero hα0 hβ0))
    have hn := congrArg norm this
    rw [norm_pow, norm_pow] at hn
    exact pow_right_injective₀ (norm_pos_iff.mpr hc0) hc.ne hn
  subst hpq
  -- the quotient `α / β` is invariant, hence constant near `0`
  have hβev : ∀ᶠ t in 𝓝 (0 : ℂ), β t ≠ 0 := hβ.continuousAt.eventually_ne hβ0
  have hhinv : ∀ᶠ t in 𝓝 (0 : ℂ), α (c * t) / β (c * t) = α t / β t := by
    have hcl : ∀ᶠ t in 𝓝 (0 : ℂ), c ^ q * α (c * t) * β t - c ^ q * β (c * t) * α t = 0 := by
      have := hpunct
      rw [eventually_nhdsWithin_iff] at this
      filter_upwards [this] with t ht
      by_cases h0 : t = 0
      · subst h0; rw [mul_zero]; ring
      · exact ht h0
    filter_upwards [hcl, hβev, hcT.eventually hβev] with t ht hβt hβct
    rw [div_eq_div_iff hβct hβt]
    have := ht
    rw [mul_assoc, mul_assoc, ← mul_sub, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd (pow_eq_zero_iff'.mp h).1 hc0
    · linear_combination h
  have hconst := eventually_eq_of_contract (f := fun t ↦ α t / β t) hhinv
    (hα.continuousAt.div hβ.continuousAt hβ0) hc (fun t ht _ ↦ by simpa [smul_eq_mul] using ht)
  set k := α 0 / β 0
  have hak : ∀ᶠ t in 𝓝 (0 : ℂ), a t = k * b t := by
    filter_upwards [hconst, hβev, hae, hbe] with t ht hβt hat hbt
    rw [hat, hbt]
    have : α t = k * β t := by
      rw [← ht, div_mul_cancel₀ _ hβt]
    rw [this]; ring
  have hglob := (ha.sub (hb.const_smul (c := k))).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconn h0R (hak.mono fun t ht ↦ by simp [ht])
  have hfin : ∀ t ∈ ball (0 : ℂ) R, a t = k * b t := fun t ht ↦ by
    have := hglob ht; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  intro t ht
  rw [hfin t ht, hfin 1 h1R]; ring

/-- The image of the unit group under a complex embedding is countable. -/
private theorem countable_range_units {F : Type*} [Field F] [NumberField F] (σ : F →+* ℂ) :
    (Set.range fun u : (𝓞 F)ˣ ↦ σ ((u : 𝓞 F) : F)).Countable := by
  have : Countable F := (Module.finBasis ℚ F).equivFun.toEquiv.injective.countable
  have : Countable (𝓞 F)ˣ := Function.Injective.countable
    (f := fun u : (𝓞 F)ˣ ↦ ((u : 𝓞 F) : F)) fun u v h ↦ Units.ext (RingOfIntegers.ext h)
  exact Set.countable_range _

section MonomialHelpers

open MvPolynomial

/-- Evaluation of a monic monomial is multiplicative in the exponent. -/
private theorem eval_monomial_add_one {ι : Type*} (z : ι → ℂ) (a b : ι →₀ ℕ) :
    eval z (monomial (a + b) (1 : ℂ)) = eval z (monomial a 1) * eval z (monomial b 1) := by
  rw [← map_mul, monomial_mul_monomial, one_mul]

/-- Evaluation of the monic monomial `X_i^n`. -/
private theorem eval_monomial_single_one {ι : Type*} (z : ι → ℂ) (i : ι) (n : ℕ) :
    eval z (monomial (Finsupp.single i n) (1 : ℂ)) = z i ^ n := by
  rw [eval_monomial, one_mul]
  exact Finsupp.prod_single_index (h := fun k e ↦ z k ^ e) (pow_zero (z i))

/-- If all monic monomials of degree `m ≥ 1` agree at `z` and `w`, then `w = ζ z` for an
`m`-th root of unity `ζ` (compare `X_i^m` and `X_i^{m-1} X_j` at a coordinate with `z_i ≠ 0`). -/
private theorem eq_smul_of_monomials {ι : Type*} {m : ℕ} (hm : 0 < m) {z w : ι → ℂ}
    (h : ∀ α : ι →₀ ℕ, α.degree = m → eval z (monomial α (1 : ℂ)) = eval w (monomial α 1)) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ w = ζ • z := by
  have hsingle : ∀ i, z i ^ m = w i ^ m := fun i ↦ by
    have := h (Finsupp.single i m) (Finsupp.degree_single i m)
    rwa [eval_monomial_single_one, eval_monomial_single_one] at this
  by_cases hz : z = 0
  · refine ⟨1, one_pow _, funext fun i ↦ ?_⟩
    have := hsingle i
    rw [hz, Pi.zero_apply, zero_pow hm.ne', eq_comm, pow_eq_zero_iff hm.ne'] at this
    rw [this, hz, smul_zero, Pi.zero_apply]
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz (funext hc)
  set ζ := w i / z i with hζdef
  have hζm : ζ ^ m = 1 := by rw [div_pow, ← hsingle i, div_self (pow_ne_zero _ hi)]
  have hwi : w i = ζ * z i := by rw [hζdef, div_mul_cancel₀ _ hi]
  refine ⟨ζ, hζm, funext fun j ↦ ?_⟩
  have hij := h (Finsupp.single i (m - 1) + Finsupp.single j 1) (by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega)
  rw [eval_monomial_add_one, eval_monomial_add_one, eval_monomial_single_one,
    eval_monomial_single_one, eval_monomial_single_one, eval_monomial_single_one, pow_one,
    pow_one, hwi, mul_pow] at hij
  have hsucc : ζ * ζ ^ (m - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hm, hζm]
  have : z i ^ (m - 1) * (ζ * z j) = z i ^ (m - 1) * w j := by
    calc z i ^ (m - 1) * (ζ * z j) = ζ * (z i ^ (m - 1) * z j) := by ring
      _ = ζ * (ζ ^ (m - 1) * z i ^ (m - 1) * w j) := by rw [hij]
      _ = (ζ * ζ ^ (m - 1)) * (z i ^ (m - 1) * w j) := by ring
      _ = z i ^ (m - 1) * w j := by rw [hsucc, one_mul]
  rw [Pi.smul_apply, smul_eq_mul]
  exact (mul_left_cancel₀ (pow_ne_zero _ hi) this).symm

/-- A complex embedding sends a root of unity of `F` to a `|μ(F)|`-th root of unity. -/
private theorem embedding_torsion_pow {F : Type*} [Field F] [NumberField F] (σ : F →+* ℂ)
    {u : (𝓞 F)ˣ} (hu : u ∈ Units.torsion F) :
    σ ((u : 𝓞 F) : F) ^ Units.torsionOrder F = 1 := by
  have := congrArg (fun v : (𝓞 F)ˣ ↦ σ ((v : 𝓞 F) : F)) (Units.pow_torsionOrder_eq_one F hu)
  simpa using this

/-- Every `|μ(F)|`-th root of unity in `ℂ` is the image of a root of unity of `F` under any
complex embedding. -/
private theorem exists_torsion_of_pow_eq_one {F : Type*} [Field F] [NumberField F] (σ : F →+* ℂ)
    {ζ : ℂ} (hζ : ζ ^ Units.torsionOrder F = 1) :
    ∃ u ∈ Units.torsion F, σ ((u : 𝓞 F) : F) = ζ := by
  have hne : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (Units.torsionOrder_pos F).ne'] at hζ
    exact zero_ne_one hζ
  have hmem : Units.mk0 ζ hne ∈ rootsOfUnity (Units.torsionOrder F) ℂ := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using hζ)
  rw [← Units.map_complexEmbedding_torsion F σ] at hmem
  obtain ⟨u, hu, hu'⟩ := Subgroup.mem_map.mp hmem
  exact ⟨u, hu, congrArg Units.val hu'⟩

/-- Scaling all variables by `c` multiplies a monomial by `c^{deg}`. -/
private theorem aeval_smul_X_monomial {ι : Type*} (c : ℂ) (α : ι →₀ ℕ) (a : ℂ) :
    aeval (fun i ↦ c • (X i : MvPolynomial ι ℂ)) (monomial α a) =
      c ^ α.degree • monomial α a := by
  have h := (isHomogeneous_monomial a (rfl : α.degree = α.degree)).aeval_smul c
    (X : ι → MvPolynomial ι ℂ)
  rwa [aeval_X_left_apply] at h

/-- Scaling all variables by `c` multiplies the coefficient of `X^α` by `c^{|α|}`. -/
private theorem coeff_aeval_smul_X {ι : Type*} (c : ℂ) (q : MvPolynomial ι ℂ) (α : ι →₀ ℕ) :
    (aeval (fun i ↦ c • (X i : MvPolynomial ι ℂ)) q).coeff α = c ^ α.degree * q.coeff α := by
  induction q using MvPolynomial.induction_on' with
  | monomial β a =>
    classical
    rw [aeval_smul_X_monomial]
    by_cases h : β = α
    · subst h; simp
    · simp [coeff_monomial, h]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

/-- A multi-index of degree at least `m` dominates one of degree exactly `m`. -/
private theorem exists_le_degree_eq {ι : Type*} (m : ℕ) {α : ι →₀ ℕ} (h : m ≤ α.degree) :
    ∃ β ≤ α, β.degree = m := by
  classical
  induction m with
  | zero => exact ⟨0, zero_le, map_zero _⟩
  | succ m ih =>
    obtain ⟨β, hβ, hβm⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
      by_contra hc
      push Not at hc
      have : β = α := le_antisymm hβ (fun i ↦ hc i)
      rw [this] at hβm
      omega
    refine ⟨β + Finsupp.single i 1, fun j ↦ ?_, by rw [map_add, Finsupp.degree_single, hβm]⟩
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · exact (Nat.add_zero _).symm ▸ hβ j

/-- A monic monomial of degree `m k` is a product of `k` monic monomials of degree `m`. -/
private theorem monomial_mem_adjoin {ι : Type*} {m : ℕ} (k : ℕ) :
    ∀ α : ι →₀ ℕ, α.degree = m * k →
      monomial α (1 : ℂ) ∈ Algebra.adjoin ℂ
        {q | ∃ β : ι →₀ ℕ, β.degree = m ∧ q = monomial β 1} := by
  induction k with
  | zero =>
    intro α hα
    rw [mul_zero, Finsupp.degree_eq_zero_iff] at hα
    rw [hα, ← C_apply, C_1]
    exact Subalgebra.one_mem _
  | succ k ih =>
    intro α hα
    obtain ⟨β, hβ, hβm⟩ := exists_le_degree_eq m (α := α)
      (by rw [hα]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hsplit : α = β + (α - β) := (add_tsub_cancel_of_le hβ).symm
    have hdeg : (α - β).degree = m * k := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, hβm, hα, Nat.mul_succ] at this
      omega
    rw [hsplit, ← mul_one (1 : ℂ), ← monomial_mul_monomial, mul_one]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨β, hβm, rfl⟩) (ih _ hdeg)

/-- Identity theorem: a germ analytic on a ball and frequently nonzero at its centre is nonzero
somewhere in every nonempty open subset of the ball. -/
private theorem exists_ne_zero_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {r : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 r)) (hfreq : ∃ᶠ z in 𝓝 (0 : E), g z ≠ 0)
    (hr : 0 < r) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ ball 0 r) :
    ∃ z ∈ U, g z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z1, hz1⟩ := hne
  have hzero := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (hsub hz1)
    (Filter.mem_of_superset (hU.mem_nhds hz1) fun z hz ↦ hcon z hz)
  exact hfreq (Filter.mem_of_superset (ball_mem_nhds 0 hr) fun z hz ↦ not_not.mpr (hzero hz))

/-- A nonzero polynomial does not vanish identically on a nonempty open set (it would vanish on
a box with infinite sides). -/
private theorem exists_eval_ne_zero_of_isOpen {ι : Type*} [Fintype ι] {Q : MvPolynomial ι ℂ}
    (hQ : Q ≠ 0)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ z ∈ U, eval z Q ≠ 0 := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  by_contra hcon
  push Not at hcon
  apply hQ
  refine funext_set (fun i ↦ ball (z i) δ) (fun i ↦ infinite_of_mem_nhds (z i)
    (ball_mem_nhds _ hδ)) fun x hx ↦ ?_
  rw [map_zero]
  refine hcon x (hball ?_)
  rw [ball_pi z hδ]
  exact hx

/-- The nonvanishing locus of a nonzero polynomial is dense in every open set. -/
private theorem closure_ne_zero {ι : Type*} [Fintype ι] {Q : MvPolynomial ι ℂ} (hQ : Q ≠ 0)
    {W : Set (ι → ℂ)} (hW : IsOpen W) : W ⊆ closure (W ∩ {z | eval z Q ≠ 0}) := by
  intro z hz
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨y, ⟨hyU, hyW⟩, hy⟩ := exists_eval_ne_zero_of_isOpen hQ
    (isOpen_interior.inter hW) ⟨z, mem_interior_iff_mem_nhds.mpr hU, hz⟩
  exact ⟨y, interior_subset hyU, hyW, hy⟩

/-- The diagonal of a continuous `n`-multilinear form on `ι → ℂ` is a homogeneous polynomial of
degree `n`. -/
private theorem exists_homogeneous_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ ι → ℂ) ℂ) :
    ∃ P : MvPolynomial ι ℂ, P.IsHomogeneous n ∧ ∀ z, eval z P = q (fun _ ↦ z) := by
  refine ⟨∑ r : Fin n → ι, C (q fun j ↦ Pi.single (r j) 1) * ∏ j, X (r j), ?_, fun z ↦ ?_⟩
  · apply IsHomogeneous.sum
    intro r _
    have := (isHomogeneous_C ι (q fun j ↦ Pi.single (r j) 1)).mul
      (IsHomogeneous.prod Finset.univ (fun j ↦ (X (r j) : MvPolynomial ι ℂ)) (fun _ ↦ 1)
        fun j _ ↦ isHomogeneous_X ℂ (r j))
    simpa using this
  · have hz : (fun _ : Fin n ↦ z) = fun _ ↦ ∑ i, z i • (Pi.single i 1 : ι → ℂ) := by
      funext _
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hz, q.map_sum]
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [q.map_smul_univ (fun j ↦ z (r j)) (fun j ↦ Pi.single (r j) 1), smul_eq_mul, mul_comm]

/-- Proposition 11.18, converse direction: a germ which is a ratio of homogeneous polynomials of
the same degree is invariant under every nonzero scalar (multiply the defect by `Q(cz) Q(z)` and
use density of `Q ≠ 0`). -/
private theorem invariant_of_homogeneous {ι : Type*} [Fintype ι] (f : MeromorphicQuotient (ι → ℂ))
    {c : ℂ} (hc : c ≠ 0) {k : ℕ} {P Q : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous k) (hQ0 : Q ≠ 0)
    (h : ∀ᶠ z in 𝓝 (0 : ι → ℂ), f.num z * eval z Q = f.den z * eval z P) :
    ∀ᶠ z in 𝓝 (0 : ι → ℂ), f.num (c • z) * f.den z = f.den (c • z) * f.num z := by
  have hcT : Tendsto (fun z : ι → ℂ ↦ c • z) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const_smul c).tendsto (0 : ι → ℂ))
  have hcont : ∀ᶠ z in 𝓝 (0 : ι → ℂ), ContinuousAt f.num z ∧ ContinuousAt f.den z :=
    (f.num_analyticAt.eventually_analyticAt.and f.den_analyticAt.eventually_analyticAt).mono
      fun z hz ↦ ⟨hz.1.continuousAt, hz.2.continuousAt⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.and (hcT.eventually h) |>.and (hcont.and (hcT.eventually hcont)))
  filter_upwards [ball_mem_nhds (0 : ι → ℂ) hε] with z hz
  refine Set.EqOn.of_subset_closure (f := fun z ↦ f.num (c • z) * f.den z)
    (g := fun z ↦ f.den (c • z) * f.num z) (s := ball 0 ε ∩ {z | eval z Q ≠ 0})
    (t := ball 0 ε) ?_ ?_ ?_ Set.inter_subset_left (closure_ne_zero hQ0 isOpen_ball) hz
  · rintro y ⟨hy, hyQ⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := hball y hy
    simp only at h1 h2 ⊢
    have h3 : eval (c • y) Q = c ^ k * eval y Q := hQ.eval_smul c y
    have h4 : eval (c • y) P = c ^ k * eval y P := hP.eval_smul c y
    have hcQ : eval (c • y) Q * eval y Q ≠ 0 := by
      rw [h3]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) hyQ) hyQ
    apply mul_right_cancel₀ hcQ
    linear_combination (f.den y * eval y Q) * h2 - (f.den (c • y) * eval (c • y) Q) * h1 +
      (f.den y * f.den (c • y) * eval y Q) * h4 - (f.den y * f.den (c • y) * eval y P) * h3
  · intro y hy
    obtain ⟨-, ⟨-, hd⟩, ⟨hcn, -⟩⟩ := hball y hy
    exact ((hcn.comp_of_eq (continuous_const_smul c).continuousAt rfl).mul hd).continuousWithinAt
  · intro y hy
    obtain ⟨-, ⟨hn, -⟩, ⟨-, hcd⟩⟩ := hball y hy
    exact ((hcd.comp_of_eq (continuous_const_smul c).continuousAt rfl).mul hn).continuousWithinAt



end MonomialHelpers

end BlockHelpers

section Blocks

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable (σ : F →+* ℂ)

local notation "Ext" => ComplexEmbedding.Extension H σ

/-- Paper: Complete Lemma III.3.2.1.19, p. 292. In the logarithm parameters of a block, the monomials of degree
`m = |μ(F)|` separate the orbits of `C = μ(F)`: all of them agree at `z` and `w` exactly when
`w = σ(u) z` for some `u ∈ C`. -/
theorem monomials_separate_torsion (z w : Ext → ℂ) :
    (∀ α : Ext →₀ ℕ, α.degree = Units.torsionOrder F →
        MvPolynomial.eval z (MvPolynomial.monomial α (1 : ℂ)) =
          MvPolynomial.eval w (MvPolynomial.monomial α (1 : ℂ))) ↔
      ∃ u ∈ Units.torsion F, w = blockUnitAct F H σ u z := by
  constructor
  · intro h
    obtain ⟨ζ, hζ, rfl⟩ := eq_smul_of_monomials (Units.torsionOrder_pos F) h
    obtain ⟨u, hu, rfl⟩ := exists_torsion_of_pow_eq_one σ hζ
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩ α hα
    rw [blockUnitAct, (MvPolynomial.isHomogeneous_monomial (1 : ℂ) hα).eval_smul,
      embedding_torsion_pow σ hu, one_mul]

/-- Paper: Complete Proof of Lemma III.3.2.1.19, p. 292. The degree-`m` monomials generate the ring of polynomial
invariants of `C` acting on the block by the scalars `σ(u)`. -/
theorem polynomial_invariants_torsion (p : MvPolynomial Ext ℂ) :
    (∀ u ∈ Units.torsion F,
        MvPolynomial.aeval (fun i : Ext ↦ σ ((u : 𝓞 F) : F) • MvPolynomial.X i) p = p) ↔
      p ∈ Algebra.adjoin ℂ
        {q | ∃ α : Ext →₀ ℕ, α.degree = Units.torsionOrder F ∧ q = MvPolynomial.monomial α 1} := by
  constructor
  · intro h
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (Units.torsionOrder F) :=
      ⟨_, Complex.isPrimitiveRoot_exp _ (Units.torsionOrder_pos F).ne'⟩
    obtain ⟨u, hu, hσu⟩ := exists_torsion_of_pow_eq_one σ hζ.pow_eq_one
    have hinv := h u hu
    rw [hσu] at hinv
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun α hα ↦ ?_
    have hc := congrArg (fun q : MvPolynomial Ext ℂ ↦ q.coeff α) hinv
    simp only [coeff_aeval_smul_X] at hc
    have hpow : ζ ^ α.degree = 1 :=
      mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hα) (hc.trans (one_mul _).symm)
    obtain ⟨k, hk⟩ := (hζ.pow_eq_one_iff_dvd _).mp hpow
    rw [show MvPolynomial.monomial α (p.coeff α) = p.coeff α • MvPolynomial.monomial α (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact Subalgebra.smul_mem _ (monomial_mem_adjoin k α hk) _
  · intro hp u hu
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      rw [aeval_smul_X_monomial, hα, embedding_torsion_pow σ hu, one_smul]
    | algebraMap r => exact AlgHom.commutes _ r
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- Paper: Complete Lemma III.3.2.1.19, p. 292, last assertion. For a nontrivial action of `C` on a block of
positive dimension, the projection `z ↦ (z^α)_{|α| = m}` cannot respect a local group law on the
quotient: no binary operation `⋆` on the target satisfies `π(z + w) = π(z) ⋆ π(w)` for all
`z, w` near zero. (Any local group law is in particular such an operation.) -/
theorem monomialProjection_not_hom
    (hpos : 0 < Fintype.card Ext)
    (hnt : ∃ u ∈ Units.torsion F, σ ((u : 𝓞 F) : F) ≠ 1) :
    ¬ ∃ op : ({α : Ext →₀ ℕ // α.degree = Units.torsionOrder F} → ℂ) →
        ({α : Ext →₀ ℕ // α.degree = Units.torsionOrder F} → ℂ) →
        ({α : Ext →₀ ℕ // α.degree = Units.torsionOrder F} → ℂ),
      ∀ᶠ p in 𝓝 ((0 : Ext → ℂ), (0 : Ext → ℂ)),
        (fun α : {α : Ext →₀ ℕ // α.degree = Units.torsionOrder F} ↦
            MvPolynomial.eval (p.1 + p.2) (MvPolynomial.monomial α.1 (1 : ℂ))) =
          op (fun α ↦ MvPolynomial.eval p.1 (MvPolynomial.monomial α.1 (1 : ℂ)))
            (fun α ↦ MvPolynomial.eval p.2 (MvPolynomial.monomial α.1 (1 : ℂ))) := by
  rintro ⟨op, hop⟩
  obtain ⟨u, hu, hζ1⟩ := hnt
  set ζ := σ ((u : 𝓞 F) : F)
  have : Nonempty Ext := Fintype.card_pos_iff.mp hpos
  have h1 : Tendsto (fun z : Ext → ℂ ↦ (z, -z)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_neg).tendsto' 0 (0, 0) (by simp)
  have h2 : Tendsto (fun z : Ext → ℂ ↦ (ζ • z, -z)) (𝓝 0) (𝓝 (0, 0)) :=
    ((continuous_const_smul ζ).prodMk continuous_neg).tendsto' 0 (0, 0) (by simp)
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := {(0 : Ext → ℂ)}ᶜ)
      ((h1.eventually hop).and (h2.eventually hop))).and self_mem_nhdsWithin).exists
  simp only at hz1 hz2
  have hπ : (fun α : {α : Ext →₀ ℕ // α.degree = Units.torsionOrder F} ↦
      MvPolynomial.eval (ζ • z) (MvPolynomial.monomial α.1 (1 : ℂ))) =
      fun α ↦ MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ)) :=
    funext fun α ↦ ((monomials_separate_torsion σ z (ζ • z)).mpr ⟨u, hu, rfl⟩ α.1 α.2).symm
  rw [hπ, ← hz1, add_neg_cancel] at hz2
  obtain ⟨ξ, -, hξ⟩ := eq_smul_of_monomials (Units.torsionOrder_pos F)
    (z := 0) (w := ζ • z + -z) fun α hα ↦ (congrFun hz2 ⟨α, hα⟩).symm
  rw [smul_zero, ← sub_eq_add_neg, show ζ • z - z = (ζ - 1) • z by rw [sub_smul, one_smul],
    smul_eq_zero] at hξ
  exact hξ.elim (fun h ↦ hζ1 (sub_eq_zero.mp h)) (fun h ↦ hz0 h)

/-- Paper: Complete Proposition III.3.2.1.20, p. 293, first assertion. If `A^×` has positive rank, every
holomorphic germ at the identity of a block which is invariant under the units is constant. -/
theorem invariant_analyticAt_eventually_const (hrank : 0 < Units.rank F) {f : (Ext → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (hinv : ∀ u : (𝓞 F)ˣ, ∀ᶠ z in 𝓝 (0 : Ext → ℂ), f (blockUnitAct F H σ u z) = f z) :
    ∀ᶠ z in 𝓝 (0 : Ext → ℂ), f z = f 0 := by
  obtain ⟨u, hu⟩ := exists_unit_norm_lt_one hrank σ
  exact eventually_eq_of_contract (hinv u) hf.continuousAt hu fun z hz _ ↦ hz

/-- Paper: Complete Proposition III.3.2.1.20, p. 293, second assertion. If `A^×` has positive rank, a meromorphic
germ on a block is invariant under the units exactly when, as a germ, it is a ratio `P_k / Q_k`
of homogeneous polynomials of the same degree `k` in the logarithm parameters, `Q_k ≠ 0`. -/
theorem invariant_meromorphic_iff_homogeneous (hrank : 0 < Units.rank F)
    (f : MeromorphicQuotient (Ext → ℂ)) :
    f.IsInvariant (blockUnitAct F H σ) ↔
      ∃ (k : ℕ) (P Q : MvPolynomial Ext ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧ Q ≠ 0 ∧
        ∀ᶠ z in 𝓝 (0 : Ext → ℂ), f.num z * MvPolynomial.eval z Q = f.den z * MvPolynomial.eval z P := by
  constructor
  · intro hinv
    classical
    obtain ⟨u₀, hu₀⟩ := exists_unit_norm_lt_one hrank σ
    set c := σ ((u₀ : 𝓞 F) : F) with hcdef
    have hc0 : c ≠ 0 := unit_embedding_ne_zero σ u₀
    obtain ⟨pa, ra, hpa⟩ := f.num_analyticAt
    obtain ⟨pb, rb, hpb⟩ := f.den_analyticAt
    have hev : ∀ᶠ z in 𝓝 (0 : Ext → ℂ), z ∈ Metric.eball (0 : Ext → ℂ) ra ∧
        z ∈ Metric.eball (0 : Ext → ℂ) rb ∧ f.num (c • z) * f.den z = f.den (c • z) * f.num z :=
      Filter.Eventually.and (Metric.eball_mem_nhds 0 hpa.r_pos)
        (Filter.Eventually.and (Metric.eball_mem_nhds 0 hpb.r_pos) (hinv u₀))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hannum : AnalyticOnNhd ℂ f.num (Metric.ball 0 r) := fun z hz ↦
      hpa.analyticAt_of_mem (hball z hz).1
    have handen : AnalyticOnNhd ℂ f.den (Metric.ball 0 r) := fun z hz ↦
      hpb.analyticAt_of_mem (hball z hz).2.1
    have hr2 : Metric.ball (0 : Ext → ℂ) (r / 2) ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball (by linarith)
    -- coefficient identity at points with nonzero denominator
    have hcoef : ∀ z ∈ Metric.ball (0 : Ext → ℂ) (r / 2), f.den z ≠ 0 → ∀ n,
        f.den z * pa n (fun _ ↦ z) = f.num z * pb n (fun _ ↦ z) := by
      intro z hz hdz n
      have hzr : ‖z‖ < r / 2 := mem_ball_zero_iff.mp hz
      let u : ℂ →L[ℂ] (Ext → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight z
      have hu : ∀ t : ℂ, u t = t • z := fun t ↦ rfl
      have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 2, u t ∈ Metric.ball (0 : Ext → ℂ) r := fun t ht ↦ by
        rw [hu, mem_ball_zero_iff, norm_smul]
        rw [mem_ball_zero_iff] at ht
        nlinarith [norm_nonneg t, norm_nonneg z]
      have hA : HasFPowerSeriesAt (f.num ∘ u) (pa.compContinuousLinearMap u) 0 :=
        HasFPowerSeriesAt.compContinuousLinearMap (by rw [map_zero]; exact hpa.hasFPowerSeriesAt)
      have hB : HasFPowerSeriesAt (f.den ∘ u) (pb.compContinuousLinearMap u) 0 :=
        HasFPowerSeriesAt.compContinuousLinearMap (by rw [map_zero]; exact hpb.hasFPowerSeriesAt)
      have hrat := one_var_ratio_const (a := f.num ∘ u) (b := f.den ∘ u) (R := 2) (by norm_num)
        (fun t ht ↦ (hannum _ (hmem t ht)).comp (u.analyticAt t))
        (fun t ht ↦ (handen _ (hmem t ht)).comp (u.analyticAt t))
        (by simpa [hu] using hdz) hc0 hu₀
        (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) (ε := 2) (by norm_num)) fun t ht ↦ by
          have := (hball _ (hmem t ht)).2.2
          simp only [Set.mem_ofPred_eq, Function.comp_apply, hu, mul_smul]
          exact this)
      have heq := (hA.const_smul (c := f.den z)).eq_formalMultilinearSeries_of_eventually
        (hB.const_smul (c := f.num z))
        (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) (ε := 2) (by norm_num)) fun t ht ↦ by
          have := hrat t ht
          simp only [Function.comp_apply, hu, one_smul] at this
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, Function.comp_apply, hu, smul_eq_mul]
          linear_combination this)
      have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) heq
      simp only [FormalMultilinearSeries.smul_apply, smul_apply,
        FormalMultilinearSeries.compContinuousLinearMap_apply, smul_eq_mul] at this
      have hu1 : (⇑u ∘ fun _ : Fin n ↦ (1 : ℂ)) = fun _ ↦ z := by
        funext j
        simp only [Function.comp_apply, hu, one_smul]
      rwa [hu1] at this
    have hcoef' : ∀ n, ∀ z ∈ Metric.ball (0 : Ext → ℂ) (r / 2),
        f.den z * pa n (fun _ ↦ z) = f.num z * pb n (fun _ ↦ z) := by
      intro n
      refine Set.EqOn.of_subset_closure (f := fun z ↦ f.den z * pa n (fun _ ↦ z))
        (g := fun z ↦ f.num z * pb n (fun _ ↦ z)) (s := Metric.ball 0 (r / 2) ∩ {z | f.den z ≠ 0})
        (fun z hz ↦ hcoef z hz.1 hz.2 n) ?_ ?_ Set.inter_subset_left ?_
      · exact (handen.continuousOn.mono hr2).mul
          ((pa n).cont.comp (continuous_pi fun _ ↦ continuous_id)).continuousOn
      · exact (hannum.continuousOn.mono hr2).mul
          ((pb n).cont.comp (continuous_pi fun _ ↦ continuous_id)).continuousOn
      · intro z hz
        rw [mem_closure_iff_nhds]
        intro U hU
        obtain ⟨y, ⟨hyU, hyB⟩, hy⟩ := exists_ne_zero_of_isOpen handen f.den_frequently_ne hr
          (isOpen_interior.inter Metric.isOpen_ball) ⟨z, mem_interior_iff_mem_nhds.mpr hU, hz⟩
          (Set.inter_subset_right.trans hr2)
        exact ⟨y, interior_subset hyU, hyB, hy⟩
    obtain ⟨p, z₀, hz₀, hp⟩ :
        ∃ n, ∃ z ∈ Metric.ball (0 : Ext → ℂ) (r / 2), pb n (fun _ ↦ z) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply f.den_frequently_ne
      filter_upwards [Metric.ball_mem_nhds (0 : Ext → ℂ) (half_pos hr)] with z hz
      have hs := hpb.hasSum (hball z (hr2 hz)).2.1
      rw [zero_add] at hs
      have h0 : (fun n ↦ pb n (fun _ ↦ z)) = fun _ ↦ 0 := funext fun n ↦ hcon n z hz
      rw [h0] at hs
      exact not_not.mpr (hs.unique hasSum_zero)
    obtain ⟨P, hP, hPe⟩ := exists_homogeneous_eval (pa p)
    obtain ⟨Q, hQ, hQe⟩ := exists_homogeneous_eval (pb p)
    refine ⟨p, P, Q, hP, hQ, fun h ↦ hp (by rw [← hQe, h, map_zero]), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : Ext → ℂ) (half_pos hr)] with z hz
    rw [hPe, hQe]
    linear_combination -(hcoef' p z hz)
  · rintro ⟨k, P, Q, hP, hQ, hQ0, h⟩ u
    exact invariant_of_homogeneous f (unit_embedding_ne_zero σ u) hP hQ hQ0 h

/-- Paper: Complete Proposition III.3.2.1.20, p. 293, last assertion. If `A^×` has positive rank, no finite tuple
of invariant meromorphic germs on a block distinguishes the unit orbits near the identity. -/
theorem not_isWeberTuple_block (hrank : 0 < Units.rank F) {k : ℕ}
    (f : Fin k → MeromorphicQuotient (Ext → ℂ)) :
    ¬ IsWeberTuple (blockUnitAct F H σ) f := by
  rintro ⟨hinv, N, hN, hsep⟩
  have : Nonempty Ext := nonempty_extension σ
  obtain ⟨u₀, hu₀⟩ := exists_unit_norm_lt_one hrank σ
  set c := σ ((u₀ : 𝓞 F) : F) with hcdef
  have hc0 : c ≠ 0 := unit_embedding_ne_zero σ u₀
  have hev : ∀ᶠ z in 𝓝 (0 : Ext → ℂ), z ∈ N ∧
      (∀ i, AnalyticAt ℂ (f i).num z ∧ AnalyticAt ℂ (f i).den z) ∧
      ∀ i, (f i).num (c • z) * (f i).den z = (f i).den (c • z) * (f i).num z :=
    (Filter.eventually_mem_set.mpr hN).and ((eventually_all.mpr fun i ↦
      (f i).num_analyticAt.eventually_analyticAt.and
        (f i).den_analyticAt.eventually_analyticAt).and (eventually_all.mpr fun i ↦ hinv i u₀))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have handen : ∀ i, AnalyticOnNhd ℂ (f i).den (Metric.ball 0 r) := fun i z hz ↦
    ((hball z hz).2.1 i).2
  have hannum : ∀ i, AnalyticOnNhd ℂ (f i).num (Metric.ball 0 r) := fun i z hz ↦
    ((hball z hz).2.1 i).1
  -- every open subset of the Metric.ball contains a point where a given denominator is nonzero
  have hden_ne : ∀ i, ∀ U : Set (Ext → ℂ), IsOpen U → U.Nonempty → U ⊆ Metric.ball 0 r →
      ∃ z ∈ U, (f i).den z ≠ 0 :=
    fun i _ hU hne hsub ↦ exists_ne_zero_of_isOpen (handen i) (f i).den_frequently_ne hr hU hne hsub
  have hstep : ∀ s : Finset (Fin k), ∃ V : Set (Ext → ℂ), IsOpen V ∧ V.Nonempty ∧
      V ⊆ Metric.ball 0 (r / 2) \ {0} ∧ ∀ i ∈ s, ∀ z ∈ V, (f i).den z ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Metric.ball 0 (r / 2) \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton, ?_,
        subset_rfl, by simp⟩
      obtain ⟨z, hz, hz0⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (s := {(0 : Ext → ℂ)}ᶜ) (Metric.ball_mem_nhds (0 : Ext → ℂ) (half_pos hr))).and
        self_mem_nhdsWithin).exists
      exact ⟨z, hz, hz0⟩
    | insert j s hj ih =>
      obtain ⟨V, hV, hVne, hVsub, hVden⟩ := ih
      have hVr : V ⊆ Metric.ball 0 r := hVsub.trans (Set.sdiff_subset.trans
        (Metric.ball_subset_ball (by linarith)))
      obtain ⟨z, hzV, hz⟩ := hden_ne j V hV hVne hVr
      refine ⟨V ∩ (f j).den ⁻¹' {0}ᶜ, ?_, ⟨z, hzV, hz⟩, Set.inter_subset_left.trans hVsub, ?_⟩
      · exact ((handen j).continuousOn.mono hVr).isOpen_inter_preimage hV isOpen_compl_singleton
      · intro i hi w hw
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hw.2
        · exact hVden i hi w hw.1
  obtain ⟨V, -, ⟨z₀, hz₀V⟩, hVsub, hVden⟩ := hstep Finset.univ
  have hz₀ := hVsub hz₀V
  have hz₀0 : z₀ ≠ 0 := hz₀.2
  have hz₀r : ‖z₀‖ < r / 2 := mem_ball_zero_iff.mp hz₀.1
  have hden₀ : ∀ i, (f i).den z₀ ≠ 0 := fun i ↦ hVden i (Finset.mem_univ i) z₀ hz₀V
  have hnz : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
  set R := r / ‖z₀‖ with hRdef
  have hR : 1 < R := by rw [hRdef, lt_div_iff₀ hnz]; linarith
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) R, t • z₀ ∈ Metric.ball (0 : Ext → ℂ) r := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_smul]
    rw [mem_ball_zero_iff, hRdef, lt_div_iff₀ hnz] at ht
    exact ht
  have hlin : ∀ t, AnalyticAt ℂ (fun t : ℂ ↦ t • z₀) t := fun t ↦
    analyticAt_id.smul analyticAt_const
  have hrat : ∀ i, ∀ t ∈ Metric.ball (0 : ℂ) R,
      (f i).num (t • z₀) * (f i).den z₀ = (f i).den (t • z₀) * (f i).num z₀ := by
    intro i
    have h := one_var_ratio_const (a := fun t ↦ (f i).num (t • z₀))
      (b := fun t ↦ (f i).den (t • z₀)) hR
      (fun t ht ↦ (hannum i _ (hmem t ht)).comp (f := fun s : ℂ ↦ s • z₀) (hlin t))
      (fun t ht ↦ (handen i _ (hmem t ht)).comp (f := fun s : ℂ ↦ s • z₀) (hlin t))
      (by simpa using hden₀ i) hc0 hu₀
      (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) (by linarith)) fun t ht ↦ by
        have := (hball _ (hmem t ht)).2.2 i
        simp only [Set.mem_ofPred_eq, mul_smul]
        exact this)
    simpa using h
  -- near `1` all line-restricted denominators are nonzero
  have hev1 : ∀ᶠ t in 𝓝 (1 : ℂ), t ∈ Metric.ball (0 : ℂ) R ∧ ∀ i, (f i).den (t • z₀) ≠ 0 := by
    refine Filter.Eventually.and
      (Metric.isOpen_ball.mem_nhds (show (1 : ℂ) ∈ Metric.ball (0 : ℂ) R by simpa using hR))
      (eventually_all.mpr fun i ↦ ?_)
    have hcont : ContinuousAt (fun t : ℂ ↦ (f i).den (t • z₀)) 1 :=
      ((handen i _ (hmem 1 (by simpa using hR))).comp (f := fun s : ℂ ↦ s • z₀)
        (hlin 1)).continuousAt
    exact hcont.eventually_ne (by simpa using hden₀ i)
  obtain ⟨ε, hε, hball1⟩ := Metric.eventually_nhds_iff_ball.mp hev1
  have hsub : Metric.ball (1 : ℂ) ε ⊆ Set.range fun u : (𝓞 F)ˣ ↦ σ ((u : 𝓞 F) : F) := by
    intro t ht
    obtain ⟨htR, htden⟩ := hball1 t ht
    have hzN : z₀ ∈ N := (hball z₀ (Metric.ball_subset_ball (by linarith) hz₀.1)).1
    have htN : t • z₀ ∈ N := (hball _ (hmem t htR)).1
    obtain ⟨u, hu⟩ := (hsep z₀ hzN (t • z₀) htN hden₀ htden).mp fun i ↦ by
      rw [div_eq_div_iff (hden₀ i) (htden i)]
      have := hrat i t htR
      linear_combination -this
    exact ⟨u, smul_left_injective ℂ hz₀0 hu.symm⟩
  obtain ⟨t, ht, htc⟩ := ((countable_range_units σ).dense_compl ℂ).inter_open_nonempty
    (Metric.ball (1 : ℂ) ε) Metric.isOpen_ball ⟨1, Metric.mem_ball_self hε⟩
  exact htc (hsub ht)

/-- Paper: Complete Lemma III.3.2.1.21, p. 293. If the unit group has positive rank, every continuous map on a
neighbourhood `N` of zero in one block, with values in a Hausdorff space, which identifies unit
translates inside `N`, is constant near zero. -/
theorem continuous_unitInvariant_eventually_const (hrank : 0 < Units.rank F) {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {N : Set (Ext → ℂ)} (hN : N ∈ 𝓝 0) {f : (Ext → ℂ) → Y}
    (hf : ContinuousOn f N)
    (hinv : ∀ (u : (𝓞 F)ˣ) (z : Ext → ℂ), z ∈ N → blockUnitAct F H σ u z ∈ N →
      f (blockUnitAct F H σ u z) = f z) :
    ∀ᶠ z in 𝓝 (0 : Ext → ℂ), f z = f 0 := by
  obtain ⟨u, hu⟩ := exists_unit_norm_lt_one hrank σ
  exact eventually_eq_of_contract hN (hf.continuousAt hN) hu (hinv u)

/-- Paper: Complete Proof of Lemma III.3.2.1.21, p. 293, last sentence. If the unit group has positive rank, no
continuous map from a neighbourhood of zero in a block to a Hausdorff space has the unit orbits
(inside the neighbourhood) as its fibres. -/
theorem not_hausdorff_orbit_map (hrank : 0 < Units.rank F) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {N : Set (Ext → ℂ)} (hN : N ∈ 𝓝 0) {f : (Ext → ℂ) → Y}
    (hf : ContinuousOn f N) :
    ¬ ∀ z ∈ N, ∀ w ∈ N, (f z = f w ↔ ∃ u : (𝓞 F)ˣ, w = blockUnitAct F H σ u z) := by
  intro h
  have hconst := continuous_unitInvariant_eventually_const σ hrank hN hf fun u z hz huz ↦
    ((h z hz _ huz).mpr ⟨u, rfl⟩).symm
  have : Nonempty Ext := nonempty_extension σ
  obtain ⟨z, ⟨hz, hzN⟩, hz0⟩ : ∃ z, (f z = f 0 ∧ z ∈ N) ∧ z ≠ 0 :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := {(0 : Ext → ℂ)}ᶜ)
      (hconst.and hN)).and self_mem_nhdsWithin).exists
  obtain ⟨u, hu⟩ := (h z hzN 0 (mem_of_mem_nhds hN)).mp hz
  exact hz0 ((smul_eq_zero.mp hu.symm).resolve_left (unit_embedding_ne_zero σ u))

end Blocks

section FullHelpers

open MvPolynomial Metric

/-- One-variable uniqueness: an absolutely summable power series vanishing near `0` has zero
coefficients. -/
private theorem coeff_eq_zero_of_hasSum {γ : ℕ → ℂ} (hγ : Summable fun d ↦ ‖γ d‖)
    (h : ∀ᶠ μ in 𝓝 (0 : ℂ), HasSum (fun d ↦ μ ^ d * γ d) 0) (d : ℕ) : γ d = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℂ γ
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have := p.le_radius_of_summable_norm (r := 1) (by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using hγ)
    simpa using this
  have hps : HasFPowerSeriesAt p.sum p 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)).hasFPowerSeriesAt
  have hzero : p.sum =ᶠ[𝓝 0] 0 := by
    filter_upwards [h] with μ hμ
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Pi.zero_apply]
    rw [← hμ.tsum_eq]
    exact tsum_congr fun n ↦ mul_comm _ _
  have := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q d (fun _ ↦ 1))
    (hps.eq_zero_of_eventually hzero)
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using this

/-- The diagonal of an `k`-multilinear form is homogeneous of degree `k`. -/
private theorem cml_smul_diag {ι : Type*} [Fintype ι] {k : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ι → ℂ) ℂ) (μ : ℂ) (y : ι → ℂ) :
    q (fun _ ↦ μ • y) = μ ^ k * q (fun _ ↦ y) := by
  have := q.map_smul_univ (fun _ ↦ μ) (fun _ ↦ y)
  rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Lemma 11.21(i), general form: if a meromorphic germ is invariant under the diagonal scalings
`z ↦ s z` for all `s ∈ S`, it is invariant under every `t` at which all polynomials vanishing on
`S` vanish, on a ball of radius independent of `t`. The degree-`d` Taylor components `C_d(s, z)`
of `num(s z) den(z) - den(s z) num(z)` (Cauchy product of the expansions of `num` and `den`) are
homogeneous in `z` and polynomial in `s`; they vanish for `s ∈ S` by one-variable uniqueness along
`μ ↦ μ z`, hence at `t`. -/
private theorem invariant_closure {ι : Type*} [Fintype ι] (f : MeromorphicQuotient (ι → ℂ))
    (S : Set (ι → ℂ))
    (hS : ∀ s ∈ S, ∀ᶠ z in 𝓝 (0 : ι → ℂ), f.num (s * z) * f.den z = f.den (s * z) * f.num z) :
    ∃ r > 0, ∀ t : ι → ℂ, (∀ p : MvPolynomial ι ℂ, (∀ s ∈ S, eval s p = 0) → eval t p = 0) →
      ∀ z ∈ ball (0 : ι → ℂ) r, t * z ∈ ball (0 : ι → ℂ) r →
        f.num (t * z) * f.den z = f.den (t * z) * f.num z := by
  classical
  obtain ⟨pa, ra, hpa⟩ := f.num_analyticAt
  obtain ⟨pb, rb, hpb⟩ := f.den_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (Filter.eventually_mem_set.mpr (eball_mem_nhds (0 : ι → ℂ) hpa.r_pos))
      (Filter.eventually_mem_set.mpr (eball_mem_nhds (0 : ι → ℂ) hpb.r_pos)))
  -- the degree-`d` components of `G_s(z) = num(s z) den(z) - den(s z) num(z)`
  let Cd : ℕ → (ι → ℂ) → (ι → ℂ) → ℂ := fun d s z ↦
    ∑ k ∈ Finset.range (d + 1), (pa k (fun _ ↦ s * z) * pb (d - k) (fun _ ↦ z) -
      pb k (fun _ ↦ s * z) * pa (d - k) (fun _ ↦ z))
  have hCd : ∀ d s z, Cd d s z = ∑ k ∈ Finset.range (d + 1),
      (pa k (fun _ ↦ s * z) * pb (d - k) (fun _ ↦ z) -
        pb k (fun _ ↦ s * z) * pa (d - k) (fun _ ↦ z)) := fun _ _ _ ↦ rfl
  -- homogeneity in `z`
  have hhom : ∀ d s z (μ : ℂ), Cd d s (μ • z) = μ ^ d * Cd d s z := by
    intro d s z μ
    rw [hCd, hCd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_smul_comm, cml_smul_diag, cml_smul_diag, cml_smul_diag, cml_smul_diag]
    have : μ ^ d = μ ^ k * μ ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [this]; ring
  -- expansion
  have hexp : ∀ s z, s * z ∈ ball (0 : ι → ℂ) r → z ∈ ball (0 : ι → ℂ) r →
      (Summable fun d ↦ ‖Cd d s z‖) ∧
      HasSum (fun d ↦ Cd d s z) (f.num (s * z) * f.den z - f.den (s * z) * f.num z) := by
    intro s z hsz hz
    have ha1 := hpa.hasSum (hball _ hsz).1
    have hb1 := hpb.hasSum (hball _ hz).2
    have ha2 := hpa.hasSum (hball _ hz).1
    have hb2 := hpb.hasSum (hball _ hsz).2
    rw [zero_add] at ha1 hb1 ha2 hb2
    have na1 := pa.summable_norm_apply (Metric.eball_subset_eball hpa.r_le (hball _ hsz).1)
    have nb1 := pb.summable_norm_apply (Metric.eball_subset_eball hpb.r_le (hball _ hz).2)
    have na2 := pa.summable_norm_apply (Metric.eball_subset_eball hpa.r_le (hball _ hz).1)
    have nb2 := pb.summable_norm_apply (Metric.eball_subset_eball hpb.r_le (hball _ hsz).2)
    have h1 := hasSum_sum_range_mul_of_summable_norm na1 nb1
    have h2 := hasSum_sum_range_mul_of_summable_norm nb2 na2
    rw [ha1.tsum_eq, hb1.tsum_eq] at h1
    rw [hb2.tsum_eq, ha2.tsum_eq] at h2
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
        ((summable_norm_sum_mul_range_of_summable_norm na1 nb1).add
          (summable_norm_sum_mul_range_of_summable_norm nb2 na2))
      rw [hCd, Finset.sum_sub_distrib]
      exact norm_sub_le _ _
    · have := h1.sub h2
      simpa only [hCd, Finset.sum_sub_distrib] using this
  have hsmulT : ∀ z : ι → ℂ, Tendsto (fun μ : ℂ ↦ μ • z) (𝓝 0) (𝓝 0) := fun z ↦ by
    have : Continuous fun μ : ℂ ↦ μ • z := continuous_id.smul continuous_const
    simpa using this.tendsto 0
  -- the components vanish at every `s ∈ S`
  have hA : ∀ s ∈ S, ∀ d z, Cd d s z = 0 := by
    intro s hs d
    have hsmall : ∀ z, s * z ∈ ball (0 : ι → ℂ) r → z ∈ ball (0 : ι → ℂ) r → Cd d s z = 0 := by
      intro z hsz hz
      obtain ⟨hsum, -⟩ := hexp s z hsz hz
      refine coeff_eq_zero_of_hasSum hsum ?_ d
      filter_upwards [(hsmulT z).eventually (hS s hs), ball_mem_nhds (0 : ℂ) one_pos]
        with μ hμ hμ1
      have hμ' : ‖μ‖ ≤ 1 := (mem_ball_zero_iff.mp hμ1).le
      have hsz' : s * (μ • z) ∈ ball (0 : ι → ℂ) r := by
        rw [mul_smul_comm, mem_ball_zero_iff, norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hμ')
          (mem_ball_zero_iff.mp hsz)
      have hz' : μ • z ∈ ball (0 : ι → ℂ) r := by
        rw [mem_ball_zero_iff, norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hμ')
          (mem_ball_zero_iff.mp hz)
      have := (hexp s (μ • z) hsz' hz').2
      simp only [hhom] at this
      rwa [hμ, sub_self] at this
    intro z
    have hT1 : Tendsto (fun μ : ℂ ↦ s * (μ • z)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun μ : ℂ ↦ s * (μ • z) :=
        continuous_const.mul (continuous_id.smul continuous_const)
      simpa using this.tendsto 0
    obtain ⟨μ, ⟨h1, h2⟩, hμ0⟩ : ∃ μ : ℂ, (s * (μ • z) ∈ ball (0 : ι → ℂ) r ∧
        μ • z ∈ ball (0 : ι → ℂ) r) ∧ μ ≠ 0 :=
      ((eventually_nhdsWithin_of_eventually_nhds (s := {(0 : ℂ)}ᶜ)
        ((hT1.eventually (ball_mem_nhds _ hr)).and
          ((hsmulT z).eventually (ball_mem_nhds _ hr)))).and self_mem_nhdsWithin).exists
    have := hsmall _ h1 h2
    rw [hhom] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hμ0)
  -- the components are polynomials in `s`
  have hpoly : ∀ d z, ∃ Φ : MvPolynomial ι ℂ, ∀ s, eval s Φ = Cd d s z := by
    intro d z
    let Lz : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
      ContinuousLinearMap.pi fun τ ↦ z τ • ContinuousLinearMap.proj τ
    have hLz : ∀ s, Lz s = s * z := fun s ↦ by
      ext τ
      simp [Lz, mul_comm]
    have hR : ∀ (q : FormalMultilinearSeries ℂ (ι → ℂ) ℂ) k, ∃ R : MvPolynomial ι ℂ,
        ∀ s, eval s R = q k (fun _ ↦ s * z) := by
      intro q k
      obtain ⟨R, -, hR⟩ := exists_homogeneous_eval ((q k).compContinuousLinearMap fun _ ↦ Lz)
      exact ⟨R, fun s ↦ by rw [hR]; simp [hLz]⟩
    choose Ra hRa using hR pa
    choose Rb hRb using hR pb
    refine ⟨∑ k ∈ Finset.range (d + 1), (Ra k * C (pb (d - k) (fun _ ↦ z)) -
      Rb k * C (pa (d - k) (fun _ ↦ z))), fun s ↦ ?_⟩
    simp only [map_sum, map_sub, map_mul, eval_C, hRa, hRb, hCd]
  refine ⟨r, hr, fun t ht z h2 h1 ↦ ?_⟩
  have hD : ∀ d z, Cd d t z = 0 := fun d z ↦ by
    obtain ⟨Φ, hΦ⟩ := hpoly d z
    rw [← hΦ]
    exact ht Φ fun s hs ↦ by rw [hΦ]; exact hA s hs d z
  have := (hexp t z h1 h2).2
  simp only [hD] at this
  exact sub_eq_zero.mp (this.unique hasSum_zero)

/-- Vandermonde: if `∑_{v ∈ V} a_v v^n = 0` for all `n`, then all `a_v = 0`. -/
private theorem coeff_eq_zero_of_pow_sum {V : Finset ℂ} {a : ℂ → ℂ}
    (h : ∀ n : ℕ, ∑ v ∈ V, a v * v ^ n = 0) : ∀ v ∈ V, a v = 0 := by
  classical
  intro v₀ hv₀
  have hq : ∀ q : Polynomial ℂ, ∑ v ∈ V, a v * q.eval v = 0 := by
    intro q
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc ∑ v ∈ V, a v * (q.coeff j * v ^ j) = q.coeff j * ∑ v ∈ V, a v * v ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [h j, mul_zero]
  set q : Polynomial ℂ := ∏ w ∈ V.erase v₀, (Polynomial.X - Polynomial.C w)
  have hqv : ∀ v ∈ V, v ≠ v₀ → q.eval v = 0 := fun v hv hne ↦ by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hv⟩) (sub_self v)
  have hq0 : q.eval v₀ ≠ 0 := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun w hw ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm
  have := hq q
  rw [Finset.sum_eq_single v₀ (fun v hv hne ↦ by rw [hqv v hv hne, mul_zero])
    (fun h ↦ absurd hv₀ h)] at this
  exact (mul_eq_zero.mp this).resolve_right hq0

/-- If a polynomial vanishes at all powers `γ^n` of a point of the torus, it vanishes at
`(|γ_τ|^θ)_τ` for every real `θ`: monomial values at the latter only depend on the value of the
monomial at `γ`. This produces a real one-parameter family in the Zariski closure `D`. -/
private theorem eval_rpow_eq_zero {ι : Type*} [Fintype ι] {γ : ι → ℂ}
    {p : MvPolynomial ι ℂ} (hp : ∀ n : ℕ, eval (fun i ↦ γ i ^ n) p = 0) (θ : ℝ) :
    eval (fun i ↦ ((‖γ i‖ ^ θ : ℝ) : ℂ)) p = 0 := by
  classical
  let g : (ι →₀ ℕ) → ℂ := fun m ↦ ∏ i, γ i ^ m i
  let φ : ℂ → ℂ := fun v ↦ ((‖v‖ ^ θ : ℝ) : ℂ)
  have hpow : ∀ n : ℕ, eval (fun i ↦ γ i ^ n) p = ∑ m ∈ p.support, p.coeff m * g m ^ n := by
    intro n
    rw [eval_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [g, ← Finset.prod_pow, ← pow_mul, mul_comm n]
  have hφ : eval (fun i ↦ ((‖γ i‖ ^ θ : ℝ) : ℂ)) p = ∑ m ∈ p.support, p.coeff m * φ (g m) := by
    rw [eval_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    simp only [φ, g, norm_prod, norm_pow]
    rw [← Real.finsetProd_rpow _ _ (fun i _ ↦ pow_nonneg (norm_nonneg _) _)]
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_pow_comm (norm_nonneg _)]
    push_cast; rfl
  set V := p.support.image g
  have hmaps : ∀ m ∈ p.support, g m ∈ V := fun m hm ↦ Finset.mem_image_of_mem g hm
  have hfib : ∀ F : ℂ → ℂ, ∑ m ∈ p.support, p.coeff m * F (g m) =
      ∑ v ∈ V, (∑ m ∈ p.support with g m = v, p.coeff m) * F v := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  have hzero := coeff_eq_zero_of_pow_sum (V := V)
    (a := fun v ↦ ∑ m ∈ p.support with g m = v, p.coeff m) fun n ↦ by
      rw [← hfib (fun v ↦ v ^ n), ← hpow, hp]
  rw [hφ, hfib φ]
  exact Finset.sum_eq_zero fun v hv ↦ by rw [hzero v hv, zero_mul]

/-- The product over all complex embeddings of `H` of the image of a unit of `F` is the norm
`N_{H/ℚ}(u) = ±1`; in particular its square is `1`. -/
private theorem prod_embeddings_unit_sq {F H : Type*} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (u : (𝓞 F)ˣ) :
    (∏ τ : H →+* ℂ, τ (algebraMap F H ((u : 𝓞 F) : F))) ^ 2 = 1 := by
  set x := algebraMap F H ((u : 𝓞 F) : F)
  have h1 : ∏ τ : H →+* ℂ, τ x = algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ x]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom H ℂ) (fun τ ↦ τ x) (fun φ ↦ φ x)
      fun τ ↦ rfl
  have h2 : |Algebra.norm ℚ x| = 1 := by
    rw [← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, map_pow, abs_pow,
      NumberField.Units.norm, one_pow]
  rw [h1, ← map_pow, ← sq_abs, h2, one_pow, map_one]

end FullHelpers

section Full

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Example III.3.2.1.22, p. 293. For a real quadratic field of class number one, the mixed
germ `(z₁ z₂)²` on `V_H` (the product of the squares of all coordinates) is invariant under the
diagonal unit action, because every unit has norm `±1`. -/
theorem realQuadratic_mixedInvariant (g : Ground F H) (hF : Module.finrank ℚ F = 2)
    [IsTotallyReal F] (hh : NumberField.classNumber F = 1) (u : (𝓞 F)ˣ) (z : (H →+* ℂ) → ℂ) :
    (∏ τ, fullUnitAct F H u z τ) ^ 2 = (∏ τ, z τ) ^ 2 := by
  simp only [fullUnitAct, Finset.prod_mul_distrib, mul_pow, prod_embeddings_unit_sq, one_mul]

/-- Paper: Complete Lemma III.3.2.1.24, p. 293, first assertion. Every unit-invariant meromorphic germ on `V_H` is
invariant, as a germ, under every diagonal scalar `t ∈ D`. -/
theorem invariant_of_mem_unitClosure (f : MeromorphicQuotient ((H →+* ℂ) → ℂ))
    (hf : f.IsInvariant (fullUnitAct F H)) {t : (H →+* ℂ) → ℂˣ} (ht : t ∈ unitClosure F H) :
    ∀ᶠ z in 𝓝 (0 : (H →+* ℂ) → ℂ),
      f.num (fun τ ↦ (t τ : ℂ) * z τ) * f.den z = f.den (fun τ ↦ (t τ : ℂ) * z τ) * f.num z := by
  obtain ⟨r, hr, h⟩ := invariant_closure f
    (Set.range fun u : (𝓞 F)ˣ ↦ fun τ : H →+* ℂ ↦ τ (algebraMap F H ((u : 𝓞 F) : F)))
    (by rintro _ ⟨u, rfl⟩; exact hf u)
  have hT : Tendsto (fun z : (H →+* ℂ) → ℂ ↦ (fun τ ↦ (t τ : ℂ)) * z) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : (H →+* ℂ) → ℂ ↦ (fun τ ↦ (t τ : ℂ)) * z :=
      continuous_const.mul continuous_id
    simpa using this.tendsto 0
  filter_upwards [hT.eventually (Metric.ball_mem_nhds _ hr), Metric.ball_mem_nhds _ hr] with z h1 h2
  exact h (fun τ ↦ (t τ : ℂ)) (fun p hp ↦ ht p fun u ↦ hp _ ⟨u, rfl⟩) z h2 h1

/-- Paper: Complete Lemma III.3.2.1.24, p. 293, second assertion. If the unit group has positive rank, no finite
tuple of unit-invariant meromorphic germs on `V_H` separates the unit orbits near zero. -/
theorem not_isWeberTuple_full (hrank : 0 < Units.rank F) {k : ℕ}
    (f : Fin k → MeromorphicQuotient ((H →+* ℂ) → ℂ)) :
    ¬ IsWeberTuple (fullUnitAct F H) f := by
  rintro ⟨hinv, N, hN, hsep⟩
  set S := Set.range fun u : (𝓞 F)ˣ ↦ fun τ : H →+* ℂ ↦ τ (algebraMap F H ((u : 𝓞 F) : F))
  -- a unit and an embedding `τ₀` with `|τ₀(u)| < 1`
  have : Algebra.IsAlgebraic ℚ H := Algebra.IsAlgebraic.of_finite ℚ H
  let τ₀ : H →+* ℂ := (IsAlgClosed.lift : H →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u, hu⟩ := exists_unit_norm_lt_one hrank (τ₀.comp (algebraMap F H))
  set γ : (H →+* ℂ) → ℂ := fun τ ↦ τ (algebraMap F H ((u : 𝓞 F) : F)) with hγdef
  have hγ0 : ∀ τ, γ τ ≠ 0 := fun τ ↦ unit_embedding_ne_zero (τ.comp (algebraMap F H)) u
  have hγ1 : ‖γ τ₀‖ < 1 := hu
  have hγpos : 0 < ‖γ τ₀‖ := norm_pos_iff.mpr (hγ0 τ₀)
  set x : ℝ → (H →+* ℂ) → ℂ := fun θ τ ↦ ((‖γ τ‖ ^ θ : ℝ) : ℂ) with hxdef
  have hxD : ∀ θ (p : MvPolynomial (H →+* ℂ) ℂ), (∀ s ∈ S, MvPolynomial.eval s p = 0) →
      MvPolynomial.eval (x θ) p = 0 :=
    fun θ p hp ↦ eval_rpow_eq_zero (fun n ↦ hp _ ⟨u ^ n, by
      funext τ
      simp [γ]⟩) θ
  -- uniform invariance radius for all `f i`
  have hS : ∀ i, ∀ s ∈ S, ∀ᶠ z in 𝓝 (0 : (H →+* ℂ) → ℂ),
      (f i).num (s * z) * (f i).den z = (f i).den (s * z) * (f i).num z := by
    rintro i _ ⟨v, rfl⟩
    exact hinv i v
  choose r hr hunif using fun i ↦ invariant_closure (f i) S (hS i)
  obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ : ℝ, (∀ i, ρ ∈ Set.Ioo 0 (r i)) ∧ ρ ∈ Set.Ioi 0 :=
    ((eventually_all.mpr fun i ↦ Ioo_mem_nhdsGT (hr i)).and self_mem_nhdsWithin).exists
  -- a Metric.ball inside `N` on which everything is analytic
  have hev : ∀ᶠ z in 𝓝 (0 : (H →+* ℂ) → ℂ), z ∈ N ∧
      ∀ i, AnalyticAt ℂ (f i).num z ∧ AnalyticAt ℂ (f i).den z :=
    (Filter.eventually_mem_set.mpr hN).and (eventually_all.mpr fun i ↦
      (f i).num_analyticAt.eventually_analyticAt.and (f i).den_analyticAt.eventually_analyticAt)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set R := min ρ r₁
  have hR : 0 < R := lt_min hρ0 hr₁
  have hRr₁ : Metric.ball (0 : (H →+* ℂ) → ℂ) R ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have handen : ∀ i, AnalyticOnNhd ℂ (f i).den (Metric.ball 0 r₁) := fun i z hz ↦
    ((hball z hz).2 i).2
  -- a generic point
  have hstep : ∀ s : Finset (Fin k), ∃ V : Set ((H →+* ℂ) → ℂ), IsOpen V ∧ V.Nonempty ∧
      V ⊆ Metric.ball 0 R ∩ {z | ∀ τ, z τ ≠ 0} ∧ ∀ i ∈ s, ∀ z ∈ V, (f i).den z ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Metric.ball 0 R ∩ {z | ∀ τ, z τ ≠ 0}, Metric.isOpen_ball.inter ?_, ?_, subset_rfl,
        by simp⟩
      · have : {z : (H →+* ℂ) → ℂ | ∀ τ, z τ ≠ 0} = ⋂ τ, (fun z ↦ z τ) ⁻¹' {0}ᶜ := by
          ext z; simp
        rw [this]
        exact isOpen_iInter_of_finite fun τ ↦ isOpen_compl_singleton.preimage (continuous_apply τ)
      · refine ⟨fun _ ↦ ((R / 2 : ℝ) : ℂ), ?_, fun τ ↦ by
          simp only [ne_eq, Complex.ofReal_eq_zero]; linarith⟩
        rw [mem_ball_zero_iff]
        refine lt_of_le_of_lt (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun τ ↦ ?_)
          (half_lt_self hR)
        simp [abs_of_pos hR]
    | insert j s hj ih =>
      obtain ⟨V, hV, hVne, hVsub, hVden⟩ := ih
      have hVr : V ⊆ Metric.ball 0 r₁ := hVsub.trans (Set.inter_subset_left.trans hRr₁)
      obtain ⟨z, hzV, hz⟩ := exists_ne_zero_of_isOpen (handen j) (f j).den_frequently_ne hr₁
        hV hVne hVr
      refine ⟨V ∩ (f j).den ⁻¹' {0}ᶜ, ?_, ⟨z, hzV, hz⟩, Set.inter_subset_left.trans hVsub, ?_⟩
      · exact ((handen j).continuousOn.mono hVr).isOpen_inter_preimage hV isOpen_compl_singleton
      · intro i hi w hw
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hw.2
        · exact hVden i hi w hw.1
  obtain ⟨V, -, ⟨z₀, hz₀V⟩, hVsub, hVden⟩ := hstep Finset.univ
  obtain ⟨hz₀R, hz₀0⟩ := hVsub hz₀V
  have hden₀ : ∀ i, (f i).den z₀ ≠ 0 := fun i ↦ hVden i (Finset.mem_univ i) z₀ hz₀V
  -- the curve `θ ↦ x θ * z₀` through `z₀`
  have hxcont : Continuous fun θ : ℝ ↦ x θ * z₀ := by
    refine Continuous.mul (f := fun θ : ℝ ↦ x θ) (continuous_pi fun τ ↦ ?_) continuous_const
    exact Complex.continuous_ofReal.comp
      (Real.continuous_const_rpow (norm_ne_zero_iff.mpr (hγ0 τ)))
  have hx0 : x 0 * z₀ = z₀ := by
    funext τ; simp [x]
  have hT : Tendsto (fun θ : ℝ ↦ x θ * z₀) (𝓝 0) (𝓝 z₀) := by
    simpa [hx0] using hxcont.tendsto 0
  have hgood : ∀ᶠ θ in 𝓝 (0 : ℝ), x θ * z₀ ∈ Metric.ball (0 : (H →+* ℂ) → ℂ) R ∧
      ∀ i, (f i).den (x θ * z₀) ≠ 0 :=
    hT.eventually (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hz₀R)
      (eventually_all.mpr fun i ↦
        ((handen i) z₀ (hRr₁ hz₀R)).continuousAt.eventually_ne (hden₀ i)))
  have hA : {θ : ℝ | ((‖γ τ₀‖ ^ θ : ℝ) : ℂ) ∈
      Set.range fun v : (𝓞 F)ˣ ↦ (τ₀.comp (algebraMap F H)) ((v : 𝓞 F) : F)} ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [hgood] with θ ⟨hθR, hθden⟩
    have hRρ : ∀ i, Metric.ball (0 : (H →+* ℂ) → ℂ) R ⊆ Metric.ball 0 (r i) := fun i ↦
      Metric.ball_subset_ball ((min_le_left _ _).trans (hρ i).2.le)
    have hid : ∀ i, (f i).num (x θ * z₀) * (f i).den z₀ = (f i).den (x θ * z₀) * (f i).num z₀ :=
      fun i ↦ hunif i (x θ) (hxD θ) z₀ (hRρ i hz₀R) (hRρ i hθR)
    have hz₀N : z₀ ∈ N := (hball z₀ (hRr₁ hz₀R)).1
    have hθN : x θ * z₀ ∈ N := (hball _ (hRr₁ hθR)).1
    obtain ⟨v, hv⟩ := (hsep z₀ hz₀N (x θ * z₀) hθN hden₀ hθden).mp fun i ↦ by
      rw [div_eq_div_iff (hden₀ i) (hθden i)]
      linear_combination -(hid i)
    have h := congrFun hv τ₀
    simp only [fullUnitAct, Pi.mul_apply, x] at h
    exact ⟨v, (mul_right_cancel₀ (hz₀0 τ₀) h).symm⟩
  have hinj : Function.Injective fun θ : ℝ ↦ ((‖γ τ₀‖ ^ θ : ℝ) : ℂ) :=
    Complex.ofReal_injective.comp
      (Real.strictAnti_rpow_of_base_lt_one hγpos hγ1).injective
  have hcount := (countable_range_units (τ₀.comp (algebraMap F H))).preimage hinj
  have := interior_eq_empty_iff_dense_compl.mpr (hcount.dense_compl ℝ)
  rw [Set.eq_empty_iff_forall_notMem] at this
  exact this 0 (mem_interior_iff_mem_nhds.mpr hA)

end Full

section PuncturedHelpers

open Complex PeriodPair

/-- For `Λ = πiℤ + log(q)ℤ`, integral combinations of `πi` and `log q` lie in `Λ`. -/
private theorem punct_mem_of_int {L : PeriodPair} {q : ℝ} (hL₁ : L.ω₁ = Real.pi * I)
    (hL₂ : L.ω₂ = (Real.log q : ℂ)) (m n : ℤ) :
    (m * (Real.pi * I) + n * (Real.log q : ℂ)) ∈ L.lattice :=
  mem_lattice.mpr ⟨m, n, by rw [hL₁, hL₂]⟩

/-- For `Λ = πiℤ + log(q)ℤ`, two logarithms of the same number differ by an element of `Λ`
(since `2πi ∈ Λ`). -/
private theorem punct_shift {L : PeriodPair} {q : ℝ} (hL₁ : L.ω₁ = Real.pi * I)
    (hL₂ : L.ω₂ = (Real.log q : ℂ)) {w w' : ℂ} (h : exp w = exp w') :
    ∃ l ∈ L.lattice, w = w' + l := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  refine ⟨_, punct_mem_of_int hL₁ hL₂ (2 * n) 0, ?_⟩
  rw [hn]; push_cast; ring

private theorem punct_exp_log_real {q : ℝ} (hq0 : 0 < q) : exp (Real.log q : ℂ) = (q : ℂ) := by
  rw [← ofReal_exp, Real.exp_log hq0]

end PuncturedHelpers

section PuncturedChart

open Complex PeriodPair

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Example III.3.2.1.25, p. 294. The lattice `Λ = πiℤ + log(q)ℤ` exists as a period pair for
every `0 < q < 1`. -/
theorem exists_puncturedPeriodPair {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ L : PeriodPair, L.ω₁ = Real.pi * I ∧ L.ω₂ = (Real.log q : ℂ) := by
  have hlog : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  refine ⟨⟨Real.pi * I, (Real.log q : ℂ), ?_⟩, rfl, rfl⟩
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  refine ⟨by simpa [Real.pi_ne_zero] using h2, ?_⟩
  rcases h1 with h1 | h1 | h1 | h1
  · exact h1
  · exact absurd h1 hq0.ne'
  · exact absurd h1 hq1.ne
  · linarith

/-- Paper: Complete Example III.3.2.1.25, p. 294. For `Λ = πiℤ + log(q)ℤ`, the function `z ↦ ℘_Λ(log z)` on
`ℂ^×` is single-valued: `℘_Λ(w)` depends only on `exp(w)`, since `2πi ∈ Λ`. -/
theorem punctured_weierstrassP_wellDefined {q : ℝ} (L : PeriodPair)
    (hL₁ : L.ω₁ = Real.pi * I) (hL₂ : L.ω₂ = (Real.log q : ℂ)) {w w' : ℂ}
    (h : Complex.exp w = Complex.exp w') : ℘[L] w = ℘[L] w' := by
  obtain ⟨l, hl, rfl⟩ := punct_shift hL₁ hL₂ h
  exact L.weierstrassP_add_coe w' ⟨l, hl⟩

section MeromorphicHelpers

/-- For `Λ = πiℤ + log(q)ℤ`, `v ↦ ℘_Λ(log v)` is meromorphic at every `v ≠ 0`: off the negative
real axis `log` is analytic, and near it `℘_Λ(log v) = ℘_Λ(log(-v) + πi)`. -/
private theorem wp_log_meromorphicAt {q : ℝ} (L : PeriodPair) (hL₁ : L.ω₁ = Real.pi * I)
    (hL₂ : L.ω₂ = (Real.log q : ℂ)) {w : ℂ} (hw : w ≠ 0) :
    MeromorphicAt (fun v ↦ ℘[L] (log v)) w := by
  rcases mem_slitPlane_or_neg_mem_slitPlane hw with h | h
  · exact (L.meromorphic_weierstrassP (log w)).comp_analyticAt (analyticAt_clog h)
  · have hg : AnalyticAt ℂ (fun v ↦ log (-v) + Real.pi * I) w :=
      ((analyticAt_clog h).comp (f := fun v : ℂ ↦ -v) analyticAt_id.neg).add analyticAt_const
    refine ((L.meromorphic_weierstrassP _).comp_analyticAt hg).congr ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw)] with v hv
    refine (punctured_weierstrassP_wellDefined L hL₁ hL₂ ?_).symm
    rw [exp_add, exp_log (neg_ne_zero.mpr hv), exp_log hv, exp_pi_mul_I, neg_mul_neg, mul_one]

/-- Under (11.1.2), `ℓ_τ(T) = T / τ(π_{(1)}) + O(T²)` on `|T| ≤ 1/2` (M-test of Lemma 11.2), so
`ℓ_τ` has no zeros on a small punctured disk. -/
private theorem archLog_ne_zero_near {g : Ground F H} (c : CoherentGenerators g)
    {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ T : ℂ, T ≠ 0 → ‖T‖ < δ → archLog c τ T ≠ 0 := by
  obtain ⟨M, hMs, hM⟩ := archLog_summable_uniform c hC (r := 1 / 2) (by norm_num)
  set term : (Ideal (𝓞 F))⁰ → ℂ → ℂ := fun 𝔞 T ↦
    T ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) with hterm
  set a : ℂ := τ ((idealPrincipalizer c 1 : 𝓞 H) : H)
  have ha : a ≠ 0 := by
    rw [map_ne_zero, ne_eq, RingOfIntegers.coe_eq_zero_iff]
    exact idealPrincipalizer_ne_zero c 1
  have hM0 : ∀ 𝔞, 0 ≤ M 𝔞 := fun 𝔞 ↦ (norm_nonneg _).trans (hM τ 𝔞 0 (by norm_num))
  set K := 4 * ∑' 𝔞, M 𝔞
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (tsum_nonneg hM0)
  -- the error bound
  have hbound : ∀ T : ℂ, ‖T‖ ≤ 1 / 2 → ‖archLog c τ T - T / a‖ ≤ K * ‖T‖ ^ 2 := by
    intro T hT
    have hsum : Summable fun 𝔞 ↦ term 𝔞 T :=
      Summable.of_norm_bounded hMs fun 𝔞 ↦ hM τ 𝔞 T hT
    have h1 : term 1 T = T / a := by
      simp only [hterm, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, pow_one, a]
    have hsplit : archLog c τ T = term 1 T + ∑' 𝔞, if 𝔞 = 1 then 0 else term 𝔞 T :=
      hsum.tsum_eq_add_tsum_ite 1
    rw [hsplit, h1, add_sub_cancel_left]
    have hle : ∀ 𝔞, ‖if 𝔞 = 1 then 0 else term 𝔞 T‖ ≤ 4 * ‖T‖ ^ 2 * M 𝔞 := by
      intro 𝔞
      split_ifs with h1𝔞
      · rw [norm_zero]; exact mul_nonneg (by positivity) (hM0 𝔞)
      · have hN : 2 ≤ Ideal.absNorm 𝔞.val := by
          have h0 : Ideal.absNorm 𝔞.val ≠ 0 := (Ideal.absNorm_pos_of_nonZeroDivisors 𝔞).ne'
          have h1' : Ideal.absNorm 𝔞.val ≠ 1 := fun h ↦ h1𝔞 (Subtype.ext (by
            rw [Ideal.absNorm_eq_one_iff.mp h, Submonoid.coe_one, Ideal.one_eq_top]))
          omega
        have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have hMa := hM τ 𝔞 (1 / 2) (by norm_num)
        rw [norm_div, norm_pow, hh] at hMa
        simp only [hterm]
        rw [norm_div, norm_pow]
        set N := Ideal.absNorm 𝔞.val
        set d := ‖τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)‖
        have hTn : ‖T‖ ^ N ≤ 4 * ‖T‖ ^ 2 * (1 / 2 : ℝ) ^ N := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hN
          rw [hj, pow_add, pow_add]
          have : ‖T‖ ^ j ≤ (1 / 2) ^ j := pow_le_pow_left₀ (norm_nonneg _) hT j
          nlinarith [pow_nonneg (norm_nonneg T) 2, pow_nonneg (norm_nonneg T) j]
        calc ‖T‖ ^ N / d ≤ 4 * ‖T‖ ^ 2 * (1 / 2 : ℝ) ^ N / d :=
              div_le_div_of_nonneg_right hTn (norm_nonneg _)
          _ = 4 * ‖T‖ ^ 2 * ((1 / 2 : ℝ) ^ N / d) := by ring
          _ ≤ 4 * ‖T‖ ^ 2 * M 𝔞 := mul_le_mul_of_nonneg_left hMa (by positivity)
    calc ‖∑' 𝔞, if 𝔞 = 1 then 0 else term 𝔞 T‖
        ≤ ∑' 𝔞, 4 * ‖T‖ ^ 2 * M 𝔞 :=
          tsum_of_norm_bounded (hMs.mul_left _).hasSum hle
      _ = K * ‖T‖ ^ 2 := by rw [tsum_mul_left, mul_comm]; ring
  refine ⟨min (1 / 2) (1 / (‖a‖ * (K + 1))), lt_min (by norm_num) (by
    have := norm_pos_iff.mpr ha; positivity), min_le_left _ _, fun T hT0 hTδ ↦ ?_⟩
  intro hzero
  have hT := hbound T ((lt_of_lt_of_le hTδ (min_le_left _ _)).le)
  rw [hzero, zero_sub, norm_neg, norm_div] at hT
  have hapos := norm_pos_iff.mpr ha
  have hTpos := norm_pos_iff.mpr hT0
  have hTlt : ‖T‖ < 1 / (‖a‖ * (K + 1)) := lt_of_lt_of_le hTδ (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hTlt
  rw [div_le_iff₀ hapos] at hT
  nlinarith [mul_pos hTpos hTpos]

end MeromorphicHelpers

/-- Paper: Complete Example III.3.2.1.25, p. 294, (ADIII 11.1.18). On the punctured chart at an embedding `τ` the
function `T ↦ ℘_Λ(log ℓ_τ(T))` is meromorphic (and single-valued). -/
theorem punctured_weierstrassP_meromorphicOn {g : Ground F H} (c : CoherentGenerators g)
    {C q : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ) (L : PeriodPair)
    (hL₁ : L.ω₁ = Real.pi * I) (hL₂ : L.ω₂ = (Real.log q : ℂ)) :
    ∃ δ > 0, MeromorphicOn (fun T ↦ ℘[L] (Complex.log (archLog c τ T)))
      (Metric.ball 0 δ \ {0}) := by
  obtain ⟨δ, hδ, hδ2, hne⟩ := archLog_ne_zero_near c hC τ
  refine ⟨δ, hδ, fun T hT ↦ ?_⟩
  have hTn : ‖T‖ < δ := mem_ball_zero_iff.mp hT.1
  have hT0 : T ≠ 0 := hT.2
  have han : AnalyticAt ℂ (archLog c τ) T :=
    (archLog_differentiableOn c hC τ).analyticAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
  exact (wp_log_meromorphicAt L hL₁ hL₂ (hne T hT0 hTn)).comp_analyticAt han

/-- Paper: Complete Example III.3.2.1.25, p. 294. With `σ(A^×) = {±qⁿ}`, multiplication of `z` by a unit
translates `w = log z` by an element of `Λ` modulo `2πi`, so `z ↦ ℘_Λ(log z)` is unit-invariant. -/
theorem punctured_weierstrassP_unitInvariant (hF : Module.finrank ℚ F = 2) [IsTotallyReal F]
    (hh : NumberField.classNumber F = 1) (σ : F →+* ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hq : Set.range (fun u : (𝓞 F)ˣ ↦ σ ((u : 𝓞 F) : F)) =
      {x | ∃ n : ℤ, x = (q : ℂ) ^ n ∨ x = -(q : ℂ) ^ n})
    (L : PeriodPair) (hL₁ : L.ω₁ = Real.pi * I) (hL₂ : L.ω₂ = (Real.log q : ℂ))
    (u : (𝓞 F)ˣ) {z : ℂ} (hz : z ≠ 0) :
    ℘[L] (Complex.log (σ ((u : 𝓞 F) : F) * z)) = ℘[L] (Complex.log z) := by
  have hu : σ ((u : 𝓞 F) : F) ∈ Set.range (fun u : (𝓞 F)ˣ ↦ σ ((u : 𝓞 F) : F)) := ⟨u, rfl⟩
  rw [hq] at hu
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      σ ((u : 𝓞 F) : F) = exp (m * (Real.pi * I) + n * (Real.log q : ℂ)) := by
    simp only [exp_add, exp_intCast_mul, punct_exp_log_real hq0, exp_pi_mul_I]
    rcases hn with hn | hn
    · exact ⟨0, by rw [hn, zpow_zero, one_mul]⟩
    · exact ⟨1, by rw [hn, zpow_one, neg_one_mul]⟩
  have hne : σ ((u : 𝓞 F) : F) ≠ 0 := by rw [hm]; exact exp_ne_zero _
  obtain ⟨l, hl, hw⟩ := punct_shift hL₁ hL₂
    (show exp (log (σ ((u : 𝓞 F) : F) * z)) =
        exp (log z + (m * (Real.pi * I) + n * (Real.log q : ℂ))) by
      rw [exp_log (mul_ne_zero hne hz), exp_add, exp_log hz, ← hm, mul_comm])
  rw [hw, add_assoc]
  exact L.weierstrassP_add_coe _ ⟨_, add_mem (punct_mem_of_int hL₁ hL₂ m n) hl⟩

/-- Paper: Complete Example III.3.2.1.25, p. 294. The points `w` and `-w mod Λ` are exchanged by `z ↦ z⁻¹`;
they have the same `℘_Λ`-value and opposite `℘'_Λ`-values. -/
theorem punctured_inv {q : ℝ} (L : PeriodPair) (hL₁ : L.ω₁ = Real.pi * I)
    (hL₂ : L.ω₂ = (Real.log q : ℂ)) {z : ℂ} (hz : z ≠ 0) :
    ℘[L] (Complex.log z⁻¹) = ℘[L] (Complex.log z) ∧
      ℘'[L] (Complex.log z⁻¹) = -℘'[L] (Complex.log z) := by
  obtain ⟨l, hl, hw⟩ := punct_shift hL₁ hL₂
    (show exp (log z⁻¹) = exp (-log z) by
      rw [exp_log (inv_ne_zero hz), exp_neg, exp_log hz])
  rw [hw]
  exact ⟨(L.weierstrassP_add_coe _ ⟨l, hl⟩).trans (L.weierstrassP_neg _),
    (L.derivWeierstrassP_add_coe _ ⟨l, hl⟩).trans (L.derivWeierstrassP_neg _)⟩

section PuncturedOrbitHelpers

open Classical in
/-- Tau Ceti's affine coordinate is ℘'/2. Cancelling the factor 2 identifies
the fibres of the pair with those of the uniformization, also at infinity. -/
private theorem punct_coordinates_eq_iff (L : PeriodPair) (w w' : ℂ) :
    ((if w ∈ L.lattice then none else some (℘[L] w, ℘'[L] w)) =
      (if w' ∈ L.lattice then none else some (℘[L] w', ℘'[L] w'))) ↔
      w' - w ∈ L.lattice := by
  conv_rhs => rw [← L.weierstrassPoint_eq_weierstrassPoint_iff, eq_comm]
  by_cases hw : w ∈ L.lattice
  · rw [ite_eq_left hw, L.weierstrassPoint_of_mem hw]
    conv_rhs => rw [eq_comm, L.weierstrassPoint_eq_zero_iff]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun he ↦ by cases he) h
  by_cases hw' : w' ∈ L.lattice
  · rw [ite_eq_right hw, ite_eq_left hw', L.weierstrassPoint_of_mem hw', L.weierstrassPoint_eq_zero_iff]
    simp only [hw, reduceCtorEq]
  rw [ite_eq_right hw, ite_eq_right hw', Option.some.injEq, Prod.mk.injEq,
    L.weierstrassPoint_of_notMem hw, L.weierstrassPoint_of_notMem hw',
    WeierstrassCurve.Affine.Point.some.injEq, div_left_inj₀ two_ne_zero]

private theorem punct_period_iff {q : ℝ} (hq0 : 0 < q) (L : PeriodPair)
    (hL₁ : L.ω₁ = Real.pi * I) (hL₂ : L.ω₂ = (Real.log q : ℂ)) (w : ℂ) :
    w ∈ L.lattice ↔ ∃ n : ℤ, exp w = (q : ℂ) ^ n ∨ exp w = -(q : ℂ) ^ n := by
  have he (m n : ℤ) :
      exp (m * (Real.pi * I) + n * (Real.log q : ℂ)) = (-1 : ℂ) ^ m * (q : ℂ) ^ n := by
    rw [exp_add, exp_intCast_mul, exp_intCast_mul, exp_pi_mul_I, punct_exp_log_real hq0]
  constructor
  · intro hw
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp hw
    refine ⟨n, ?_⟩
    rw [hL₁, hL₂, he, neg_one_zpow_eq_ite]
    split_ifs
    · exact Or.inl (one_mul _)
    · exact Or.inr (neg_one_mul _)
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, exp w = exp (m * (Real.pi * I) + n * (Real.log q : ℂ)) := by
      rcases hn with hn | hn
      · exact ⟨0, by rw [he, zpow_zero, one_mul, hn]⟩
      · exact ⟨1, by rw [he, zpow_one, neg_one_mul, hn]⟩
    obtain ⟨l, hl, rfl⟩ := punct_shift hL₁ hL₂ hm
    exact add_mem (punct_mem_of_int hL₁ hL₂ m n) hl

end PuncturedOrbitHelpers

open Classical in
/-- Paper: Complete Example III.3.2.1.25, p. 294. The map to the elliptic curve `ℂ/Λ`, `z ↦ (℘_Λ(log z),
℘'_Λ(log z))` with poles sent to the identity (`none`), separates the unit orbits on `ℂ^×`. -/
theorem punctured_orbitMap_separates (hF : Module.finrank ℚ F = 2) [IsTotallyReal F]
    (hh : NumberField.classNumber F = 1) (σ : F →+* ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hq : Set.range (fun u : (𝓞 F)ˣ ↦ σ ((u : 𝓞 F) : F)) =
      {x | ∃ n : ℤ, x = (q : ℂ) ^ n ∨ x = -(q : ℂ) ^ n})
    (L : PeriodPair) (hL₁ : L.ω₁ = Real.pi * I) (hL₂ : L.ω₂ = (Real.log q : ℂ))
    {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    ((if Complex.log z ∈ L.lattice then none
        else some (℘[L] (Complex.log z), ℘'[L] (Complex.log z))) =
      (if Complex.log z' ∈ L.lattice then none
        else some (℘[L] (Complex.log z'), ℘'[L] (Complex.log z')))) ↔
      ∃ u : (𝓞 F)ˣ, z' = σ ((u : 𝓞 F) : F) * z := by
  rw [punct_coordinates_eq_iff, punct_period_iff hq0 L hL₁ hL₂, Complex.exp_sub,
    Complex.exp_log hz', Complex.exp_log hz]
  have hmem : z' / z ∈ Set.range (fun u : (𝓞 F)ˣ ↦ σ ((u : 𝓞 F) : F)) ↔
      ∃ n : ℤ, z' / z = (q : ℂ) ^ n ∨ z' / z = -(q : ℂ) ^ n := by
    rw [hq]
    rfl
  rw [← hmem]
  exact exists_congr fun u ↦ eq_comm.trans (div_eq_iff hz)

/-- Paper: Complete Example III.3.2.1.25, p. 294. Squaring identifies the curve with `ℂ^×/(q²)^ℤ`: the class of
`exp(2w)` in `ℂ^×/(q²)^ℤ` is trivial exactly when `w ∈ Λ`. -/
theorem punctured_tate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L : PeriodPair)
    (hL₁ : L.ω₁ = Real.pi * I) (hL₂ : L.ω₂ = (Real.log q : ℂ)) (w : ℂ) :
    (∃ n : ℤ, Complex.exp (2 * w) = (q : ℂ) ^ (2 * n)) ↔ w ∈ L.lattice := by
  have hpow : ∀ n : ℤ, (q : ℂ) ^ (2 * n) = exp (2 * (n * (Real.log q : ℂ))) := fun n ↦ by
    rw [← mul_assoc, show (2 : ℂ) * n = ((2 * n : ℤ) : ℂ) by push_cast; ring,
      exp_intCast_mul, punct_exp_log_real hq0]
  constructor
  · rintro ⟨n, hn⟩
    rw [hpow] at hn
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hn
    have : w = k * (Real.pi * I) + n * (Real.log q : ℂ) := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      rw [hk]; ring
    rw [this]
    exact punct_mem_of_int hL₁ hL₂ k n
  · intro hw
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp hw
    refine ⟨n, ?_⟩
    rw [hpow, hL₁, hL₂, exp_eq_exp_iff_exists_int]
    exact ⟨m, by ring⟩

/-- Paper: Complete Example III.3.2.1.25, p. 294. The `j`-invariant `1728 g₂³ / (g₂³ - 27 g₃²)` of `ℂ/Λ`, with
Mathlib's `g₂ = 60 G₄(Λ)` and `g₃ = 140 G₆(Λ)` (`PeriodPair.g₂`, `PeriodPair.g₃`), where
`G_k(Λ) = ∑_{0 ≠ λ ∈ Λ} λ^{-k}`. The denominator is the discriminant, nonzero for a lattice. -/
@[expose] def latticeJ (L : PeriodPair) : ℂ :=
  1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

/-- Paper: Complete Example III.3.2.1.25, p. 294. Since `q²` is algebraic, the `j`-invariant of `ℂ/Λ ≅ ℂ^×/(q²)^ℤ`
is transcendental.
Standard result: K. Barré-Sirieix, G. Diaz, F. Gramain, G. Philibert, "Une preuve de la
conjecture de Mahler–Manin", Invent. Math. 124 (1996), 1–9, Théorème (cited as [2] in ADIII):
for algebraic `0 < |q'| < 1`, `j(q')` is transcendental; here `q' = q²`. -/
public standard_result punctured_j_transcendental {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqalg : IsAlgebraic ℚ (q : ℂ)) (L : PeriodPair)
    (hL₁ : L.ω₁ = Real.pi * I) (hL₂ : L.ω₂ = (Real.log q : ℂ)) :
    Transcendental ℚ (latticeJ L)

end PuncturedChart

end Masullo.ADIII
