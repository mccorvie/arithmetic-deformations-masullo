module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_GeometricRight
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightMod3_Imports

/-!
# Split-point ratios on the Gaussian fibre at 3, modulo 3

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104. This is the finite-coefficient (`k = 1`)
form of the split-point ratio obstruction of `GaussianSplitPoint_Right`. The two
evaluations take values in `T₃ ⧸ (3)` instead of `T₃`. Then one needs only the first
finite stage of the right-hand leg, not the whole derived limit.

The argument runs as follows.
* `L₂ ⧸ (3)` is `LaurentSeries (ZMod 3)`, and `-1` is not a square there. Compare
  leading coefficients: `0² = 0` and `1² = 2² = 1 ≠ -1` in `ZMod 3`.
* The period map `L₂ → T₃ ⧸ (3)` vanishes only on `3 L₂`, since `L₂ ⧸ (3)` is a field and
  `T₃ ⧸ (3)` is nonzero (`periodMod3_nontrivial`). The latter holds because `T₃` maps to the
  fraction field of the tilt, sending `3` to `0` and `μ` to `ε - 1 ≠ 0`.
* The descent image of `1` is unimodular, as `1` is a basis element of `L₂[z]/(z² + 1)`. So
  one of its two coordinates survives modulo `3`. On that coordinate the ratio condition
  gives a square root of `-1` in `L₂ ⧸ (3)`, which is impossible.

The second half sets up the right-hand leg at level `1`.
* `splitEvalMod3` builds the mod-`3` split-point evaluation from any `ℤ₃`-linear functional on
  the first finite stage of the point model. It uses `splitPull`, the inverse of BMS 5.7 on
  the point, and the level-`1` projection.
* `splitEvalMod3_gaussianImage` computes it on a Betti class, as the level-`1` projection of the
  analytic pullback of the integral étale class along the split point.
  `projection_analyticMap_bettiSection` identifies that projection with the ordinary pullback of
  the attached rigid section (`IsBettiSection`).
* `no_gaussian_descent_of_point_values` proves the obstruction from two level-`1` point-value
  hypotheses on the right and the two ratio hypotheses on the q-side.

Two things are not constructed here. One is a canonical functional (constant `ℤ/3` sections on
the rigid point). The other is the point values themselves, which need the Artin and
field-change coordinates at the `ℂ`- and `ℂ₃`-points.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open scoped TensorProduct
open EtaleComparison

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "F₃" => LaurentSeries (ZMod 3)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance mod3DomainTwo : IsDomain B₂ :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (show (((2 : ℕ+) : ℕ) : ℤ) ≠ 0 from by decide))

section Reduction

/-- Reduction modulo `3` on `ℤ[1/2]`. -/
private def coeffMod3 : B₂ →+* ZMod 3 :=
  IsLocalization.lift (M := Submonoid.powers (((2 : ℕ+) : ℕ) : ℤ))
    (g := Int.castRingHom (ZMod 3))
    (by
      rintro ⟨_, n, rfl⟩
      simp only [map_pow, eq_intCast, PNat.val_ofNat, Nat.cast_ofNat]
      exact (show IsUnit (2 : ZMod 3) from ⟨⟨2, 2, by decide, by decide⟩, rfl⟩).pow n)

private theorem coeffMod3_algebraMap (n : ℤ) : coeffMod3 (algebraMap ℤ B₂ n) = n :=
  (IsLocalization.lift_eq _ n).trans (eq_intCast _ n)

private theorem algebraMap_injective_two : Function.Injective (algebraMap ℤ B₂) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (show (((2 : ℕ+) : ℕ) : ℤ) ≠ 0 from by decide))

private theorem three_ne_zero_two : (3 : B₂) ≠ 0 := by
  intro h
  have h' : algebraMap ℤ B₂ 3 = algebraMap ℤ B₂ 0 := by rw [map_ofNat, h, map_zero]
  exact absurd (algebraMap_injective_two h') (by decide)

private theorem coeffMod3_eq_zero {b : B₂} (h : coeffMod3 b = 0) : ∃ c : B₂, b = 3 * c := by
  obtain ⟨⟨n, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (((2 : ℕ+) : ℕ) : ℤ)) b
  have hn : (n : ZMod 3) = 0 := by
    have hc := congrArg coeffMod3 hs
    rwa [map_mul, h, zero_mul, coeffMod3_algebraMap, eq_comm] at hc
  obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn
  obtain ⟨u, hu⟩ := IsLocalization.map_units B₂ s
  refine ⟨algebraMap ℤ B₂ m * ↑u⁻¹, ?_⟩
  calc b = b * algebraMap ℤ B₂ s * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    _ = 3 * (algebraMap ℤ B₂ m * ↑u⁻¹) := by
      simp only at hs
      rw [hs, map_mul, mul_assoc, Nat.cast_ofNat, map_ofNat]

/-- Reduction modulo `3` on `LaurentSeries ℤ[1/2]`. -/
private def reduce : L₂ →+* F₃ := HahnSeries.mapRingHom coeffMod3

private theorem reduce_eq_zero {x : L₂} (h : reduce x = 0) : ∃ y : L₂, x = 3 * y := by
  have hc (n : ℤ) : ∃ c : B₂, x.coeff n = 3 * c := by
    apply coeffMod3_eq_zero
    have hn := congrArg (fun y : F₃ ↦ y.coeff n) h
    simpa only [reduce, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_zero] using hn
  choose c hc using hc
  have hsupp : Function.support c ⊆ x.support := fun n hn hx ↦
    hn ((mul_eq_zero.mp ((hc n).symm.trans hx)).resolve_left three_ne_zero_two)
  refine ⟨⟨c, x.isPWO_support.mono hsupp⟩, ?_⟩
  ext n
  rw [hc n, show (3 : L₂) = HahnSeries.C (3 : B₂) from (map_ofNat _ 3).symm,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- The lift of a residue to `ℤ[1/2]` by its least nonnegative representative. -/
private def liftMod3 : ZeroHom (ZMod 3) B₂ where
  toFun a := (a.val : B₂)
  map_zero' := by rw [ZMod.val_zero, Nat.cast_zero]

private theorem reduce_surjective (y : F₃) : ∃ x : L₂, reduce x = y := by
  refine ⟨y.map liftMod3, ?_⟩
  ext n
  simp only [reduce, HahnSeries.coeff_mapRingHom, HahnSeries.map_coeff]
  change coeffMod3 ((y.coeff n).val : B₂) = y.coeff n
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- The coefficient of a square at twice a lower bound of the order is a square. -/
private theorem coeff_square {R : Type} [CommRing R] [NoZeroDivisors R]
    (x : HahnSeries ℤ R) {m : ℤ} (hm : m ≤ x.order) :
    ∃ t : R, (x * x).coeff (m + m) = t * t := by
  rcases hm.lt_or_eq with hm | rfl
  · refine ⟨0, ?_⟩
    rw [mul_zero]
    by_cases hx : x = 0
    · rw [hx, mul_zero, HahnSeries.coeff_zero]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have hl : x.leadingCoeff * x.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hx)
    rw [HahnSeries.order_mul_of_ne_zero hl]
    exact add_lt_add hm hm
  · exact ⟨x.leadingCoeff, HahnSeries.coeff_mul_order_add_order x x⟩

private theorem hahn_squares_left {R : Type} [CommRing R] [NoZeroDivisors R]
    (hR : ∀ a b : R, a * a + b * b = 0 → a = 0) {c d : HahnSeries ℤ R}
    (h : c * c + d * d = 0) (hcd : c.order ≤ d.order) : c = 0 := by
  obtain ⟨t, ht⟩ := coeff_square d hcd
  have hc := congrArg (fun y : HahnSeries ℤ R ↦ y.coeff (c.order + c.order)) h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_mul_order_add_order, ht,
    HahnSeries.coeff_zero] at hc
  exact HahnSeries.leadingCoeff_eq_zero.mp (hR _ _ hc)

/-- In `LaurentSeries (ZMod 3)` a sum of two squares vanishes only when the first term does,
since `-1` is not a square in `ZMod 3`. -/
private theorem mod3_squares {c d : F₃} (h : c * c + d * d = 0) : c = 0 := by
  have hR : ∀ a b : ZMod 3, a * a + b * b = 0 → a = 0 := by decide
  have h' : d * d + c * c = 0 := (add_comm _ _).trans h
  rcases le_total c.order d.order with hcd | hdc
  · exact hahn_squares_left hR h hcd
  · have hd := hahn_squares_left hR h' hdc
    rw [hd, mul_zero, add_zero] at h
    exact mul_self_eq_zero.mp h

end Reduction

section Coordinate

/-- The constant section `1` of `L₂[z]/(z² + 1)` is part of a basis, so some `L₂`-linear
functional sends it to `1`. -/
private theorem exists_coord_one : ∃ c : G(L₂) →ₗ[L₂] L₂, c 1 = 1 := by
  have hm : (Polynomial.X ^ 2 + 1 : Polynomial L₂).Monic := by
    simpa only [map_one] using Polynomial.monic_X_pow_add_C (1 : L₂) two_ne_zero
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial L₂).natDegree = 2 := by
    simpa only [map_one] using (Polynomial.natDegree_X_pow_add_C (r := (1 : L₂)) (n := 2))
  let pb := AdjoinRoot.powerBasis' hm
  have h0 : 0 < pb.dim := by
    rw [AdjoinRoot.powerBasis'_dim, hd]
    exact two_pos
  refine ⟨pb.basis.coord ⟨0, h0⟩, ?_⟩
  have hb : pb.basis ⟨0, h0⟩ = 1 := by rw [PowerBasis.basis_eq_pow, pow_zero]
  rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

end Coordinate

local instance mod3PrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)

local instance mod3W : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local notation "red(" x ")" => Ideal.Quotient.mk (Ideal.span {(3 : T₃)}) (d.toTp x)
local instance mod3Period : Algebra L₂ T₃ := d.toTp.toAlgebra

section Nontrivial

open Masullo.ADII.Scholze

local notation "Tilt" => PreTilt (valuationRing ℂ_[3]) 3

/-- `3` is not a unit in the localized period ring: reducing Witt vectors to their constant
coefficient and inverting `μ` gives a map to the fraction field of the tilt that kills `3`. -/
theorem periodMod3_nontrivial : Nontrivial M₃ := by
  let := d.nonunit
  have hv : (NormedField.valuation (K := ℂ_[3])).Integers (valuationRing ℂ_[3]) :=
    Valuation.integer.integers (NormedField.valuation (K := ℂ_[3]))
  have : IsDomain Tilt := PreTilt.isDomain ℂ_[3] _ _ hv 3
  let g : d.W →+* FractionRing Tilt :=
    (algebraMap Tilt (FractionRing Tilt)).comp
      (WittVector.constantCoeff : WittVector 3 Tilt →+* Tilt)
  have hε : d.ε ≠ 1 := fun he ↦ d.hε.2 (by rw [he, map_one, map_one])
  have hμ : g d.μ = algebraMap Tilt (FractionRing Tilt) (d.ε - 1) := by
    change algebraMap Tilt (FractionRing Tilt)
      (WittVector.constantCoeff (WittVector.teichmuller 3 d.ε - 1)) = _
    rw [map_sub, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  have hg : IsUnit (g d.μ) := by
    rw [hμ, isUnit_iff_ne_zero, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact sub_ne_zero.mpr hε
  let χ : T₃ →+* FractionRing Tilt := IsLocalization.Away.lift d.μ hg
  have h3 : χ 3 = 0 := by
    rw [map_ofNat, ← map_ofNat (algebraMap Tilt (FractionRing Tilt)) 3]
    rw [show (3 : Tilt) = ((three).val : Tilt) from rfl, CharP.cast_eq_zero, map_zero]
  apply Ideal.Quotient.nontrivial_iff.mpr
  rw [ne_eq, Ideal.span_singleton_eq_top]
  intro hu
  have h := hu.map χ
  rw [h3] at h
  exact not_isUnit_zero h

end Nontrivial

section Ratios

/-- The period map modulo `3` vanishes only on `3 L₂`: `L₂ ⧸ (3)` is a field and
`T₃ ⧸ (3)` is nonzero. -/
private theorem reduce_of_red_eq_zero {w : L₂} (h : red(w) = 0) : reduce w = 0 := by
  have := periodMod3_nontrivial d
  by_contra hw
  obtain ⟨t, ht⟩ := reduce_surjective (reduce w)⁻¹
  have h1 : reduce (w * t - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ht, mul_inv_cancel₀ hw, sub_self]
  obtain ⟨s, hs⟩ := reduce_eq_zero h1
  have h2 := congrArg (fun x : L₂ ↦ red(x)) hs
  simp only [map_sub, map_mul, map_one, h, zero_mul, zero_sub] at h2
  have h3 : red((3 : L₂)) = 0 := by
    rw [map_ofNat d.toTp, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h3, zero_mul, neg_eq_zero] at h2
  exact one_ne_zero h2

/-- On one Betti coordinate, the mod-`3` ratio conditions force the coordinate of the descent
image of `1` to vanish modulo `3`. -/
private theorem coordinate_mod3 {H : Type*} (img : V₀ → H) (qimg : Q₀ → H)
    (pr : L₂ × L₂ →ₗ[L₂] L₂) (eval : H → M₃)
    (hr : ∃ u : M₃ˣ, ∀ v : V₀, eval (img v) = (u : M₃) * red(pr (gaussianV v)))
    (hq : ∃ I : M₃, I * I = -1 ∧ eval (qimg gaussianZ) = I * eval (qimg gaussianQOne))
    (a : Q₀ ≃ₗ[L₂] V₀) (ha : ∀ x : Q₀, img (a x) = qimg x) :
    reduce (pr (gaussianV (a gaussianQOne))) = 0 := by
  obtain ⟨u, hr⟩ := hr
  obtain ⟨I, hI, hq⟩ := hq
  rw [← ha, ← ha, hr, hr] at hq
  set x := pr (gaussianV (a gaussianQOne))
  set y := pr (gaussianV (a gaussianZ))
  have hw : red(y) = I * red(x) := by
    apply (Units.mul_right_inj u).mp
    rw [hq, ← mul_assoc, ← mul_assoc, mul_comm I]
  have hs : red(x * x + y * y) = 0 := by
    rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, hw]
    calc red(x) * red(x) + I * red(x) * (I * red(x))
        = (I * I + 1) * (red(x) * red(x)) := by ring
      _ = 0 := by rw [hI, neg_add_cancel, zero_mul]
  have hz := reduce_of_red_eq_zero d hs
  rw [map_add, map_mul, map_mul] at hz
  exact mod3_squares hz

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The split-point ratio obstruction modulo `3`, for
arbitrary maps `img : V₀ → H` and `qimg : Q₀ → H` into a common target, with arbitrary
evaluations `eval₁ eval₂ : H → T₃ ⧸ (3)` (linearity is not used). On `img`, `eval_k` must be
a unit multiple of the reduction of the `k`-th Betti coordinate. On `qimg`, `eval_k` must
send `z` to a square root of `-1` times `1`. Then no `L₂`-linear descent `a : Q₀ ≃ V₀` with
`img ∘ a = qimg` exists. -/
theorem no_descent_of_mod3_ratios {H : Type*} (img : V₀ → H) (qimg : Q₀ → H)
    (eval₁ eval₂ : H → M₃)
    (hr₁ : ∃ u₁ : M₃ˣ, ∀ v : V₀, eval₁ (img v) = (u₁ : M₃) * red((gaussianV v).1))
    (hr₂ : ∃ u₂ : M₃ˣ, ∀ v : V₀, eval₂ (img v) = (u₂ : M₃) * red((gaussianV v).2))
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧ eval₁ (qimg gaussianZ) = I₁ * eval₁ (qimg gaussianQOne))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧ eval₂ (qimg gaussianZ) = I₂ * eval₂ (qimg gaussianQOne)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, img (a x) = qimg x := by
  rintro ⟨a, ha⟩
  have h₁ := coordinate_mod3 d img qimg (LinearMap.fst L₂ L₂ L₂) eval₁ hr₁ hq₁ a ha
  have h₂ := coordinate_mod3 d img qimg (LinearMap.snd L₂ L₂ L₂) eval₂ hr₂ hq₂ a ha
  obtain ⟨c, hc⟩ := exists_coord_one
  let l : L₂ × L₂ →ₗ[L₂] L₂ :=
    c ∘ₗ gaussianQ.toLinearMap ∘ₗ a.symm.toLinearMap ∘ₗ gaussianV.symm.toLinearMap
  have hl : l (gaussianV (a gaussianQOne)) = 1 := by
    simp only [l, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      gaussianQ_one, hc]
  have hsplit (x : L₂ × L₂) : l x = x.1 * l (1, 0) + x.2 * l (0, 1) := by
    conv_lhs => rw [show x = x.1 • ((1 : L₂), (0 : L₂)) + x.2 • ((0 : L₂), (1 : L₂)) by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h := congrArg reduce (hl.symm.trans (hsplit _))
  rw [map_one, map_add, map_mul, map_mul] at h
  change (1 : F₃) = reduce (LinearMap.fst L₂ L₂ L₂ (gaussianV (a gaussianQOne))) * _ +
    reduce (LinearMap.snd L₂ L₂ L₂ (gaussianV (a gaussianQOne))) * _ at h
  rw [h₁, h₂, zero_mul, zero_mul, add_zero] at h
  exact one_ne_zero h

end Ratios

local notation "H₀" => formalH d gaussian.hom gs gp 0
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0

section Formal

variable (R : Realization d) (e : Embeddings three)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. Take two `T₃`-linear evaluations of degree-zero
formal cohomology with values in `T₃ ⧸ (3)`. Suppose that on the Betti leg they are unit
multiples of the reductions of the two Betti coordinates, and that on the q-side each sends
`z` to a square root of `-1` times `1`. Then the q-map admits no `L₂`-linear descent. The
units and the square roots are arbitrary; no sign is fixed. -/
theorem no_gaussian_descent_of_mod3_ratios (q : LocalizedQ d)
    (eval₁ eval₂ : H₀ →ₗ[T₃] M₃)
    (hr₁ : ∃ u₁ : M₃ˣ, ∀ v : V₀,
      eval₁ (gaussianImage d R e v) = (u₁ : M₃) * red((gaussianV v).1))
    (hr₂ : ∃ u₂ : M₃ˣ, ∀ v : V₀,
      eval₂ (gaussianImage d R e v) = (u₂ : M₃) * red((gaussianV v).2))
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      eval₁ (βQ(q) (1 ⊗ₜ gaussianZ)) = I₁ * eval₁ (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      eval₂ (βQ(q) (1 ⊗ₜ gaussianZ)) = I₂ * eval₂ (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, gaussianImage d R e (a x) = βQ(q) (1 ⊗ₜ x) :=
  no_descent_of_mod3_ratios d (gaussianImage d R e) (fun x ↦ βQ(q) (1 ⊗ₜ x)) eval₁ eval₂
    hr₁ hr₂ hq₁ hq₂

end Formal

section Abstract

/-- Evaluating the `A`-linear extension of `g` on the scalar extension of `f` at `1 ⊗ y`. -/
private theorem lift_baseChange_one {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [Module A P] [IsScalarTower R A P] (g : N →ₗ[R] P) (f : M →ₗ[R] N) (y : M) :
    (g.liftBaseChange A) (f.baseChange A ((1 : A) ⊗ₜ[R] y)) = g (f y) := by
  rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]

end Abstract

section BettiSections

open CategoryTheory CategoryTheory.Abelian Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage
open Masullo.ADI.Scholze
open scoped NormedField Valued

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

variable {p : Nat.Primes} [Fact p.val.Prime] (dp : PeriodData 2 p)

local notation "AbP" => (AddCommGrpCat : Type 2)
local notation "SecP(" D "," k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J (rigidChart dp D)) AbP) (op (Chart.T (rigidChart dp D))))
  (Functor.obj (constantSheaf (Chart.J (rigidChart dp D)) AbP) (coefficients p k))

/-- The level-`k` rigid section `x` of the model of the Gaussian scheme is attached to the
Betti class `b`: its generic pullback is the analytified level-`k` class of the integral étale
class that corresponds to `b` under the integral étale–Betti comparison. -/
@[expose] def IsBettiSection (e : Embeddings p) (k : ℕ) (b : bettiCoh gaussian.hom 0)
    (x : (SecP(model dp gaussian.hom gs, k) : AbP)) : Prop :=
  letI : IsProper gaussian.hom := gp
  letI := properStructure dp gaussian.hom gp
  (genericChart dp (model dp gaussian.hom gs)).readZero (coefficients p k)
      (finiteMap dp gaussian.hom gs k 0 (actualPi p gaussian.hom 0 k
        ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b)))) =
    (rigidChart dp (model dp gaussian.hom gs)).pullSection
      (genericChart dp (model dp gaussian.hom gs))
      (ModelCover.properGenericIso (model dp gaussian.hom gs)).inv (coefficients p k) x

/-- Every Betti class has an attached level-`k` rigid section. -/
theorem exists_isBettiSection (e : Embeddings p) (k : ℕ) (b : bettiCoh gaussian.hom 0) :
    ∃ x, IsBettiSection dp e k b x := by
  have : IsProper gaussian.hom := gp
  have := properStructure dp gaussian.hom gp
  obtain ⟨x, hx⟩ := (stageSection_bijective dp gaussian.hom gs k).2
    (projection dp (model dp gaussian.hom gs) 0 k (etaleToIntegral dp gaussian.hom gs
      (unconditionalRealization dp) gp 0 ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))
  exact ⟨x, (projection_etaleToIntegral_zero_iff dp gaussian.hom gs gp k _ x).mp hx.symm⟩

/-- Paper: Complete I.3.5.3.2, p. 103. At level `k` and in degree zero, the analytic pullback,
along any model morphism into the model of the Gaussian scheme, of the integral étale class of a
Betti class `b` is the class of the ordinary pullback of the attached rigid section. -/
theorem projection_analyticMap_bettiSection {Y : AlgebraicGeometry.Scheme.{0}}
    {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo dp).C])} (D : ModelCover a)
    (f : Y ⟶ Limits.pullback gaussian.hom (base dp)) (hf : f ≫ structureMap dp gaussian.hom = a)
    (e : Embeddings p) (k : ℕ) (b : bettiCoh gaussian.hom 0)
    (x : (SecP(model dp gaussian.hom gs, k) : AbP)) (hx : IsBettiSection dp e k b x) :
    letI := properStructure dp gaussian.hom gp
    projection dp D 0 k (analyticMap dp D (model dp gaussian.hom gs) f hf 0
        (etaleToIntegral dp gaussian.hom gs (unconditionalRealization dp) gp 0
          ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b)))) =
      chartSection dp D k ((rigidChart dp (model dp gaussian.hom gs)).pullSection (rigidChart dp D)
        (D.map (model dp gaussian.hom gs) Side.formal f hf) (coefficients p k) x) :=
  projection_analyticMap_etaleToIntegral dp D gaussian.hom gs gp f hf k _ x hx

end BettiSections

section PointEvaluation

open CategoryTheory CategoryTheory.Abelian Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage
open Masullo.ADI.Scholze
open scoped NormedField Valued

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local instance mod3PadicT : Algebra ℤ_[3] T₃ := (ProperBeta.padicScalars d).toAlgebra
local notation "O₃" => 𝒪[ℂ_[3]]
local notation "P₃" => pointModel (cyclo d)
local notation "M(" g ")" => model d g gs
local notation "St₃" => stage d (pointModel (cyclo d)) 0 1
/-- `gaussianImage_def`, restated with the instances of this file. -/
private theorem image_def (R : Realization d) (e : Embeddings three) (x : V₀) :
    gaussianImage d R e x = bettiToFormal d gaussian.hom gs R e gp 0 (1 ⊗ₜ[L₂] x) :=
  gaussianImage_def d R e x

/-- `splitPull_analyticToFormalOf`, restated with the instances of this file. -/
private theorem pull_analyticToFormal (r : O₃) (hr : r ^ 2 + 1 = 0)
    (x : T₃ ⊗[ℤ_[3]] integralH d gaussian.hom gs 0) :
    have := properStructure d gaussian.hom gp
    have := smoothStructure d gaussian.hom gs
    splitPull d r hr ((analyticToFormalOf d (model d gaussian.hom gs) (arithmeticWitt d gaussian.hom gs gp) 0).hom x) =
      (analyticToFormalOf d (pointModel (cyclo d)) (valuationPointWitt d (pointModel (cyclo d))) 0).hom
        ((analyticMap d (pointModel (cyclo d)) (model d gaussian.hom gs) (splitPoint d r hr)
          (splitPoint_over d r hr) 0).hom.baseChange T₃ x) :=
  splitPull_analyticToFormalOf d r hr x


/-- Paper: Complete I.3.5.3.2 c5, p. 104. The mod-`3` evaluation at the split point with
coordinate `r`, attached to a `ℤ₃`-linear functional `lam` on the first finite stage of the
point. Pull back along the split point, invert BMS 5.7 on the point, project to level `1`,
apply `lam` and extend `T₃`-linearly. No derived-limit `H⁰` of the point is used. -/
def splitEvalMod3 (lam : St₃ →ₗ[ℤ_[3]] M₃) (r : O₃) (hr : r ^ 2 + 1 = 0) : H₀ →ₗ[T₃] M₃ :=
  (lam ∘ₗ (projection d P₃ 0 1).hom).liftBaseChange T₃ ∘ₗ
    (analyticToFormalOf d P₃ (valuationPointWitt d P₃) 0).inv.hom ∘ₗ splitPull d r hr

/-- `splitEvalMod3`, unfolded on an element: the level-`1` evaluation of the split pullback. -/
theorem splitEvalMod3_apply_of (lam : St₃ →ₗ[ℤ_[3]] M₃) (r : O₃) (hr : r ^ 2 + 1 = 0) (x : H₀) :
    splitEvalMod3 d lam r hr x =
      (lam ∘ₗ (projection d P₃ 0 1).hom).liftBaseChange T₃
        ((analyticToFormalOf d P₃ (valuationPointWitt d P₃) 0).inv.hom (splitPull d r hr x)) := by
  rfl

/-- `splitEvalMod3`, unfolded on an element: the level-`1` evaluation of the split pullback. -/
theorem splitEvalMod3_apply (lam : St₃ →ₗ[ℤ_[3]] M₃) (r : O₃) (hr : r ^ 2 + 1 = 0) (x : H₀) :
    splitEvalMod3 d lam r hr x =
      (lam ∘ₗ (projection d P₃ 0 1).hom).liftBaseChange T₃
        ((analyticToFormal d P₃ 0).inv.hom (splitPull d r hr x)) := by
  rw [analyticToFormal_eq_of d P₃ (valuationPointWitt d P₃)]
  rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BMS Theorem 5.7. On a pure Betti class `b`, the mod-`3`
split-point evaluation is `lam` applied to the level-`1` projection of the analytic pullback,
along the split point, of the integral étale class of `b`. By
`projection_analyticMap_bettiSection` that projection is the class of the ordinary pullback of
the attached rigid section along the rigid chart map of the split point. -/
theorem splitEvalMod3_gaussianImage (e : Embeddings three) (lam : St₃ →ₗ[ℤ_[3]] M₃) (r : O₃)
    (hr : r ^ 2 + 1 = 0) (b : bettiCoh gaussian.hom 0) :
    have := properStructure d gaussian.hom gp
    splitEvalMod3 d lam r hr (gaussianImage d (unconditionalRealization d) e (1 ⊗ₜ[ℤ] b)) =
      lam (projection d P₃ 0 1 (analyticMap d P₃ M(gaussian.hom) (splitPoint d r hr)
        (splitPoint_over d r hr) 0 (etaleToIntegral d gaussian.hom gs (unconditionalRealization d)
          gp 0 ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))) := by
  intro hP
  have := smoothStructure d gaussian.hom gs
  erw [image_def, bettiToFormal_apply d gaussian.hom gs _ e gp 0,
    etaleToBetti_symm_tmul d gaussian.hom gs e gp 0,
    etaleToFormalLocalized_apply d gaussian.hom gs _ gp 0,
    LinearEquiv.baseChange_tmul, modelIso_apply_arithmetic d gaussian.hom gs gp 0]
  simp only [splitEvalMod3]
  erw [LinearMap.comp_apply, LinearMap.comp_apply, pull_analyticToFormal d r hr]
  have hinv (w : T₃ ⊗[ℤ_[3]] analyticH d P₃ 0) :
      (analyticToFormalOf d P₃ (valuationPointWitt d P₃) 0).inv.hom ((analyticToFormalOf d P₃ (valuationPointWitt d P₃) 0).hom w) = w :=
    congrArg (fun f ↦ ModuleCat.Hom.hom f w) (analyticToFormalOf d P₃ (valuationPointWitt d P₃) 0).hom_inv_id
  rw [hinv]
  exact lift_baseChange_one _ _ _

/-- A ratio condition for a `T₃`-linear evaluation holds on all of `V₀` once it holds on the
pure Betti classes `1 ⊗ b`, for any additive map `img` that is `L₂`-semilinear in this sense. -/
private theorem ratio_of_tmul {Hm : Type*} [AddCommGroup Hm] [Module T₃ Hm] (img : V₀ → Hm)
    (himg : ∀ (a : L₂) (b : bettiCoh gaussian.hom 0),
      img (a ⊗ₜ[ℤ] b) = d.toTp a • img ((1 : L₂) ⊗ₜ[ℤ] b))
    (hadd : ∀ x y : V₀, img (x + y) = img x + img y)
    (eval : Hm →ₗ[T₃] M₃) (pr : L₂ × L₂ →ₗ[L₂] L₂) (u : M₃)
    (hb : ∀ b : bettiCoh gaussian.hom 0,
      eval (img (1 ⊗ₜ[ℤ] b)) = u * red(pr (gaussianV (1 ⊗ₜ[ℤ] b))))
    (v : V₀) : eval (img v) = u * red(pr (gaussianV v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    have hv : gaussianV (a ⊗ₜ[ℤ] b : V₀) = a • gaussianV ((1 : L₂) ⊗ₜ[ℤ] b : V₀) := by
      rw [gaussianV_tmul, gaussianV_tmul, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
      refine Prod.ext ?_ ?_ <;> simp only [zsmul_eq_mul, mul_one] <;> ring
    have hs (c : T₃) (m : M₃) : c • m = Ideal.Quotient.mk (Ideal.span {(3 : T₃)}) c * m := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    erw [himg, map_smul, hs, hb, hv, map_smul, smul_eq_mul, map_mul, map_mul]
    ring
  | add x y hx hy =>
    have hv : gaussianV (x + y) = gaussianV x + gaussianV y := map_add _ _ _
    erw [hadd, map_add, hx, hy, hv]
    simp only [map_add, mul_add]

private theorem image_tmul (R : Realization d) (e : Embeddings three) (a : L₂)
    (b : bettiCoh gaussian.hom 0) :
    gaussianImage d R e (a ⊗ₜ[ℤ] b) = d.toTp a • gaussianImage d R e ((1 : L₂) ⊗ₜ[ℤ] b) := by
  have h2 : (1 : T₃) ⊗ₜ[L₂] (a ⊗ₜ[ℤ] b : V₀) =
      d.toTp a • ((1 : T₃) ⊗ₜ[L₂] ((1 : L₂) ⊗ₜ[ℤ] b : V₀)) := by
    have h1 : (a ⊗ₜ[ℤ] b : V₀) = a • ((1 : L₂) ⊗ₜ[ℤ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    congr 1
  exact (image_def d R e _).trans ((congrArg (bettiToFormal d gaussian.hom gs R e gp 0) h2).trans
    ((map_smul _ _ _).trans (congrArg _ (image_def d R e _).symm)))

private theorem image_add (R : Realization d) (e : Embeddings three) (x y : V₀) :
    gaussianImage d R e (x + y) = gaussianImage d R e x + gaussianImage d R e y :=
  (image_def d R e _).trans ((congrArg (bettiToFormal d gaussian.hom gs R e gp 0)
    (TensorProduct.tmul_add _ _ _)).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (image_def d R e x).symm (image_def d R e y).symm)))

/-- The coordinate `-integralRoot e` of the second split point is a root of `X² + 1`. -/
theorem neg_integralRoot_sq (e : Embeddings three) : (-integralRoot e) ^ 2 + 1 = 0 := by
  rw [neg_sq]
  exact integralRoot_sq e

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The descent obstruction with the right-hand leg
reduced to level-`1` point values. Take `ℤ₃`-linear functionals `lam₁`, `lam₂` on the first
finite stage of the point. Suppose that `lam₁` (resp. `lam₂`) sends the level-`1` projection of
the analytic pullback, along the split point with coordinate `integralRoot e`
(resp. `-integralRoot e`), of the integral étale class of each Betti class `b` to a fixed unit
times the reduction of the first (resp. second) Betti coordinate of `b`. Suppose also that on the
q-side each mod-`3` split-point evaluation sends `z` to a square root of `-1` times `1`. Then the
q-map admits no `L₂`-linear descent. -/
theorem no_gaussian_descent_of_point_values (e : Embeddings three) (q : LocalizedQ d)
    (lam₁ lam₂ : St₃ →ₗ[ℤ_[3]] M₃)
    (hval₁ : have := properStructure d gaussian.hom gp
      ∃ u₁ : M₃ˣ, ∀ b : bettiCoh gaussian.hom 0,
        lam₁ (projection d P₃ 0 1 (analyticMap d P₃ M(gaussian.hom)
          (splitPoint d (integralRoot e) (integralRoot_sq e)) (splitPoint_over d _ _) 0
          (etaleToIntegral d gaussian.hom gs (unconditionalRealization d) gp 0
            ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))) =
          (u₁ : M₃) * red((gaussianV (1 ⊗ₜ[ℤ] b)).1))
    (hval₂ : have := properStructure d gaussian.hom gp
      ∃ u₂ : M₃ˣ, ∀ b : bettiCoh gaussian.hom 0,
        lam₂ (projection d P₃ 0 1 (analyticMap d P₃ M(gaussian.hom)
          (splitPoint d (-integralRoot e) (neg_integralRoot_sq e)) (splitPoint_over d _ _) 0
          (etaleToIntegral d gaussian.hom gs (unconditionalRealization d) gp 0
            ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))) =
          (u₂ : M₃) * red((gaussianV (1 ⊗ₜ[ℤ] b)).2))
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      splitEvalMod3 d lam₁ (integralRoot e) (integralRoot_sq e) (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₁ * splitEvalMod3 d lam₁ (integralRoot e) (integralRoot_sq e)
          (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      splitEvalMod3 d lam₂ (-integralRoot e) (neg_integralRoot_sq e)
          (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₂ * splitEvalMod3 d lam₂ (-integralRoot e) (neg_integralRoot_sq e)
          (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) = βQ(q) (1 ⊗ₜ x) := by
  obtain ⟨u₁, h₁⟩ := hval₁
  obtain ⟨u₂, h₂⟩ := hval₂
  refine no_gaussian_descent_of_mod3_ratios d (unconditionalRealization d) e q _ _
    ⟨u₁, ratio_of_tmul d _ (image_tmul d _ e) (image_add d _ e) _ (LinearMap.fst L₂ L₂ L₂) _
      fun b ↦ ?_⟩
    ⟨u₂, ratio_of_tmul d _ (image_tmul d _ e) (image_add d _ e) _ (LinearMap.snd L₂ L₂ L₂) _
      fun b ↦ ?_⟩ hq₁ hq₂
  · exact (splitEvalMod3_gaussianImage d e lam₁ _ _ b).trans (h₁ b)
  · exact (splitEvalMod3_gaussianImage d e lam₂ _ _ b).trans (h₂ b)

end PointEvaluation

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
