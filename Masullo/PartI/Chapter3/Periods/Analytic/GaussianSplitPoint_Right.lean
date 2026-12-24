module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg

/-!
# Split-point ratios on the Gaussian fibre at 3

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104. Over `𝒪[ℂ₃]` the Gaussian scheme
`Spec ℤ[1/2][i]` splits into two points, one for each square root of `-1`.
Take a `T₃`-linear evaluation on the degree-zero formal cohomology for each point.
Suppose that on the right-hand (Betti) leg each evaluation is a unit multiple of
one Betti coordinate, and that on the q-side it sends the class of `z` to a square
root of `-1` times the class of `1`. Then no `L₂`-linear descent of the q-map exists.

No sign of the unit multiples is needed. The argument is that a sum of two squares
vanishes in `LaurentSeries ℤ[1/2]` only when both terms vanish.

We also record the Betti-coordinate evaluations `bettiEval₁` and `bettiEval₂`. Every unit
multiple of them satisfies the right-hand ratio conditions.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open scoped TensorProduct
open EtaleComparison

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance splitDomainTwo : IsDomain B₂ :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (show (((2 : ℕ+) : ℕ) : ℤ) ≠ 0 from by decide))

section Squares

/-- The rational values of `ℤ[1/2]`. -/
private def toRat : B₂ →+* ℚ :=
  IsLocalization.lift (M := Submonoid.powers (((2 : ℕ+) : ℕ) : ℤ)) (g := Int.castRingHom ℚ)
    (by
      rintro ⟨_, n, rfl⟩
      simp only [map_pow, eq_intCast, PNat.val_ofNat, Nat.cast_ofNat]
      exact (isUnit_iff_ne_zero.mpr (by norm_num)).pow n)

private theorem toRat_injective : Function.Injective toRat := by
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  have hi : Function.Injective (algebraMap ℤ B₂) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show (((2 : ℕ+) : ℕ) : ℤ) ≠ 0 from by decide))
  rw [hi.eq_iff, eq_intCast, eq_intCast, Int.cast_inj]

/-- In `ℤ[1/2]` a sum of two squares vanishes only when the first term does. -/
private theorem squares_two (a b : B₂) (h : a * a + b * b = 0) : a = 0 := by
  apply toRat_injective
  rw [map_zero]
  have h' : toRat a * toRat a + toRat b * toRat b = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, h, map_zero]
  exact (mul_self_add_mul_self_eq_zero.mp h').1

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

/-- Over a domain in which `a² + b² = 0` forces `a = 0`, if `c² + d² = 0` in a Hahn series
ring over `ℤ` then `c = 0`, provided the order of `c` is at most that of `d`. -/
private theorem hahn_squares_left {R : Type} [CommRing R] [NoZeroDivisors R]
    (hR : ∀ a b : R, a * a + b * b = 0 → a = 0) {c d : HahnSeries ℤ R}
    (h : c * c + d * d = 0) (hcd : c.order ≤ d.order) : c = 0 := by
  obtain ⟨t, ht⟩ := coeff_square d hcd
  have hc := congrArg (fun y : HahnSeries ℤ R ↦ y.coeff (c.order + c.order)) h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_mul_order_add_order, ht,
    HahnSeries.coeff_zero] at hc
  exact HahnSeries.leadingCoeff_eq_zero.mp (hR _ _ hc)

private theorem hahn_squares {R : Type} [CommRing R] [NoZeroDivisors R]
    (hR : ∀ a b : R, a * a + b * b = 0 → a = 0) {c d : HahnSeries ℤ R}
    (h : c * c + d * d = 0) : c = 0 ∧ d = 0 := by
  have h' : d * d + c * c = 0 := (add_comm _ _).trans h
  rcases le_total c.order d.order with hcd | hdc
  · have hc := hahn_squares_left hR h hcd
    refine ⟨hc, ?_⟩
    rw [hc, mul_zero, zero_add] at h
    exact mul_self_eq_zero.mp h
  · have hd := hahn_squares_left hR h' hdc
    refine ⟨?_, hd⟩
    rw [hd, mul_zero, add_zero] at h
    exact mul_self_eq_zero.mp h

/-- In `LaurentSeries ℤ[1/2]` a sum of two squares vanishes only when both terms do.
Compare the coefficients at twice the smaller of the two orders. -/
theorem laurentSeries_sq_add_sq_eq_zero {c d : L₂} (h : c * c + d * d = 0) :
    c = 0 ∧ d = 0 :=
  hahn_squares squares_two h

end Squares

local instance splitPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three) (R : Realization d) (e : Embeddings three)

local instance splitW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local instance splitPeriod : Algebra L₂ T₃ := d.toTp.toAlgebra
local notation "H₀" => formalH d gaussian.hom gs gp 0
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0

section Ratios

/-- The constant section is nonzero in localized degree-zero q-cohomology. -/
theorem gaussianQOne_ne_zero : gaussianQOne ≠ 0 := by
  intro h
  have hm : (Polynomial.X ^ 2 + 1 : Polynomial L₂).Monic := by
    simpa only [map_one] using Polynomial.monic_X_pow_add_C (1 : L₂) two_ne_zero
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial L₂).natDegree = 2 := by
    simpa only [map_one] using (Polynomial.natDegree_X_pow_add_C (r := (1 : L₂)) (n := 2))
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial L₂).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    decide
  have := AdjoinRoot.nontrivial (f := (Polynomial.X ^ 2 + 1 : Polynomial L₂)) hdeg
  have h1 := gaussianQ_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- One split-point coordinate of the descent image of `1` vanishes. Use the ratio
condition on the Betti leg and on the q-side, then compare squares. -/
private theorem coordinate_zero {H : Type*} (img : V₀ → H) (qimg : Q₀ → H)
    (pr : L₂ × L₂ →ₗ[L₂] L₂) (eval : H → T₃)
    (hr : ∃ u : T₃ˣ, ∀ v : V₀, eval (img v) = (u : T₃) * d.toTp (pr (gaussianV v)))
    (hq : ∃ I : T₃, I * I = -1 ∧ eval (qimg gaussianZ) = I * eval (qimg gaussianQOne))
    (a : Q₀ ≃ₗ[L₂] V₀) (ha : ∀ x : Q₀, img (a x) = qimg x) :
    pr (gaussianV (a gaussianQOne)) = 0 := by
  obtain ⟨u, hr⟩ := hr
  obtain ⟨I, hI, hq⟩ := hq
  rw [← ha, ← ha, hr, hr] at hq
  have hw : d.toTp (pr (gaussianV (a gaussianZ))) =
      I * d.toTp (pr (gaussianV (a gaussianQOne))) := by
    apply (Units.mul_right_inj u).mp
    rw [hq, ← mul_assoc, ← mul_assoc, mul_comm I]
  have hs : pr (gaussianV (a gaussianZ)) * pr (gaussianV (a gaussianZ)) +
      pr (gaussianV (a gaussianQOne)) * pr (gaussianV (a gaussianQOne)) = 0 := by
    apply periodThree_injective d
    rw [map_add, map_mul, map_mul, hw, map_zero]
    calc I * d.toTp (pr (gaussianV (a gaussianQOne))) *
          (I * d.toTp (pr (gaussianV (a gaussianQOne)))) +
          d.toTp (pr (gaussianV (a gaussianQOne))) * d.toTp (pr (gaussianV (a gaussianQOne)))
        = (I * I + 1) * (d.toTp (pr (gaussianV (a gaussianQOne))) *
            d.toTp (pr (gaussianV (a gaussianQOne)))) := by ring
      _ = 0 := by rw [hI, neg_add_cancel, zero_mul]
  exact (laurentSeries_sq_add_sq_eq_zero hs).2

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The split-point ratio obstruction for arbitrary
maps `img : V₀ → H` and `qimg : Q₀ → H` into a common target, with arbitrary evaluations
`eval₁ eval₂ : H → T₃` (linearity is not used). On `img`, `eval_k` must be a unit
multiple of the `k`-th Betti coordinate. On `qimg`, `eval_k` must send `z` to a square
root of `-1` times `1`. Then no `L₂`-linear descent `a : Q₀ ≃ V₀` with `img ∘ a = qimg`
exists. -/
theorem no_descent_of_split_ratios {H : Type*} (img : V₀ → H) (qimg : Q₀ → H)
    (eval₁ eval₂ : H → T₃)
    (hr₁ : ∃ u₁ : T₃ˣ, ∀ v : V₀, eval₁ (img v) = (u₁ : T₃) * d.toTp (gaussianV v).1)
    (hr₂ : ∃ u₂ : T₃ˣ, ∀ v : V₀, eval₂ (img v) = (u₂ : T₃) * d.toTp (gaussianV v).2)
    (hq₁ : ∃ I₁ : T₃, I₁ * I₁ = -1 ∧ eval₁ (qimg gaussianZ) = I₁ * eval₁ (qimg gaussianQOne))
    (hq₂ : ∃ I₂ : T₃, I₂ * I₂ = -1 ∧ eval₂ (qimg gaussianZ) = I₂ * eval₂ (qimg gaussianQOne)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, img (a x) = qimg x := by
  rintro ⟨a, ha⟩
  have h₁ := coordinate_zero d img qimg (LinearMap.fst L₂ L₂ L₂) eval₁ hr₁ hq₁ a ha
  have h₂ := coordinate_zero d img qimg (LinearMap.snd L₂ L₂ L₂) eval₂ hr₂ hq₂ a ha
  apply gaussianQOne_ne_zero
  apply a.injective
  apply gaussianV.injective
  rw [map_zero, map_zero]
  exact Prod.ext h₁ h₂

/-- Paper: Complete I.3.5.3.2 c5, p. 104. Take two `T₃`-linear evaluations on degree-zero
formal cohomology. Suppose that on the Betti leg they are unit multiples of the two Betti
coordinates, and that on the q-side each sends `z` to a square root of `-1` times `1`.
Then the q-map admits no `L₂`-linear descent. The units and the square roots are
arbitrary; no sign is fixed. -/
theorem no_gaussian_descent_of_split_ratios (q : LocalizedQ d)
    (eval₁ eval₂ : H₀ →ₗ[T₃] T₃)
    (hr₁ : ∃ u₁ : T₃ˣ, ∀ v : V₀,
      eval₁ (gaussianImage d R e v) = (u₁ : T₃) * d.toTp (gaussianV v).1)
    (hr₂ : ∃ u₂ : T₃ˣ, ∀ v : V₀,
      eval₂ (gaussianImage d R e v) = (u₂ : T₃) * d.toTp (gaussianV v).2)
    (hq₁ : ∃ I₁ : T₃, I₁ * I₁ = -1 ∧
      eval₁ (βQ(q) (1 ⊗ₜ gaussianZ)) = I₁ * eval₁ (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : T₃, I₂ * I₂ = -1 ∧
      eval₂ (βQ(q) (1 ⊗ₜ gaussianZ)) = I₂ * eval₂ (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, gaussianImage d R e (a x) = βQ(q) (1 ⊗ₜ x) :=
  no_descent_of_split_ratios d (gaussianImage d R e) (fun x ↦ βQ(q) (1 ⊗ₜ x)) eval₁ eval₂
    hr₁ hr₂ hq₁ hq₂

end Ratios

section BettiCoordinates

/-- The first Betti-coordinate evaluation on degree-zero formal cohomology: transport
along the right-hand leg, then take the first coordinate. -/
def bettiEval₁ : H₀ →ₗ[T₃] T₃ :=
  LinearMap.fst T₃ T₃ T₃ ∘ₗ gaussianPeriodValues d R e

/-- The second Betti-coordinate evaluation on degree-zero formal cohomology. -/
def bettiEval₂ : H₀ →ₗ[T₃] T₃ :=
  LinearMap.snd T₃ T₃ T₃ ∘ₗ gaussianPeriodValues d R e

theorem bettiEval₁_image (v : V₀) :
    bettiEval₁ d R e (gaussianImage d R e v) = d.toTp (gaussianV v).1 := by
  simp only [bettiEval₁, LinearMap.comp_apply, gaussianPeriodValues_image, LinearMap.fst_apply]

theorem bettiEval₂_image (v : V₀) :
    bettiEval₂ d R e (gaussianImage d R e v) = d.toTp (gaussianV v).2 := by
  simp only [bettiEval₂, LinearMap.comp_apply, gaussianPeriodValues_image, LinearMap.snd_apply]

/-- Paper: Complete I.3.5.3.2 c5, p. 104. Every unit multiple of the first
Betti-coordinate evaluation satisfies the first ratio condition on the right-hand leg. -/
theorem ratio₁_smul (u : T₃ˣ) (v : V₀) :
    ((u : T₃) • bettiEval₁ d R e) (gaussianImage d R e v) = (u : T₃) * d.toTp (gaussianV v).1 := by
  rw [LinearMap.smul_apply, bettiEval₁_image, smul_eq_mul]

/-- Every unit multiple of the second Betti-coordinate evaluation satisfies the second
ratio condition. -/
theorem ratio₂_smul (u : T₃ˣ) (v : V₀) :
    ((u : T₃) • bettiEval₂ d R e) (gaussianImage d R e v) = (u : T₃) * d.toTp (gaussianV v).2 := by
  rw [LinearMap.smul_apply, bettiEval₂_image, smul_eq_mul]

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The descent obstruction stated with the
Betti-coordinate evaluations. If on the q-side each coordinate sends `z` to some square
root of `-1` times `1`, the q-map has no `L₂`-linear descent. -/
theorem no_gaussian_descent_of_betti_ratios (q : LocalizedQ d)
    (hq₁ : ∃ I₁ : T₃, I₁ * I₁ = -1 ∧ bettiEval₁ d R e (βQ(q) (1 ⊗ₜ gaussianZ)) =
      I₁ * bettiEval₁ d R e (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : T₃, I₂ * I₂ = -1 ∧ bettiEval₂ d R e (βQ(q) (1 ⊗ₜ gaussianZ)) =
      I₂ * bettiEval₂ d R e (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, gaussianImage d R e (a x) = βQ(q) (1 ⊗ₜ x) :=
  no_gaussian_descent_of_split_ratios d R e q _ _
    ⟨1, fun v ↦ by rw [Units.val_one, one_mul, bettiEval₁_image]⟩
    ⟨1, fun v ↦ by rw [Units.val_one, one_mul, bettiEval₂_image]⟩ hq₁ hq₂

end BettiCoordinates

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
