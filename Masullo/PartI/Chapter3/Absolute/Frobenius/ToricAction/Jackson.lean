module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction.Adic
public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction.Coordinates
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Ideal.Maps

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete, Proposition I.3.5.2.2, p. 101, equation I.3.5.2.3
(`1:eq:jackson-frobenius`).

The Jackson derivative on the toric coefficient ring extends to the joint
completion. We prove the chain rule first on polynomials, then by clearing
scalar denominators on the p-factor, and finally at every joint precision.
The signed exterior differential commutes with the weighted action on
any block of distinct variables. The last section transports the
coordinate and derivative formulas to the ordinary p-adic completion.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open Masullo.ADII.Affine MvPolynomial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)
local notation "J(" U "," p ")" => primeIdeal p PC(U,p)

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
variable (U : ToricPresentation e R) (p : Nat.Primes)

section Additive

variable {B : Type} [CommRing B]

-- Linearity over the base suffices to respect the powers of an extended ideal.
private theorem scalar_preserves (s : S →+* B) (D : B →+ B)
    (hs : ∀ a x, D (s a * x) = s a * D x) (I : Ideal S) (n : ℕ)
    {x : B} (hx : x ∈ (I.map s) ^ n) : D x ∈ (I.map s) ^ n := by
  rw [← Ideal.map_pow] at hx ⊢
  obtain ⟨t, ht, c, rfl⟩ := (Ideal.mem_map_iff_exists_sum_mul_map s).mp hx
  rw [map_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_comm, hs]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem s (ht i.property))

private theorem lift_additive (I : Ideal B) (D : B →+ B)
    (hd : ∀ n x, x ∈ I ^ n → D x ∈ I ^ n) :
    ∃ F : AdicCompletion I B →+ AdicCompletion I B, ∀ n x b,
      AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ b →
        AdicCompletion.evalₐ I n (F x) = Ideal.Quotient.mk _ (D b) := by
  let π := AdicCompletion.evalₐ I
  have lift (x : AdicCompletion I B) : ∃ y : AdicCompletion I B, ∀ n b,
      π n x = Ideal.Quotient.mk _ b → π n y = Ideal.Quotient.mk _ (D b) := by
    choose b hb using fun n => Ideal.Quotient.mk_surjective (π n x)
    have hc : AdicCompletion.IsAdicCauchy I B (fun n => D (b n)) := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      apply hd
      apply Ideal.Quotient.eq.mp
      rw [hb]
      exact (AdicCompletion.factor_evalₐTC hmn x).symm.trans
        (congrArg (Ideal.Quotient.factorPow I hmn) (hb n).symm)
    refine ⟨AdicCompletion.mk I B ⟨_, hc⟩, fun n a ha =>
      (AdicCompletion.evalₐ_mk I n ⟨_, hc⟩).trans ?_⟩
    apply Ideal.Quotient.eq.mpr
    change D (b n) - D a ∈ I ^ n
    rw [← map_sub]
    exact hd _ _ (Ideal.Quotient.eq.mp ((hb n).trans ha))
  choose F hF using lift
  have hadd (x y) : F (x + y) = F x + F y := by
    apply AdicCompletion.ext_evalₐ
    intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (π n x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (π n y)
    change π n (F (x + y)) = π n (F x + F y)
    rw [hF _ n (a + b) (by rw [map_add, ← ha, ← hb, map_add]), map_add D, map_add,
      map_add, hF _ n a ha.symm, hF _ n b hb.symm]
  exact ⟨AddMonoidHom.mk' F hadd, fun n x => hF x n⟩

private theorem extend_linear (s : S →+* B) (D : B →+ B)
    (hs : ∀ a x, D (s a * x) = s a * D x) (I : Ideal B)
    (hi : I = (Ideal.span {(p.val : S), h}).map s) :
    let j := algebraMap B (AdicCompletion I B)
    ∃ F : AdicCompletion I B →+ AdicCompletion I B,
      (∀ b, F (j b) = j (D b)) ∧ (∀ a x, F (j (s a) * x) = j (s a) * F x) := by
  intro j
  have hd (n : ℕ) (x : B) (hx : x ∈ I ^ n) : D x ∈ I ^ n := by
    rw [hi] at hx ⊢
    exact scalar_preserves s D hs _ n hx
  obtain ⟨F, hF⟩ := lift_additive I D hd
  have hev (n : ℕ) (b : B) : AdicCompletion.evalₐ I n (j b) = Ideal.Quotient.mk _ b := rfl
  refine ⟨F, fun b => AdicCompletion.ext_evalₐ (fun n => hF n _ b (hev n b)),
    fun a x => AdicCompletion.ext_evalₐ (fun n => ?_)⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [hF _ _ (s a * b) (by rw [map_mul, hev, ← hb, map_mul]), hs, map_mul, map_mul, hev,
    hF _ _ b hb.symm]

end Additive

section Derivative

private theorem toric_derivative_exists (i : Fin e) :
    ∃ F : PC(U,p) →+ PC(U,p),
      (∀ b : U.coeff, F (toricUnit U p b) = toricUnit U p (U.partialOp i b)) ∧
      (∀ (a : S) x, F (toricPolynomial U p (C a) * x) = toricPolynomial U p (C a) * F x) := by
  let s := U.polynomial.comp (C : S →+* P[e])
  let D := (U.partialOp i).toAddMonoidHom
  have hs (a : S) (x : U.coeff) : D (s a * x) = s a * D x := by
    have he := map_smul (U.partialOp i) a x
    rw [Algebra.smul_def, Algebra.smul_def] at he
    exact he
  have hi : primeIdeal p (coefficient U) = (Ideal.span {(p.val : S), h}).map s := by
    rw [primeIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
      parameter, toric_scalar]
    rfl
  exact extend_linear p s D hs _ hi

/-- Paper: Proposition I.3.5.2.2, p. 101. The extension of the Jackson derivative
of §I.1.7.1 on the individual toric coefficients. -/
public def toricDerivative (i : Fin e) : PC(U,p) →+ PC(U,p) :=
  (toric_derivative_exists U p i).choose

/-- On images of the original coefficients the derivative is precisely
the given Jackson operator. -/
public theorem toricDerivative_of (i : Fin e) (x : U.coeff) :
    toricDerivative U p i (toricUnit U p x) = toricUnit U p (U.partialOp i x) :=
  (toric_derivative_exists U p i).choose_spec.1 x

/-- Scalar polynomials pass through the completed derivative. -/
public theorem toricDerivative_C_mul (i : Fin e) (a : S) (x : PC(U,p)) :
    toricDerivative U p i (toricPolynomial U p (C a) * x) =
      toricPolynomial U p (C a) * toricDerivative U p i x :=
  (toric_derivative_exists U p i).choose_spec.2 a x

/-- Polynomial differentiation in the joint completion. -/
public theorem toricDerivative_polynomial (i : Fin e) (b : P[e]) :
    toricDerivative U p i (toricPolynomial U p b) =
      toricPolynomial U p (jacksonPolynomial i b) := by
  let Y := OrderRing.localD U.toPresentation poly
  let c := CompletionPair.localPolynomial U.toPresentation poly
  have he : U.partialOp i (U.polynomial b) = U.polynomial (jacksonPolynomial i b) :=
    (c.jacksonCcD_of U.toric i (algebraMap P[e] (completed (U.Bf U.J)) b)).trans
      (congrArg Y.HSystem.of (c.jacksonD_coeff U.toric i b))
  exact (toricDerivative_of U p i (U.polynomial b)).trans (congrArg (toricUnit U p) he)

/-- Every joint precision is preserved by Jackson differentiation. -/
public theorem toricDerivative_mem (i : Fin e) (n : ℕ) {x : PC(U,p)}
    (hx : x ∈ J(U,p) ^ n) : toricDerivative U p i x ∈ J(U,p) ^ n := by
  let s := (toricPolynomial U p).comp C
  have hi : J(U,p) = (Ideal.span {(p.val : S), h}).map s := by
    rw [primeIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
      RingHom.comp_apply, toricPolynomial_C]
    rfl
  rw [hi] at hx ⊢
  exact scalar_preserves s _ (toricDerivative_C_mul U p i) _ n hx

/-- Jackson differentiation is linear over the entire h-completed base. -/
public theorem toricDerivative_smul (i : Fin e) (s : Sh) (x : PC(U,p)) :
    toricDerivative U p i (s • x) = s • toricDerivative U p i x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  refine sub_eq_zero.mp (toric_separated U p _ (fun n => ?_))
  obtain ⟨a, ha⟩ := approx (Ideal.span {h}) (Submodule.fg_span_singleton _) s n
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at ha
  have hm : algebraMap Sh PC(U,p) s - toricPolynomial U p (C a) ∈ J(U,p) ^ n := by
    rw [toricPolynomial_C, ← map_sub]
    apply Ideal.map_mem_pow_of_le_comap _ _ ha
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h₁ := toricDerivative_mem U p i n (Ideal.mul_mem_right x _ hm)
  have h₂ := Ideal.mul_mem_right (toricDerivative U p i x) _ hm
  have hd := Ideal.sub_mem _ h₁ h₂
  rwa [sub_mul, map_sub, sub_mul, toricDerivative_C_mul, sub_sub_sub_cancel_right] at hd

/-- The completed partials satisfy the commutation hypothesis of
`jacksonComplex` for every pair of coordinates. -/
public theorem toricDerivative_commute (i j : Fin e) :
    Function.Commute (toricDerivative U p i) (toricDerivative U p j) := by
  intro x
  refine sub_eq_zero.mp (toric_separated U p _ (fun n => ?_))
  obtain ⟨y, hy⟩ := toricApprox U p x n
  rw [Ideal.map_pow, toricUnit_primeIdeal] at hy
  have h₁ := toricDerivative_mem U p i n (toricDerivative_mem U p j n hy)
  have h₂ := toricDerivative_mem U p j n (toricDerivative_mem U p i n hy)
  let c := CompletionPair.localPolynomial U.toPresentation poly
  have he (b : U.coeff) : toricDerivative U p i (toricDerivative U p j (toricUnit U p b)) =
      toricDerivative U p j (toricDerivative U p i (toricUnit U p b)) := by
    rw [toricDerivative_of, toricDerivative_of, toricDerivative_of, toricDerivative_of]
    exact congrArg (toricUnit U p) (c.jacksonCcD_commute U.toric i j b)
  have hdiff := Ideal.sub_mem _ h₁ h₂
  rwa [map_sub, map_sub, map_sub, map_sub, he (includeAt U p y),
    sub_sub_sub_cancel_right] at hdiff

end Derivative

section Cancellation

private theorem prime_complete :
    IsAdicComplete J(U,p) PC(U,p) := by
  rw [← toricUnit_primeIdeal]
  exact AdicCompletion.isAdicComplete_self (primeIdeal p (coefficient U))
    (Submodule.fg_span (Set.toFinite _))

private theorem prime_regular_pair :
    let t := parameter PC(U,p)
    Function.Injective (t * ·) ∧ ∀ x y, p.val * x = t * y → t ∣ x := by
  have hr := completed_regular _ _ (toric_regular U) (cancel_mod U p)
    (primeIdeal p (coefficient U)) rfl
  have ht : toricUnit U p (parameter (coefficient U)) = parameter PC(U,p) :=
    (IsScalarTower.algebraMap_apply Sh (coefficient U)
      (AdicCompletion (primeIdeal p (coefficient U)) (coefficient U)) _).symm
  dsimp only
  rw [← ht, ← map_natCast (toricUnit U p)]
  exact hr

private theorem other_prime_unit (l : ℕ) (hl : l.Prime) (hne : l ≠ p.val) :
    IsUnit (l : PC(U,p)) := by
  have : IsAdicComplete J(U,p) PC(U,p) := prime_complete U p
  have hc := (Nat.isCoprime_iff_coprime.mpr
    ((Nat.coprime_primes hl p.property).mpr hne)).map (Int.castRingHom PC(U,p))
  simp only [map_natCast] at hc
  obtain ⟨u, v, he⟩ := hc
  apply isUnit_of_mul_isUnit_right (x := u)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  rw [show u * (l : PC(U,p)) - 1 = -(v * p.val) by rw [← he, sub_add_cancel_left]]
  exact IsAdicComplete.le_jacobson J(U,p)
    (neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))

private theorem cancel_nat (n : ℕ) (hn : n ≠ 0) (x : PC(U,p))
    (hx : parameter PC(U,p) ∣ (n : PC(U,p)) * x) : parameter PC(U,p) ∣ x := by
  induction n using Nat.recOnMul generalizing x with
  | zero => exact (hn rfl).elim
  | one => simpa only [Nat.cast_one, one_mul] using hx
  | prime l hl =>
    by_cases he : l = p.val
    · subst l
      obtain ⟨y, hy⟩ := hx
      exact (prime_regular_pair U p).2 x y hy
    · exact (other_prime_unit U p l hl he).dvd_mul_left.mp hx
  | mul m n hm hn' =>
    rw [Nat.cast_mul, mul_assoc] at hx
    exact hn' (right_ne_zero_of_mul hn) _ (hm (left_ne_zero_of_mul hn) _ hx)

private theorem cancel_int (z : ℤ) (hz : z ≠ 0) (x : PC(U,p))
    (hx : parameter PC(U,p) ∣ (z : PC(U,p)) * x) : parameter PC(U,p) ∣ x := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at hx
    exact cancel_nat U p n (fun h => hz (by rw [h]; rfl)) x hx
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, dvd_neg] at hx
    exact cancel_nat U p _ (Nat.succ_ne_zero _) x hx

private theorem cancel_scalar_mod (s : S) (hs : s.eval 1 ≠ 0) (x : PC(U,p))
    (hx : parameter PC(U,p) ∣ toricPolynomial U p (C s) * x) : parameter PC(U,p) ∣ x := by
  let f := (toricPolynomial U p).comp C
  have ht : f h = parameter PC(U,p) := toricPolynomial_C U p _
  have hd : h ∣ s - (s.eval 1 : ℤ) := by
    simpa only [h, map_one, show Polynomial.C (s.eval 1) = (s.eval 1 : ℤ) from
      map_intCast Polynomial.C _] using Polynomial.X_sub_C_dvd_sub_C_eval (p := s) (a := (1 : ℤ))
  have he := map_dvd f hd
  rw [map_sub, map_intCast, ht] at he
  apply cancel_int U p _ hs
  have hm := dvd_mul_of_dvd_left he x
  rw [sub_mul] at hm
  exact (dvd_sub_right hx).mp hm

private theorem dvd_powers {B : Type} [CommRing B] (t a : B)
    (ht : Function.Injective (t * ·)) (hc : ∀ x, t ∣ a * x → t ∣ x) (x : B)
    (hx : a * x = 0) (n : ℕ) : t ^ n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨y, rfl⟩ := hc x (hx.symm ▸ dvd_zero t)
    rw [mul_left_comm] at hx
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y (ht (hx.trans (mul_zero _).symm)))

/-- A scalar with nonzero value at q = 1 is regular in the jointly
completed toric coefficients, even when its value is divisible by p. -/
public theorem toric_scalar_regular (s : S) (hs : s.eval 1 ≠ 0) :
    Function.Injective (toricPolynomial U p (C s) * ·) := by
  intro x y hxy
  have he : toricPolynomial U p (C s) * (x - y) = 0 :=
    (mul_sub _ _ _).trans (sub_eq_zero.mpr hxy)
  refine sub_eq_zero.mp (toric_separated U p _ (fun n => ?_))
  have hd := dvd_powers _ _ (prime_regular_pair U p).1 (cancel_scalar_mod U p s hs) _ he n
  exact Ideal.mem_of_dvd _ hd
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) n)

end Cancellation

section ChainRule

/-- Paper: Proposition I.3.5.2.2, p. 101. The factor [p]q xᵢ^(p−1) multiplying
the coefficient of the i-th differential. -/
@[expose] public def toricFactor (i : Fin e) : PC(U,p) :=
  toricPolynomial U p (C (qInt p.val)) * toricPolynomial U p (X i) ^ (p.val - 1)

private theorem polynomial_rule (i : Fin e) (b : P[e]) :
    toricDerivative U p i (toricOperation U p (toricPolynomial U p b)) =
      toricFactor U p i * toricOperation U p (toricDerivative U p i (toricPolynomial U p b)) := by
  rw [toricOperation_polynomial, toricDerivative_polynomial, toricDerivative_polynomial,
    toricOperation_polynomial, jacksonPolynomial_adams U.toAmbient U.toric, map_mul,
    map_mul, map_pow, toricFactor]

-- Clear a scalar denominator before differentiating. No division in
-- either the coefficient ring or its completion is required.
private theorem clear_fraction (x : U.Ef U.J p) :
    ∃ (s : S) (b : P[e]), s.eval 1 ≠ 0 ∧
      toricPolynomial U p (C s) * toricUnit U p (includeAt U p x) = toricPolynomial U p b := by
  obtain ⟨⟨b, d⟩, hd⟩ := IsLocalization.surj (U.denoms p) x.val
  obtain ⟨s, hs, h1⟩ := toric_denominator p U.toAmbient d
  have he : algebraMap P[e] (U.Ef U.J p) (C s) * x = algebraMap P[e] _ b := by
    rw [mul_comm, ← hs]
    exact Subtype.ext hd
  refine ⟨s, b, h1, ?_⟩
  rw [← toricUnit_includeAt_polynomial, ← map_mul, ← map_mul, he, toricUnit_includeAt_polynomial]

private theorem fraction_rule (i : Fin e) (x : U.Ef U.J p) :
    let y := toricUnit U p (includeAt U p x)
    toricDerivative U p i (toricOperation U p y) =
      toricFactor U p i * toricOperation U p (toricDerivative U p i y) := by
  intro y
  obtain ⟨s, b, h1, hb⟩ := clear_fraction U p x
  obtain ⟨t, ht, ht1⟩ := toric_adams_C p U.toAmbient s
  have hs : toricOperation U p (toricPolynomial U p (C s)) = toricPolynomial U p (C t) := by
    rw [toricOperation_polynomial, ht]
  have he := polynomial_rule U p i b
  rw [← hb, map_mul, hs, toricDerivative_C_mul, toricDerivative_C_mul, map_mul, hs] at he
  apply toric_scalar_regular U p t (ht1.trans_ne h1)
  dsimp only
  rw [mul_left_comm _ (toricFactor U p i)]
  exact he

/-- Paper: Proposition I.3.5.2.2, p. 101. Complete equation I.3.5.2.3 on the
joint completion of every toric presentation. The derivative of the
Frobenius pullback acquires exactly the factor [p]q xᵢ^(p−1). -/
public theorem toricOperation_jackson (i : Fin e) (x : PC(U,p)) :
    toricDerivative U p i (toricOperation U p x) =
      toricFactor U p i * toricOperation U p (toricDerivative U p i x) := by
  refine sub_eq_zero.mp (toric_separated U p _ (fun n => ?_))
  obtain ⟨y, hy⟩ := toricApprox U p x n
  rw [Ideal.map_pow, toricUnit_primeIdeal] at hy
  have h₁ := toricDerivative_mem U p i n (toricOperation_mem U p n hy)
  have h₂ := Ideal.mul_mem_left _ (toricFactor U p i)
    (toricOperation_mem U p n (toricDerivative_mem U p i n hy))
  have he := Ideal.sub_mem _ h₁ h₂
  have hf := fraction_rule U p i y
  dsimp only at hf
  rwa [map_sub, map_sub, map_sub, map_sub, mul_sub, hf, sub_sub_sub_cancel_right] at he

end ChainRule

section Exterior

private theorem partial_X_mul {i j : Fin e} (hne : j ≠ i) (x : U.coeff) :
    U.partialOp i (U.polynomial (X j) * x) = U.polynomial (X j) * U.partialOp i x := by
  let Y := OrderRing.localD U.toPresentation poly
  let c := CompletionPair.localPolynomial U.toPresentation poly
  have hz : jacksonPolynomial i (X j) = (0 : P[e]) := by
    have hm (d : Fin e →₀ ℕ) (a : S) : jacksonPolynomial i (monomial d a) =
        qInt (d i) • monomial (d - Finsupp.single i 1) a :=
      Finsupp.lsum_single S (fun d : Fin e →₀ ℕ =>
        qInt (d i) • monomial (d - Finsupp.single i 1)) d a
    rw [X, hm, Finsupp.single_eq_of_ne' hne, qInt_eq_sum, Finset.range_zero, Finset.sum_empty,
      zero_smul]
  have h₀ : U.partialOp i (U.polynomial (X j)) = 0 :=
    (c.jacksonCcD_of U.toric i (algebraMap P[e] (completed (U.Bf U.J)) (X j))).trans
      ((congrArg Y.HSystem.of (c.jacksonD_coeff U.toric i _)).trans
        (by rw [hz, map_zero, map_zero]; rfl))
  have he : U.partialOp i (U.polynomial (X j) * x) = U.partialOp i (U.polynomial (X j)) * x +
      (U.polynomial (X j) + U.polynomial (C h * X i) * U.partialOp i (U.polynomial (X j))) *
        U.partialOp i x := c.jacksonCcD_mul U.toric i _ _
  rw [he, h₀, zero_mul, mul_zero, add_zero, zero_add]

private theorem derivative_X_mul {i j : Fin e} (hne : j ≠ i) (x : PC(U,p)) :
    toricDerivative U p i (toricPolynomial U p (X j) * x) =
      toricPolynomial U p (X j) * toricDerivative U p i x := by
  refine sub_eq_zero.mp (toric_separated U p _ (fun n => ?_))
  obtain ⟨y, hy⟩ := toricApprox U p x n
  rw [Ideal.map_pow, toricUnit_primeIdeal] at hy
  let t := toricPolynomial U p (X j)
  have h₁ := toricDerivative_mem U p i n (Ideal.mul_mem_left _ t hy)
  have h₂ := Ideal.mul_mem_left _ t (toricDerivative_mem U p i n hy)
  have he (b : coefficient U) : toricDerivative U p i (t * toricUnit U p b) =
      t * toricDerivative U p i (toricUnit U p b) := by
    have ht : t = toricUnit U p (U.polynomial (X j)) := toricPolynomial_apply _ _ _
    rw [ht]
    refine (congrArg (toricDerivative U p i)
      (map_mul (toricUnit U p) (U.polynomial (X j)) b).symm).trans ?_
    exact (toricDerivative_of U p i (U.polynomial (X j) * (show U.coeff from b))).trans
      ((congrArg (toricUnit U p) (partial_X_mul U hne b)).trans
        ((map_mul (toricUnit U p) _ _).trans
          (congrArg (toricUnit U p (U.polynomial (X j)) * ·) (toricDerivative_of U p i b).symm)))
  have hdiff := Ideal.sub_mem _ h₁ h₂
  rw [mul_sub, map_sub, map_sub, mul_sub, he, sub_sub_sub_cancel_right] at hdiff
  exact hdiff

private theorem derivative_factor_mul {i j : Fin e} (hne : j ≠ i) (x : PC(U,p)) :
    toricDerivative U p i (toricFactor U p j * x) =
      toricFactor U p j * toricDerivative U p i x := by
  have hp (n : ℕ) : toricDerivative U p i (toricPolynomial U p (X j) ^ n * x) =
      toricPolynomial U p (X j) ^ n * toricDerivative U p i x := by
    induction n with
    | zero => rw [pow_zero, one_mul, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, derivative_X_mul U p hne, ih, mul_assoc]
  rw [toricFactor, mul_assoc, toricDerivative_C_mul, hp, mul_assoc]

variable {k n : ℕ} (v : Fin k ↪ Fin e)

/-- Paper: Proposition I.3.5.2.2, p. 101. The exterior multiplier for any
chosen block of distinct coordinates, including the empty exterior symbol. -/
@[expose] public def toricWeight (J : Fin n ↪o Fin k) : PC(U,p) :=
  ∏ j, toricFactor U p (v (J j))

/-- The chain rule for a single omitted exterior index. -/
public theorem toricDerivative_omit (J : Fin (n+1) ↪o Fin k) (j : Fin (n+1)) (x : PC(U,p)) :
    toricDerivative U p (v (J j))
      (toricWeight U p v (j.succAboveOrderEmb.trans J) * toricOperation U p x) =
      toricWeight U p v J * toricOperation U p (toricDerivative U p (v (J j)) x) := by
  let f := fun l : Fin n => toricFactor U p (v (J (j.succAbove l)))
  have hprod (s : Finset (Fin n)) (y : PC(U,p)) :
      toricDerivative U p (v (J j)) ((∏ l ∈ s, f l) * y) =
        (∏ l ∈ s, f l) * toricDerivative U p (v (J j)) y := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, one_mul, one_mul]
    | @insert l s hl ih =>
      have hne := v.injective.ne (J.injective.ne (Fin.succAbove_ne j l))
      rw [Finset.prod_insert hl, mul_assoc, derivative_factor_mul U p hne, ih, mul_assoc]
  have hw : toricWeight U p v J =
      toricFactor U p (v (J j)) * toricWeight U p v (j.succAboveOrderEmb.trans J) :=
    Fin.prod_univ_succAbove (fun l => toricFactor U p (v (J l))) j
  refine (hprod Finset.univ _).trans ?_
  rw [toricOperation_jackson, hw, mul_left_comm, mul_assoc]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. The semilinear action on all exterior
coefficients, differentiating only in the specified block. -/
public def toricFormAction (n : ℕ) :
    ((Fin n ↪o Fin k) → PC(U,p)) →ₛₗ[toricBase p] ((Fin n ↪o Fin k) → PC(U,p)) where
  toFun ω J := toricWeight U p v J * toricOperation U p (ω J)
  map_add' ω η := funext fun J => by rw [Pi.add_apply, map_add, mul_add]; rfl
  map_smul' s ω := funext fun J => by
    rw [Pi.smul_apply, toricOperation_smul, mul_smul_comm]
    rfl

/-- The coefficient of an increasing exterior symbol. -/
public theorem toricFormAction_apply (ω : (Fin n ↪o Fin k) → PC(U,p)) (J : Fin n ↪o Fin k) :
    toricFormAction U p v n ω J = toricWeight U p v J * toricOperation U p (ω J) := by
  rfl

/-- On the empty exterior symbol the action is exactly toric Frobenius. -/
public theorem toricFormAction_zero (ω : (Fin 0 ↪o Fin k) → PC(U,p)) (J : Fin 0 ↪o Fin k) :
    toricFormAction U p v 0 ω J = toricOperation U p (ω J) := by
  rw [toricFormAction_apply, toricWeight, Fin.prod_univ_zero, one_mul]

/-- The completed derivative as a linear map over the polynomial base,
for use with the Jackson differential of §I.1.5.1. -/
@[expose] public def toricPartial (i : Fin e) :
    letI := Algebra.compHom PC(U,p) (algebraMap S Sh)
    PC(U,p) →ₗ[S] PC(U,p) :=
  letI := Algebra.compHom PC(U,p) (algebraMap S Sh)
  { toricDerivative U p i with
    map_smul' := fun s x => by
      have he := toricDerivative_C_mul U p i s x
      rw [toricPolynomial_C] at he
      rw [Algebra.smul_def, Algebra.smul_def]
      exact he }

/-- Paper: Proposition I.3.5.2.2, p. 101. The exterior multiplier gives a
semilinear map commuting with the actual signed Jackson differential. -/
public theorem toricFormAction_d (ω : (Fin n ↪o Fin k) → PC(U,p)) :
    letI := Algebra.compHom PC(U,p) (algebraMap S Sh)
    let D := fun i => toricPartial U p (v i)
    toricFormAction U p v (n+1) (jacksonDifferential D n ω) =
      jacksonDifferential D n (toricFormAction U p v n ω) := by
  intro D
  funext J
  simp only [toricFormAction_apply, jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul,
    Finset.mul_sum, mul_smul_comm]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (((-1 : ℤ) ^ j.val) • ·) (toricDerivative_omit U p v J j _).symm

/-- A map preserving the distinguished coordinates intertwines the weighted
actions, without any restriction on its other variables. -/
public theorem toricFormAction_map {e' : ℕ} {R' : Type} [CommRing R'] [Algebra S R']
    (V : ToricPresentation e' R') (v' : Fin k ↪ Fin e')
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (hg : ∀ i, g.toRingHom (X (v i)) = X (v' i))
    (ω : (Fin n ↪o Fin k) → PC(U,p)) (J : Fin n ↪o Fin k) :
    primeCompletionMap p (toricMap U V g) (toricFormAction U p v n ω J) =
      toricFormAction V p v' n (fun L => primeCompletionMap p (toricMap U V g) (ω L)) J := by
  rw [toricFormAction_apply, toricFormAction_apply, map_mul, toricOperation_map]
  refine congrArg (· * _) ?_
  rw [toricWeight, toricWeight, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [toricFactor, toricFactor, map_mul, map_pow, toricPolynomial_map,
    toricPolynomial_map, hg, ← algebraMap_eq, g.over, algebraMap_eq]

end Exterior

section Ordinary

local notation "padic(" U "," p ")" => AdicCompletion (Ideal.span {((p : ℕ) : coefficient U)})
  (coefficient U)
local notation "j(" U "," p ")" => algebraMap (coefficient U) padic(U,p)

/-- Paper: Proposition I.3.5.2.2, p. 101. On the ordinary p-adic completion
each coordinate goes to its p-th power. -/
public theorem toricPadicOperation_X (i : Fin e) :
    toricPadicOperation U p (j(U,p) (U.polynomial (X i))) =
      j(U,p) (U.polynomial (X i)) ^ p.val := by
  apply (toricPadicEquiv U p).injective
  rw [toricPadicEquiv_operation, map_pow, toricPadicEquiv_of U p (U.polynomial (X i))]
  exact toricOperation_X U p i

/-- Jackson differentiation transported to the ordinary p-adic completion. -/
public def toricPadicDerivative (i : Fin e) : padic(U,p) →ₗ[Sh] padic(U,p) :=
  let E := (toricPadicEquiv U p).toLinearEquiv
  let D : PC(U,p) →ₗ[Sh] PC(U,p) :=
    { toricDerivative U p i with map_smul' := toricDerivative_smul U p i }
  E.symm.toLinearMap.comp (D.comp E.toLinearMap)

/-- The two completed partials correspond under the canonical comparison. -/
public theorem toricPadicEquiv_derivative (i : Fin e) (x : padic(U,p)) :
    toricPadicEquiv U p (toricPadicDerivative U p i x) =
      toricDerivative U p i (toricPadicEquiv U p x) :=
  (toricPadicEquiv U p).apply_symm_apply _

/-- The p-adic derivative extends the original Jackson operator. -/
public theorem toricPadicDerivative_of (i : Fin e) (b : U.coeff) :
    toricPadicDerivative U p i (j(U,p) b) = j(U,p) (U.partialOp i b) := by
  apply (toricPadicEquiv U p).injective
  rw [toricPadicEquiv_derivative, toricPadicEquiv_of U p b,
    toricPadicEquiv_of U p (U.partialOp i b), toricDerivative_of]

/-- Paper: Proposition I.3.5.2.2, p. 101. The Jackson identity in the ordinary
p-adic model, using the polynomial multiplier of the presentation. -/
public theorem toricPadicOperation_jackson (i : Fin e) (x : padic(U,p)) :
    toricPadicDerivative U p i (toricPadicOperation U p x) =
      j(U,p) (U.polynomial (C (qInt p.val) * X i ^ (p.val - 1))) *
        toricPadicOperation U p (toricPadicDerivative U p i x) := by
  apply (toricPadicEquiv U p).injective
  rw [toricPadicEquiv_derivative, toricPadicEquiv_operation, toricOperation_jackson, map_mul,
    toricPadicEquiv_of U p (U.polynomial (C (qInt p.val) * X i ^ (p.val - 1))),
    toricPadicEquiv_operation, toricPadicEquiv_derivative,
    ← toricPolynomial_apply, map_mul, map_pow, toricFactor]

end Ordinary

end Masullo.ADII.Scholze.PrimeAction
