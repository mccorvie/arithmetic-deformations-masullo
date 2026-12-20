module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.AffineLine
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses_Imports

/-! Complete, Part II, Chapter 1.

§§II.1.2.1–II.1.6.1, pp. 140–155. Non-vacuity: the integers with the binomial λ-structure,
`I = 0` and `Jₙ = (dₙ)` form a normalized, `I`-crystalline global prism whose divisors at
distinct primes are disjoint, and they carry both the line presentation and a finite
generating set.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u w
variable {A : Type u} [CommRing A] {G : Prism A}
section Witness
open PreLambdaStructure

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The generators d_{p^a} = p and dₙ = 1 at mixed
n over the integers, the normalization (II.1.2.1.5) in its simplest case. -/
@[expose] def intDenom (n : ℕ) : ℤ := if IsPrimePow n then (n.minFac : ℤ) else 1

/-- Paper: Complete Definition II.1.2.1.2, p. 140. At a prime power the generator is the prime. -/
theorem intDenom_primePow {n : ℕ} (hn : IsPrimePow n) : intDenom n = (n.minFac : ℤ) := by
  simp only [intDenom, hn, ite_true]

/-- Paper: Complete Definition II.1.2.1.2, p. 140. At a mixed order the generator is 1. -/
theorem intDenom_mixed {n : ℕ} (hn : ¬ IsPrimePow n) : intDenom n = 1 := by
  simp only [intDenom, hn, ite_false]

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The chosen generators are nonzero. -/
theorem intDenom_ne_zero (n : ℕ) : intDenom n ≠ 0 := by
  rw [intDenom]
  split
  · rename_i h
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    exact_mod_cast (Nat.minFac_pos _).ne'
  · exact one_ne_zero

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The chosen generators are regular. -/
theorem intDenom_regular (n : ℕ) : IsLeftRegular (intDenom n) :=
  isLeftRegular_of_non_zero_divisor _ fun _ h => by
    exact (mul_eq_zero.mp h).resolve_left (intDenom_ne_zero n)

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The generator at p^{a+1} is p. -/
theorem intDenom_primePow_eq (p : Nat.Primes) (a : ℕ) :
    intDenom (p.val ^ (a + 1)) = (p.val : ℤ) := by
  rw [intDenom_primePow ((isPrimePow_nat_iff _).mpr
    ⟨p.val, a + 1, p.property, a.succ_pos, rfl⟩), p.property.pow_minFac a.succ_ne_zero]

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The generator at a prime p is p. -/
theorem intDenom_prime (p : Nat.Primes) : intDenom p.val = (p.val : ℤ) := by
  have h := intDenom_primePow_eq p 0
  rwa [pow_one] at h

/-- Paper: Complete Definition II.1.2.1.1, p. 140. A nonzero integer generates an invertible
ideal, hence an effective Cartier divisor on Spec(ℤ). -/
theorem intSpan_cartier (c : ℤ) (hc : c ≠ 0) :
    Module.Invertible ℤ (Ideal.span {c}) := by
  let f := LinearMap.toSpanSingleton ℤ ℤ c
  have hf : Function.Injective f := by
    intro x y hxy
    have hmul : x * c = y * c := by
      simpa only [f, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hxy
    exact mul_right_cancel₀ hc hmul
  exact Module.Invertible.congr (LinearEquiv.ofInjective f hf ≪≫ₗ
    LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton _))

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The integers with the binomial λ-structure,
I = 0 and Jₙ = (dₙ): a global prism of all orders. This is the joint non-vacuity witness for
`Prism` and, with `intNormalized`, for `Normalized`. The first divisor is tied to the ideal of
definition, `J₁ = I = ⊥`, as `Prism.J_one` requires; `intDenom 1 = 1` is not used there. -/
@[expose] def intPrism : Prism ℤ where
  lambda := binomial ℤ
  special := isSpecial_binomial_int
  I := ⊥
  J n := if n = 1 then ⊥ else Ideal.span {intDenom n}
  J_one := by simp
  locallyPrincipal := ⟨{1}, by simp, fun f _ => ⟨0, by rw [Ideal.map_bot, Submodule.span_zero_singleton]⟩⟩
  cartier n hn := by
    rw [ite_eq_right hn.ne']
    exact intSpan_cartier _ (intDenom_ne_zero n)
  map_I_le n _ := by rw [Ideal.map_bot]; exact bot_le
  orbit p a := by
    have hid : isSpecial_binomial_int.adamsRingHom
        (pow_ne_zero a p.property.ne_zero) (intDenom p.val) = intDenom p.val := by
      rw [isSpecial_binomial_int.coe_adamsRingHom,
        binomial_adams_apply (pow_ne_zero a p.property.ne_zero)]
    rw [ite_eq_right (Nat.one_lt_pow a.succ_ne_zero p.property.one_lt).ne',
      ite_eq_right p.property.one_lt.ne', Ideal.map_span, Set.image_singleton, hid,
      intDenom_primePow_eq, intDenom_prime]
  le_radical p := by
    rw [ite_eq_right p.property.one_lt.ne', sup_bot_eq]
    exact (Ideal.span_singleton_le_span_singleton.mpr
      (by rw [intDenom_prime])).trans Ideal.le_radical
  prime_mem p := Ideal.mem_sup_left (by
    rw [ite_eq_right p.property.one_lt.ne', intDenom_prime]
    exact Ideal.mem_span_singleton_self _)

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The ideal of definition of the witness is zero,
which this edition allows. -/
theorem intPrism_I : intPrism.I = ⊥ := by rfl

/-- Paper: Complete Definition II.1.2.1.1, p. 140. Its divisors of order n > 1 are generated by the
chosen dₙ. -/
theorem intPrism_J (n : ℕ) (hn : 1 < n) : intPrism.J n = Ideal.span {intDenom n} := by
  exact ite_eq_right hn.ne'

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The integral prism is normalized, so the
hypotheses of every statement of this chapter are jointly satisfiable. -/
@[expose] def intNormalized : Normalized intPrism where
  noetherian := inferInstance
  torsionFree := inferInstance
  flat := Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)
  principal := Or.inl rfl
  psi_I n hn := by
    rw [show intPrism.I = ⊥ from rfl, Ideal.map_bot]
  d := intDenom
  generates n hn := (intPrism_J n hn).symm
  regular n _ := intDenom_regular n
  residue_primePow p a := by
    rw [intDenom_primePow_eq, map_natCast]
  residue_mixed n hn := by
    rw [intDenom_mixed hn.2, map_one]

/-- Paper: Complete Definition II.1.2.1.2, p. 140. Its generators are the chosen dₙ. -/
theorem intNormalized_d (n : ℕ) : intNormalized.d n = intDenom n := by rfl

/-- Paper: Complete Definition II.1.2.1.3, p. 140. The integral prism is I-crystalline, with empty
exceptional set at every order. -/
theorem intPrism_isICrystalline : intPrism.IsICrystalline := by
  intro r hr
  have h : {p : Nat.Primes |
      ¬ intPrism.J p.val ≤ Ideal.span {(p.val : ℤ)} ⊔ intPrism.I ^ r} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => hp ?_
    refine le_trans ?_ le_sup_left
    rw [intPrism_J _ p.property.one_lt, intDenom_prime]
  rw [h]
  exact Set.finite_empty

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. On the integral prism the divisors belonging to
distinct primes are disjoint, so the separated case of the corollary is non-vacuous. -/
theorem intPrism_separated : intPrism.Separated := by
  intro p q hpq a b
  have hco : IsCoprime (p.val : ℤ) (q.val : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h : Nat.Coprime p.val q.val :=
      (Nat.coprime_primes p.property q.property).mpr fun h => hpq (Subtype.ext h)
    simpa only [Int.gcd_natCast_natCast] using h
  rw [intPrism_J _ (Nat.one_lt_pow a.succ_ne_zero p.property.one_lt),
    intPrism_J _ (Nat.one_lt_pow b.succ_ne_zero q.property.one_lt), intDenom_primePow_eq,
    intDenom_primePow_eq]
  exact Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr hco)

/-- Paper: Complete Equation (II.1.4.3.8), p. 151. The line presentation over the integral prism
has a proper ideal of equations, so the affine-line proposition is non-vacuous. -/
theorem intLine_kernel_ne_top : (linePresentation intPrism).K ≠ ⊤ := by
  have hnt : Nontrivial (ℤ ⧸ intPrism.I) := by
    rw [show intPrism.I = ⊥ from rfl]
    exact (Submodule.quotEquivOfEqBot (⊥ : Ideal ℤ) rfl).toEquiv.nontrivial
  intro h
  have hmem : (1 : MvPolynomial (Fin 2) ℤ) ∈ (linePresentation intPrism).K := by
    rw [h]
    exact Submodule.mem_top
  have h1 : (1 : Polynomial (ℤ ⧸ intPrism.I)) = 0 := by
    simpa only [map_one] using RingHom.mem_ker.mp hmem
  exact one_ne_zero h1

end Witness

end Masullo.ADIV.AllOrders
