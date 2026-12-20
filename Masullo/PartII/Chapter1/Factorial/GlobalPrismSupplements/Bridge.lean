module

public import Masullo.PartII.Chapter1.Adams.Fractions
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Bridge_Imports

/-! Complete, Part II, Chapter 1.

§§II.1.2.1–II.1.4.1, pp. 140–146. Two complements to the base `Masullo.ADIV.AllOrders.Prism`.

* The passage to the prime-indexed, `I`-complete `Masullo.ADIV.GlobalPrism` of §II.3.6.1: a prism
  of all orders over an `I`-complete base restricts to one, and so does its normalization.
* The rational jets and the filtration `Gᵣ = 𝔣ᵣMᵣ` for an arbitrary ideal `K ⊇ IP`. No finite
  generating set is chosen, so the same algebras serve the site of Part II, Chapter 2;
  `Presentation.weighted_eq_factorialLevel` identifies them with those of a `Presentation`.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u w
variable {A : Type u} [CommRing A] {G : Prism A}

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The scalar factorial ideals 𝔣ᵣ decrease
with r. -/
theorem Prism.factorialIdeal_antitone (G : Prism A) : Antitone (factorialIdeal G) := by
  intro s r h
  rw [factorialIdeal, factorialIdeal, ← Finset.prod_sdiff (Finset.Icc_subset_Icc le_rfl h)]
  have h1 : ∏ n ∈ Finset.Icc 2 s, G.J n ^ (r / n) ≤ ∏ n ∈ Finset.Icc 2 s, G.J n ^ (s / n) :=
    Finset.prod_le_prod fun n _ => Ideal.pow_le_pow_right (Nat.div_le_div_right h)
  exact Ideal.mul_le_right.trans h1

/-- Paper: Complete Equation (II.1.2.1.5), p. 140. The two cases of the normalization together:
dₙ ≡ Φₙ(1) modulo I for every n > 1. -/
theorem Normalized.residue_cyclotomic (N : Normalized G) (n : ℕ) (hn : 1 < n) :
    Ideal.Quotient.mk G.I (N.d n) =
      (((Polynomial.cyclotomic n ℤ).eval 1 : ℤ) : A ⧸ G.I) := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have : Fact p.Prime := ⟨hp⟩
    rw [Polynomial.eval_one_cyclotomic_prime_pow, Int.cast_natCast]
    exact N.residue_primePow ⟨p, hp⟩ k
  · rw [Polynomial.eval_one_cyclotomic_of_not_isPrimePow hn.ne' h, Int.cast_one]
    exact N.residue_mixed n ⟨hn, h⟩

/-! ### The `I`-complete prime-indexed prism -/

/-- Paper: Complete Definition II.1.2.1.1, p. 140 and Definition II.3.6.1.1, p. 193. Over a base
that is derived complete for I, a prism of all orders gives the prime-indexed prism with the same
λ-structure and ideal I, and the divisors J_p at the primes. The other Jₙ are forgotten. -/
@[expose] def Prism.toGlobalPrism (G : Prism A)
    (hcomp : IsDerivedCompleteModule G.I (ModuleCat.of A A)) : GlobalPrism A where
  lambda := G.lambda
  special := G.special
  I := G.I
  J p := G.J p.val
  locallyPrincipal := G.locallyPrincipal
  complete := hcomp
  cartier p := G.cartier p.val p.property.one_lt
  map_I_le p := G.map_I_le p.val p.property.one_lt
  le_radical := G.le_radical
  prime_mem := G.prime_mem

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The λ-structure is unchanged. -/
theorem Prism.toGlobalPrism_lambda (G : Prism A)
    (hcomp : IsDerivedCompleteModule G.I (ModuleCat.of A A)) :
    (G.toGlobalPrism hcomp).lambda = G.lambda := by rfl

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The ideal I is unchanged. -/
theorem Prism.toGlobalPrism_I (G : Prism A)
    (hcomp : IsDerivedCompleteModule G.I (ModuleCat.of A A)) :
    (G.toGlobalPrism hcomp).I = G.I := by rfl

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The divisor at p is J_p. -/
theorem Prism.toGlobalPrism_J (G : Prism A)
    (hcomp : IsDerivedCompleteModule G.I (ModuleCat.of A A)) (p : Nat.Primes) :
    (G.toGlobalPrism hcomp).J p = G.J p.val := by rfl

/-- Paper: Complete Definition II.1.2.1.2, p. 140. Boundedness of a normalized prism follows from
stabilization of the ascending chain of annihilators in the Noetherian ring A/J_p. -/
theorem Normalized.toGlobalPrism_bounded (N : Normalized G)
    (hcomp : IsDerivedCompleteModule G.I (ModuleCat.of A A)) :
    (G.toGlobalPrism hcomp).Bounded := by
  intro p
  have := N.noetherian
  let f : Module.End A (A ⧸ G.J p.val) := algebraMap A _ (p.val : A)
  have hf (n : ℕ) (x : A ⧸ G.J p.val) : (f ^ n) x = p.val ^ n • x := by
    rw [← map_pow, ← Nat.cast_pow, Module.algebraMap_end_apply, Nat.cast_smul_eq_nsmul]
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.mp f.eventually_iSup_ker_pow_eq
  refine ⟨c, fun x ⟨n, _, hx⟩ => (hf c x).symm.trans (LinearMap.mem_ker.mp ?_)⟩
  exact (hc c le_rfl).le (Submodule.mem_iSup_of_mem n (LinearMap.mem_ker.mpr ((hf n x).trans hx)))

/-- Paper: Complete Definition II.1.2.1.2, p. 140 and Definition II.1.3.2.1, p. 143. The
normalization of the associated prime-indexed prism, with the generators d_p at the primes.
`Normalized.toGlobalPrism_bounded` supplies `hbdd`. -/
@[expose] def Normalized.toNormalization (N : Normalized G)
    (hcomp : IsDerivedCompleteModule G.I (ModuleCat.of A A)) (hadic : IsAdicComplete G.I A)
    (hbdd : (G.toGlobalPrism hcomp).Bounded) : Normalization (G.toGlobalPrism hcomp) where
  bounded := hbdd
  noetherian := N.noetherian
  complete := hadic
  principal := N.principal
  torsionFree := by
    have := N.flat
    have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    exact inferInstanceAs (IsAddTorsionFree (A ⧸ G.I))
  adams_I := N.psi_I
  d p := N.d p.val
  generates p := N.generates p.val p.property.one_lt
  residue p := by
    have h := N.residue_primePow p 0
    rwa [zero_add, pow_one] at h

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The generator at p is d_p. -/
theorem Normalized.toNormalization_d (N : Normalized G)
    (hcomp : IsDerivedCompleteModule G.I (ModuleCat.of A A)) (hadic : IsAdicComplete G.I A)
    (hbdd : (G.toGlobalPrism hcomp).Bounded) (p : Nat.Primes) :
    (N.toNormalization hcomp hadic hbdd).d p = N.d p.val := by rfl

private theorem derivedCompleteModule_bot :
    IsDerivedCompleteModule (⊥ : Ideal A) (ModuleCat.of A A) := by
  intro a ha
  obtain rfl : a = 0 := ha
  apply isDerivedCompleteAt_of_isNilpotent
  simp only [zero_smul, IsNilpotent.zero]

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The completeness hypotheses of
`Normalized.toNormalization` hold together for the integral prism, where I = 0. -/
theorem intPrism_complete :
    IsDerivedCompleteModule intPrism.I (ModuleCat.of ℤ ℤ) ∧ IsAdicComplete intPrism.I ℤ := by
  rw [intPrism_I]
  exact ⟨derivedCompleteModule_bot, inferInstance⟩

/-! ### Rational jets and the factorial filtration along an ideal -/

section Jets
variable {σ : Type w}
local notation "P" => MvPolynomial σ A

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The rational jet P → (P/Kʳ)_ℚ of order r ≥ 1
along an ideal K of P. -/
@[expose] def rationalJet (K : Ideal P) (r : ℕ+) : P →+* ℚ ⊗[ℤ] (P ⧸ K ^ r.val) :=
  (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := P ⧸ K ^ r.val)).toRingHom.comp
    (Ideal.Quotient.mk (K ^ r.val))

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The jet of x is 1 ⊗ (x mod Kʳ). -/
theorem rationalJet_apply (K : Ideal P) (r : ℕ+) (x : P) :
    rationalJet K r x = 1 ⊗ₜ Ideal.Quotient.mk (K ^ r.val) x := by rfl

variable (N : Normalized G) {K : Ideal (MvPolynomial σ A)}

/-- Paper: Complete Definition II.1.4.1.1, p. 146. If IP ⊆ K the elements of S become units in
(P/Kʳ)_ℚ: the image of I is nilpotent and dₙ ≡ Φₙ(1) ≠ 0 modulo I. -/
theorem Normalized.rationalJet_isUnit (hK : G.I.map (algebraMap A P) ≤ K) (r : ℕ+)
    (s : Algebra.algebraMapSubmonoid P N.denoms) : IsUnit (rationalJet K r s.val) := by
  let g := (rationalJet K r).comp (algebraMap A P)
  have hint (k : ℤ) (hk : k ≠ 0) : IsUnit (k : ℚ ⊗[ℤ] (P ⧸ K ^ r.val)) := by
    rw [← map_intCast (algebraMap ℚ (ℚ ⊗[ℤ] (P ⧸ K ^ r.val)))]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map _
  have h : N.denoms ≤ (IsUnit.submonoid (ℚ ⊗[ℤ] (P ⧸ K ^ r.val))).comap g := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨k, hk, rfl⟩
      change IsUnit (g k)
      rw [map_intCast]
      exact hint k hk
    · rintro _ ⟨n, hn, rfl⟩
      change IsUnit (g (N.d n))
      let c : ℤ := (Polynomial.cyclotomic n ℤ).eval 1
      have hc : c ≠ 0 := by
        by_cases h : IsPrimePow n
        · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
          have : Fact p.Prime := ⟨hp⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
          simp only [c, Polynomial.eval_one_cyclotomic_prime_pow]
          exact Int.ofNat_ne_zero.mpr hp.ne_zero
        · simp only [c, Polynomial.eval_one_cyclotomic_of_not_isPrimePow hn.ne' h]
          exact one_ne_zero
      have he : N.d n - (c : A) ∈ G.I :=
        Ideal.Quotient.eq.mp ((N.residue_cyclotomic n hn).trans (map_intCast _ _).symm)
      have hnil : IsNilpotent (g (N.d n - (c : A))) := by
        refine ⟨r.val, ?_⟩
        rw [← map_pow, RingHom.comp_apply, map_pow, rationalJet, RingHom.comp_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.pow_mem_pow (hK (Ideal.mem_map_of_mem _ he)) _), map_zero]
      have hu := hnil.isUnit_add_left_of_commute (hint c hc) (Commute.all _ _)
      rwa [map_sub, map_intCast, add_sub_cancel] at hu
  obtain ⟨_, x, hx, rfl⟩ := s
  exact h hx

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The evaluation S⁻¹P → (P/Kʳ)_ℚ of actual
fractions, for IP ⊆ K. -/
@[expose] def Normalized.evaluateJet (hK : G.I.map (algebraMap A P) ≤ K) (r : ℕ+) :
    Localization (Algebra.algebraMapSubmonoid P N.denoms) →+* ℚ ⊗[ℤ] (P ⧸ K ^ r.val) :=
  IsLocalization.lift (M := Algebra.algebraMapSubmonoid P N.denoms) (N.rationalJet_isUnit hK r)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. On polynomials the evaluation of fractions is
the rational jet. -/
theorem Normalized.evaluateJet_algebraMap (hK : G.I.map (algebraMap A P) ≤ K) (r : ℕ+) (x : P) :
    N.evaluateJet hK r
        (algebraMap P (Localization (Algebra.algebraMapSubmonoid P N.denoms)) x) =
      rationalJet K r x :=
  IsLocalization.lift_eq (N.rationalJet_isUnit hK r) x

variable (c : Choice)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The ideal Mᵣ of the chosen Adams algebra: the
fractions vanishing to order r along K over ℚ. -/
@[expose] def Normalized.orderIdeal (hK : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    (r : ℕ+) : Ideal (adams N σ c K) :=
  RingHom.ker ((N.evaluateJet hK r).comp (adams N σ c K).val.toRingHom)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. A fraction lies in Mᵣ when its rational jet of
order r vanishes. -/
theorem Normalized.mem_orderIdeal_iff (hK : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    (r : ℕ+) (z : adams N σ c K) :
    z ∈ N.orderIdeal c hK r ↔ N.evaluateJet hK r z.val = 0 := by rfl

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The ideal Gᵣ = 𝔣ᵣMᵣ of the chosen Adams
algebra, written with the ideals Jₙ. -/
@[expose] def Normalized.factorialLevel (hK : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    (r : ℕ+) : Ideal (adams N σ c K) :=
  (factorialIdeal G r.val).map (algebraMap A (adams N σ c K)) * N.orderIdeal c hK r

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Defining formula Gᵣ = 𝔣ᵣMᵣ. -/
theorem Normalized.factorialLevel_def (hK : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K)
    (r : ℕ+) : N.factorialLevel c hK r =
      (factorialIdeal G r.val).map (algebraMap A (adams N σ c K)) * N.orderIdeal c hK r := by rfl

namespace Presentation
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] (U : Presentation G R σ)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. For a finite presentation the two evaluations of
fractions agree. -/
theorem tau_eq_evaluateJet (r : ℕ+) : U.tau N r.val = N.evaluateJet U.base_le_K r := by rfl

/-- Paper: Complete Definition II.1.4.1.1, p. 146. For a finite presentation the two forms of Mᵣ
agree. -/
theorem order_eq_orderIdeal (r : ℕ+) : U.order N c r.val = N.orderIdeal c U.base_le_K r := by rfl

/-- Paper: Complete Definition II.1.4.1.1, p. 146. For a finite presentation the filtration bᵣMᵣ is
the filtration 𝔣ᵣMᵣ along its ideal of equations. -/
theorem weighted_eq_factorialLevel (r : ℕ+) :
    U.weighted N c r.val = N.factorialLevel c U.base_le_K r :=
  U.weighted_eq N c r.val

end Presentation

end Jets

end Masullo.ADIV.AllOrders
