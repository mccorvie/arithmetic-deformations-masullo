module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Spectral
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Example
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements

/-! Complete, Part II, §§II.3.1–II.3.2, pp. 173–178.

Joint non-vacuity of the standing hypotheses of this section: a normalized global prism which is
`I`-crystalline, together with the denominators and the invertibility of the other generators. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Masullo.ADIV Masullo.ADIV.AllOrders

/-- Paper: Complete §II.3.1.1, p. 173. On the integral prism the coefficient ring of the divisor
of order `p` with `p` inverted is the zero ring: `D = 𝔽_p` and `p = 0` in `D`. -/
theorem intPrime_subsingleton (p : Nat.Primes)
    (M : Submonoid (ℤ ⧸ intPrism.J (primeOrder p).val)) :
    Subsingleton (Coeff (primeOrder p) (withPrime p M)) := by
  have h0 : (p.val : ℤ) ∈ intPrism.J p.val := by
    rw [intPrism_J p.val p.property.one_lt, ← intDenom_prime p]
    exact Ideal.mem_span_singleton_self _
  have hmem : (p.val : ℤ) ∈ intPrism.J (primeOrder p).val := h0
  have hzero : toCoeff (primeOrder p) (withPrime p M) (p.val : ℤ) = 0 :=
    toCoeff_eq_zero _ _ hmem
  have hunit : IsUnit (toCoeff (primeOrder p) (withPrime p M) (p.val : ℤ)) := by
    rw [toCoeff_apply]
    refine IsLocalization.map_units _ (⟨_, ?_⟩ : withPrime p M)
    exact le_sup_right (a := M) (Submonoid.mem_powers _)
  rw [hzero] at hunit
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)

/-- Paper: Complete §II.3.1.1, p. 173. Joint non-vacuity of the standing hypotheses of Lemma
II.3.1.2.1 and Theorem II.3.1.3.1: on the integral prism `(ℤ, 0, (d_n))` of Part II, Chapter 1,
all three hold at every prime `p`, for both choices of Adams algebra. Here `D[1/p]` is the zero
ring, since `J_p = (p)`; `joint` gives the nondegenerate case on the cyclotomic prism, in which
`E_n = ℚ(ζ_n)`. -/
theorem intHypotheses (p : Nat.Primes) :
    intPrism.IsICrystalline ∧
    primeDenominators intPrism p ≤ primeDenominators intPrism p ∧
    UnitsAfterPrime p (primeDenominators intPrism p) intNormalized := by
  refine ⟨intPrism_isICrystalline, le_rfl, fun m _ _ => ?_⟩
  have h := intPrime_subsingleton p (primeDenominators intPrism p)
  exact isUnit_of_subsingleton _

/-- Paper: Complete §II.3.2.1, p. 176. Joint non-vacuity of the standing hypotheses of
Proposition II.3.2.1.1 at every order `n > 1` of the integral prism: `E_n = (ℤ/d_n) ⊗ ℚ` is the
zero ring there, so the other generators are units. -/
theorem intRationalHypotheses (n : DivisorOrder) :
    intPrism.IsICrystalline ∧
    rationalDenominators intPrism n ≤ rationalDenominators intPrism n ∧
    OtherUnits intNormalized n (rationalDenominators intPrism n) := by
  refine ⟨intPrism_isICrystalline, le_rfl, fun m _ _ => ?_⟩
  have hsub : Subsingleton (Coeff n (rationalDenominators intPrism n)) := by
    have hmem : intDenom n.val ∈ intPrism.J n.val := by
      rw [intPrism_J n.val n.property]
      exact Ideal.mem_span_singleton_self _
    have hzero : toCoeff n (rationalDenominators intPrism n) (intDenom n.val) = 0 :=
      toCoeff_eq_zero _ _ hmem
    have hunit : IsUnit (toCoeff n (rationalDenominators intPrism n) (intDenom n.val)) := by
      rw [toCoeff_apply]
      have hq : (Ideal.Quotient.mk (intPrism.J n.val)) (intDenom n.val) ∈
          rationalDenominators intPrism n :=
        ⟨intDenom n.val, mem_nonZeroDivisors_of_ne_zero (intDenom_ne_zero n.val),
          congrFun (congrArg DFunLike.coe
            (RingHom.ext_int (algebraMap ℤ (ℤ ⧸ intPrism.J n.val))
              (Ideal.Quotient.mk (intPrism.J n.val)))) _⟩
      exact IsLocalization.map_units _ (⟨_, hq⟩ : rationalDenominators intPrism n)
    rw [hzero] at hunit
    exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
  exact isUnit_of_subsingleton _

/-! ### The cyclotomic prism: witnesses on a nonzero fibre -/

section Cyclotomic
open Masullo.ADII.Hab (IsLEta)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ

section uht_joint_helpers
open Polynomial
variable {G : AllOrders.Prism (Polynomial ℤ)} {N : AllOrders.Normalized G}

private theorem uht_mk_C (J : Ideal (Polynomial ℤ)) (c : ℤ) :
    Ideal.Quotient.mk J (C c) = algebraMap ℤ (Polynomial ℤ ⧸ J) c := by
  have e := map_intCast (C : ℤ →+* Polynomial ℤ) c
  rw [Int.cast_id] at e
  rw [e, map_intCast, eq_intCast]

private theorem uht_const_mem (hG : CyclotomicBase G N) (n : DivisorOrder) (z : ℤ)
    (hz : C z ∈ G.J n.val) : z = 0 := by
  rw [hG.divisors n.val n.property, Ideal.mem_span_singleton] at hz
  obtain ⟨g, hg⟩ := hz
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero] at hg
    exact C_eq_zero.mp hg
  · have hdeg := congrArg natDegree hg
    rw [natDegree_C, (cyclotomic.monic n.val ℤ).natDegree_mul' hg0, natDegree_cyclotomic] at hdeg
    have h1 : 0 < Nat.totient n.val := Nat.totient_pos.mpr (Nat.zero_lt_of_lt n.property)
    omega

private theorem uht_zero_notMem (hG : CyclotomicBase G N) (n : DivisorOrder) :
    (0 : Polynomial ℤ ⧸ G.J n.val) ∉ rationalDenominators G n := by
  rintro ⟨z, hz, h0⟩
  have hz0 : z = 0 := by
    refine uht_const_mem hG n z ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, uht_mk_C]
    exact h0
  exact nonZeroDivisors.ne_zero hz hz0

private theorem uht_nontrivial (hG : CyclotomicBase G N) (n : DivisorOrder)
    (M : Submonoid (Polynomial ℤ ⧸ G.J n.val)) (hM : M ≤ rationalDenominators G n) :
    Nontrivial (Coeff n M) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' : algebraMap (Polynomial ℤ ⧸ G.J n.val) (Coeff n M) 0 =
      algebraMap (Polynomial ℤ ⧸ G.J n.val) (Coeff n M) 1 := by
    rw [map_zero, map_one]
    exact h
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M (Coeff n M)).mp h'
  have hc0 : c.val = 0 := by
    simpa only [mul_zero, mul_one] using hc.symm
  exact uht_zero_notMem hG n (hc0 ▸ hM c.property)

private theorem uht_prime_le (p : Nat.Primes) :
    primeDenominators G p ≤ rationalDenominators G (primeOrder p) := by
  refine Submonoid.monotone_map fun z hz => mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
  rw [Masullo.ADII.Hab.PrimePower.mem_pComplement_iff] at hz
  exact hz (h0 ▸ dvd_zero _)

private theorem uht_withPrime_le (p : Nat.Primes) :
    withPrime p (primeDenominators G p) ≤ rationalDenominators G (primeOrder p) := by
  refine sup_le (uht_prime_le p) (Submonoid.powers_le.mpr ?_)
  refine ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast p.property.ne_zero), ?_⟩
  exact map_natCast _ _

private theorem uht_exists_pow_mul (p : Nat.Primes) {z : ℤ} (hz : z ≠ 0) :
    ∃ (e : ℕ) (z' : ℤ), ¬ ((p.val : ℤ) ∣ z') ∧ z = (p.val : ℤ) ^ e * z' := by
  obtain ⟨e, m, hm, hzm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hz)
    p.val p.property.ne_one
  rcases Int.natAbs_eq z with h | h
  · refine ⟨e, m, by exact_mod_cast hm, ?_⟩
    rw [h, hzm]
    push_cast
    ring
  · refine ⟨e, -(m : ℤ), fun hd => hm (by exact_mod_cast (dvd_neg.mp hd)), ?_⟩
    rw [h, hzm]
    push_cast
    ring

private theorem uht_le_withPrime (p : Nat.Primes) :
    rationalDenominators G (primeOrder p) ≤ withPrime p (primeDenominators G p) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e, z', hz', rfl⟩ := uht_exists_pow_mul p (nonZeroDivisors.ne_zero hz)
  rw [map_mul, map_pow]
  refine Submonoid.mul_mem _ (le_sup_right (a := primeDenominators G p) ?_)
    (le_sup_left (b := Submonoid.powers _) ?_)
  · rw [map_natCast]
    exact Submonoid.pow_mem _ (Submonoid.mem_powers _) e
  · exact ⟨z', (Masullo.ADII.Hab.PrimePower.mem_pComplement_iff p z').mpr hz', rfl⟩

private theorem uht_cyclotomic_modp (p : Nat.Primes) :
    cyclotomic p.val ℤ - (X - 1) ^ (p.val - 1) ∈ Ideal.span {(p.val : Polynomial ℤ)} := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have h1 := cyclotomic_mul_prime_pow_eq (ZMod p.val) (p := p.val) (m := 1)
    (by rw [Nat.dvd_one]; exact p.property.ne_one) (k := 1) one_pos
  rw [pow_one, mul_one, cyclotomic_one, pow_zero] at h1
  have hker : cyclotomic p.val ℤ - (X - 1) ^ (p.val - 1) ∈
      RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod p.val))) := by
    rw [RingHom.mem_ker, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow,
      map_cyclotomic_int, h1]
    simp
  rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span,
    Set.image_singleton, C_eq_natCast] at hker
  exact hker

private theorem uht_crystalline (hG : CyclotomicBase G N) : G.IsICrystalline := by
  intro r hr
  refine Set.Finite.subset ((Set.finite_le_nat r).preimage Subtype.val_injective.injOn) ?_
  intro p hp
  by_contra hpr
  apply hp
  have hpr' : r ≤ p.val - 1 := by
    have h1 := p.property.one_lt
    have h2 : ¬ p.val ≤ r := hpr
    omega
  rw [hG.divisors p.val p.property.one_lt, Ideal.span_singleton_le_iff_mem, hG.equation,
    Ideal.span_singleton_pow]
  have hpow : (X - 1 : Polynomial ℤ) ^ (p.val - 1) ∈ Ideal.span {(X - 1 : Polynomial ℤ) ^ r} :=
    Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hpr')
  have hdec : cyclotomic p.val ℤ = (cyclotomic p.val ℤ - (X - 1) ^ (p.val - 1)) +
      (X - 1) ^ (p.val - 1) := by ring
  rw [hdec]
  exact Submodule.add_mem_sup (uht_cyclotomic_modp p) hpow

end uht_joint_helpers

/-- Paper: Complete §§II.3.1.1 and II.3.2.1, pp. 173 and 176, and Example II.3.2.1.2, p. 177. Joint
non-vacuity with nonzero coefficient rings: on the cyclotomic prism `ℤ[q]` with `d_n = Φ_n(q)`,
which is `I`-crystalline, the hypotheses of the rational comparison hold at every order `n > 1`
with `E_n ≠ 0`, and those of the comparison at `p` hold at every prime with both `D ≠ 0` and
`D[1/p] ≠ 0`. With `basePoint` this also gives an instance of the hypotheses of Proposition
II.3.1.3.2. -/
theorem joint :
    ∃ (G : AllOrders.Prism S) (N : AllOrders.Normalized G),
      CyclotomicBase G N ∧ G.IsICrystalline ∧
      (∀ n : DivisorOrder, Nontrivial (Coeff n (rationalDenominators G n)) ∧
        OtherUnits N n (rationalDenominators G n)) ∧
      (∀ p : Nat.Primes, let M := primeDenominators G p
        Nontrivial (Coeff (primeOrder p) M) ∧
        Nontrivial (Coeff (primeOrder p) (withPrime p M)) ∧ UnitsAfterPrime p M N) := by
  obtain ⟨G, N, hG⟩ := exists_cyclotomicBase
  refine ⟨G, N, hG, uht_crystalline hG, fun n => ⟨uht_nontrivial hG n _ le_rfl, ?_⟩, fun p => ?_⟩
  · intro m hm hmn
    rw [hG.generator m hm]
    exact toCoeff_cyclotomic_isUnit hG n _ le_rfl hmn
  · refine ⟨uht_nontrivial hG (primeOrder p) _ (uht_prime_le p),
      uht_nontrivial hG (primeOrder p) _ (uht_withPrime_le p), ?_⟩
    intro m hm hmp
    rw [hG.generator m hm]
    exact toCoeff_cyclotomic_isUnit hG (primeOrder p) _ (uht_le_withPrime p) hmp

variable {G : AllOrders.Prism S} {N : AllOrders.Normalized G}

/-- Paper: Complete Proposition II.3.2.1.1, p. 177, and Example II.3.2.1.2, p. 178. Non-vacuity of
the hypothesis on the décalage: the cochains of the torus have a décalage along `d_n = Φ_n(q)` and
along the full `q`-integer `[n]_q`. -/
theorem witnessEta (hG : CyclotomicBase G N) (n : DivisorOrder) :
    let C := DerivedCategory.Q.obj ((cochains S).obj ((colimitAlgebra N .all).obj (torus G)))
    (∃ K, IsLEta (N.d n.val) C K) ∧ (∃ K, IsLEta (qInt n.val) C K) := by
  intro C
  refine ⟨Masullo.ADII.Hab.exists_isLEta ?_ C, Masullo.ADII.Hab.exists_isLEta ?_ C⟩
  · rw [hG.generator n.val n.property]
    exact (Polynomial.cyclotomic.monic n.val ℤ).isRegular.left
  · exact (Polynomial.monic_geom_sum_X n.ne_zero).isRegular.left

/-- Paper: Complete §II.3.1.1, p. 173, and Proposition II.3.2.1.1, p. 177. Joint non-vacuity of the
hypotheses of `respectsClasses_unique`, `generator_differential` and the décalage on the torus over
`E_n = ℚ(ζ_n)`: for one generating set the cochains are termwise `t`-regular, the décalage exists,
and some comparison map satisfies all the rules of `RespectsClasses` and is nonzero on the
differential `d(v ⊗ 1)` of one of the generators. -/
theorem witnessClasses (hG : CyclotomicBase G N) (n : DivisorOrder) (k : AllOrders.Choice)
    (hk : k = .all ∨ n.val.Prime) :
    let M := rationalDenominators G n
    let R := torus G
    ∃ (V : GeneratingSet R) (v : V.val),
      let B := (fixedAlgebra N k).obj ⟨R,V⟩
      (∀ i, IsSMulRegular (((cochains S).obj B).X i) (N.d n.val)) ∧
      (∃ K, IsLEta (N.d n.val) (DerivedCategory.Q.obj ((cochains S).obj B)) K) ∧
      ∃ γ : ∀ i : ℕ, ((forms n M).obj R).X i →ₗ[Coeff n M] (cohomology n M i).obj B,
        RespectsClasses n M N k R V (𝟙 _) (fun i ω c => γ i ω = c) ∧
        γ 1 (((forms n M).obj R).d 0 1 (functionForm n M R (1 ⊗ₜ[S ⧸ G.I] v.val))) ≠ 0 := by
  sorry

end Cyclotomic

end Masullo.PartII.Chapter3.UncompletedHodgeTate
