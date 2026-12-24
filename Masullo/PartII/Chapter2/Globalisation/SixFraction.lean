module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Generators
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! # The sixth Adams fraction at the characteristic-three point

Complete, Proposition II.2.3.1.2, pp. 165–166. We use the second specialization on
p. 166 directly. Keep q indeterminate and evaluate the variables at square roots
of their residues. The fractions then give rational functions regular at −1.
The denominator clearing argument also handles the iterates of δ at 3.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Six
open ADIV.AllOrders Polynomial TauCeti
open scoped nonZeroDivisors

/-- Paper: Complete Proposition II.2.3.1.2, p. 165. The Adams operations and divisors
of the cyclotomic base used in the fraction calculation. -/
public structure Hyp (G : Prism ℤ[X]) : Prop where
  psi_X (n : ℕ) (hn : n ≠ 0) : G.psi n hn X = X ^ n
  divisor (n : ℕ) (hn : 1 < n) : G.J n = Ideal.span {Polynomial.cyclotomic n ℤ}

section
variable {B L : Type} [CommRing B] [CommRing L] [Algebra B L]

-- As in the order-fifteen example in Globalisation, clear denominators inside
-- the fraction algebra. The ambient localization inverts the residue characteristic.
private def clearedFractions (S : Submonoid B) (L : Type) [CommRing L] [Algebra B L] :
    Subalgebra B L where
  carrier := {z | ∃ t ∈ S, ∃ y : B, algebraMap B L t * z = algebraMap B L y}
  algebraMap_mem' x := ⟨1, S.one_mem, x, by rw [map_one, one_mul]⟩
  one_mem' := ⟨1, S.one_mem, 1, mul_one _⟩
  zero_mem' := ⟨1, S.one_mem, 0, by rw [mul_zero, map_zero]⟩
  add_mem' := by
    rintro x z ⟨s, hs, y, hy⟩ ⟨t, ht, w, hw⟩
    refine ⟨s*t, S.mul_mem hs ht, t*y+s*w, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hy, ← hw]
    ring
  mul_mem' := by
    rintro x z ⟨s, hs, y, hy⟩ ⟨t, ht, w, hw⟩
    refine ⟨s*t, S.mul_mem hs ht, y*w, ?_⟩
    rw [map_mul, map_mul, ← hy, ← hw]
    ring

-- If t clears x, then φ(t) * t^p clears δ(x) by the product formula.
private theorem delta_mem_clearedFractions (p : ℕ) [Fact p.Prime] [DeltaRing p L]
    (φ : B →+* B) (S : Submonoid B) (st : ∀ t ∈ S, φ t ∈ S)
    (hf : ∀ t, DeltaRing.frobenius p L (algebraMap B L t) = algebraMap B L (φ t))
    (hd : ∀ t, ∃ y, DeltaRing.delta p (algebraMap B L t) = algebraMap B L y)
    (z : L) (hz : z ∈ clearedFractions S L) : DeltaRing.delta p z ∈ clearedFractions S L := by
  obtain ⟨t, ht, y, hy⟩ := hz
  obtain ⟨v, hv⟩ := hd t
  obtain ⟨w, hw⟩ := hd y
  refine ⟨φ t * t ^ p, S.mul_mem (st _ ht) (S.pow_mem ht _), t ^ p * w - y ^ p * v, ?_⟩
  rw [map_mul, map_pow, ← hf, DeltaRing.frobenius_apply, map_sub, map_mul, map_mul,
    map_pow, map_pow, ← hw, ← hv, ← hy, DeltaRing.delta_mul]
  ring

end

section
variable {B E k : Type} [CommRing B] [CommRing E] [IsDomain E] [Field k]
variable (τ : B →+* E) (ρ : E →+* k) (L : Type) [CommRing L] [Algebra B L]

-- The specialization τ sends y/t to a rational function. The second equation
-- expresses the same function as d/c with c nonvanishing at the point ρ.
private def regularFractions : Subalgebra B L where
  carrier := {z | ∃ t y : B, τ t ≠ 0 ∧ algebraMap B L t * z = algebraMap B L y ∧
    ∃ c d : E, ρ c ≠ 0 ∧ c * τ y = τ t * d}
  algebraMap_mem' y := ⟨1, y, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul],
    1, τ y, by rw [map_one]; exact one_ne_zero, by rw [map_one]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, mul_one _, 1, 1,
    by rw [map_one]; exact one_ne_zero, by rw [one_mul, mul_one]⟩
  zero_mem' := ⟨1, 0, by rw [map_one]; exact one_ne_zero, by rw [mul_zero, map_zero], 1, 0,
    by rw [map_one]; exact one_ne_zero, by rw [map_zero, mul_zero, mul_zero]⟩
  add_mem' := by
    rintro x z ⟨s, y, hs, hy, c, d, hc, hd⟩ ⟨t, w, ht, hw, a, b, ha, hb⟩
    refine ⟨s*t, t*y+s*w, by rw [map_mul]; exact mul_ne_zero hs ht, ?_, c*a, a*d+c*b,
      by rw [map_mul]; exact mul_ne_zero hc ha, ?_⟩
    · rw [map_mul, map_add, map_mul, map_mul, ← hy, ← hw]; ring
    · rw [map_add, map_mul, map_mul, map_mul]
      linear_combination a * τ t * hd + c * τ s * hb
  mul_mem' := by
    rintro x z ⟨s, y, hs, hy, c, d, hc, hd⟩ ⟨t, w, ht, hw, a, b, ha, hb⟩
    refine ⟨s*t, y*w, by rw [map_mul]; exact mul_ne_zero hs ht, ?_, c*a, d*b,
      by rw [map_mul]; exact mul_ne_zero hc ha, ?_⟩
    · rw [map_mul, map_mul, ← hy, ← hw]; ring
    · rw [map_mul, map_mul, mul_mul_mul_comm c, hd, hb, mul_mul_mul_comm]

private theorem regular_of_denominator {t y : B} (z : L) (ht : ρ (τ t) ≠ 0)
    (h : algebraMap B L t * z = algebraMap B L y) : z ∈ regularFractions τ ρ L :=
  ⟨t, y, fun e => ht (by rw [e, map_zero]), h, τ t, τ y, ht, rfl⟩

end

section
local notation "A" => ℤ[X]
variable {G : Prism A} (N : Normalized G) {σ : Type} {k : Type} [Field k] [CharP k 3]
variable (r : σ → k)
local notation "B" => MvPolynomial σ A
local notation "L" => Localization (Algebra.algebraMapSubmonoid B N.denoms)
local notation "Lp" p => Localization (Algebra.algebraMapSubmonoid B (N.primeDenoms p))
local notation "φ" => Polynomial.mapRingHom (Int.castRingHom k)
local notation "τ" => (MvPolynomial.eval₂Hom φ (fun i => C (r i)))
local notation "ρ" => (Polynomial.evalRingHom (-1 : k))
local notation "ε" => (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Int.castRingHom k) 1)
  (fun i => r i ^ 2))

private theorem denominator_orders (hG : Hyp G) (n : ℕ) (hn : 1 < n) :
    φ (N.d n) ≠ 0 ∧ (ρ (φ (N.d n)) = 0 → ∃ a : ℕ, n = 3^a * 2) := by
  have he : N.d n ∣ cyclotomic n ℤ := by
    rw [← Ideal.mem_span_singleton, N.generates _ hn, hG.divisor _ hn]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hd : φ (N.d n) ∣ cyclotomic n k := by
    simpa only [Polynomial.coe_mapRingHom, map_cyclotomic] using map_dvd φ he
  refine ⟨fun h => cyclotomic_ne_zero n k (zero_dvd_iff.mp (h ▸ hd)), ?_⟩
  intro h
  have hu := map_dvd ρ hd
  rw [h, zero_dvd_iff] at hu
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_zero_of_lt hn) 3 (by decide)
  have : NeZero (m : k) := ⟨fun e => hm ((CharP.cast_eq_zero_iff k 3 m).mp e)⟩
  have hi : IsPrimitiveRoot (-1 : k) m :=
    (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := 3) (k := a)).mp hu
  exact ⟨a, congrArg (3 ^ a * ·) (hi.unique (IsPrimitiveRoot.neg_one 3 (by decide)))⟩

-- Modulo dₙ we have qⁿ = 1. For n = 2 · 3ᵃ, specializing ψⁿ(y) therefore
-- gives the 3ᵃ-th power of the relation evaluated at the squared residues.
private theorem denominator_dvd_numerator (hG : Hyp G) (n : ℕ) (hn : 1 < n)
    (a : ℕ) (ha : n = 3^a * 2)
    (y : B) (hy : ε y = 0) : φ (N.d n) ∣ τ (polyPsi G σ n (Nat.ne_zero_of_lt hn) y) := by
  let I := Ideal.span {φ (N.d n)}
  let j := Ideal.Quotient.mk I
  let l := (j.comp C).comp (iterateFrobenius k 3 a)
  let m := polyPsi G σ n (Nat.ne_zero_of_lt hn)
  have hd : N.d n ∣ Polynomial.X^n - 1 := by
    rw [← Ideal.mem_span_singleton, N.generates _ hn, hG.divisor _ hn, Ideal.mem_span_singleton]
    exact cyclotomic.dvd_X_pow_sub_one _ _
  have hx : j (Polynomial.X ^ n) = 1 := by
    rw [← sub_eq_zero, ← j.map_one, ← j.map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X] using map_dvd φ hd
  have he : j.comp ((τ).comp m) = l.comp ε := by
    refine MvPolynomial.ringHom_ext' ?_ ?_
    · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq, m, polyPsi_C]
      simp only [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, hG.psi_X,
        Polynomial.coe_eval₂RingHom, eval₂_X, map_one, Polynomial.coe_mapRingHom,
        Polynomial.map_pow, Polynomial.map_X, hx]
    · intro i
      simp only [RingHom.comp_apply, m, polyPsi_X, map_pow, MvPolynomial.eval₂Hom_X']
      rw [ha, Nat.mul_comm (3^a), pow_mul]
      simp only [l, RingHom.comp_apply, iterateFrobenius_def, map_pow]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  exact (RingHom.congr_fun he y).trans (by rw [RingHom.comp_apply, hy, map_zero])

private theorem regular_adams_fraction (hG : Hyp G) (n : ℕ) (hn : 1 < n)
    (y : B) (hy : ε y = 0) {D : Type} [CommRing D] [Algebra B D] (z : D)
    (hz : algebraMap B D (algebraMap A B (N.d n)) * z =
      algebraMap B D (polyPsi G σ n (Nat.ne_zero_of_lt hn) y)) : z ∈ regularFractions τ ρ D := by
  obtain ⟨hd, hp⟩ := denominator_orders (k := k) N hG n hn
  by_cases h : ρ (φ (N.d n)) = 0
  · obtain ⟨a, ha⟩ := hp h
    obtain ⟨w, hw⟩ := denominator_dvd_numerator N r hG n hn a ha y hy
    refine ⟨algebraMap A B (N.d n), polyPsi G σ n (Nat.ne_zero_of_lt hn) y, ?_, hz,
      1, w, by rw [map_one]; exact one_ne_zero, ?_⟩
    · rwa [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
    · rw [one_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, hw]
  · exact regular_of_denominator τ ρ D z
      (by rwa [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]) hz

private theorem prime_denominator_ne (hG : Hyp G) (p : Nat.Primes) (i : ℕ)
    (hi : i ≠ 0 ∨ p.val ≠ 2) :
    ρ (φ (N.d (p.val ^ (i+1)))) ≠ 0 := by
  intro h
  have hn := Nat.one_lt_pow i.succ_ne_zero p.property.one_lt
  obtain ⟨a, ha⟩ := (denominator_orders N hG _ hn).2 h
  have hd : 2 ∣ p.val ^ (i+1) := ha.symm ▸ dvd_mul_left _ _
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two p.property).mp
    (Nat.prime_two.dvd_of_dvd_pow hd)
  have hi' := hi.resolve_right (not_not.mpr he.symm)
  have hd4 : 4 ∣ p.val ^ (i+1) := by
    rw [← he]
    exact pow_dvd_pow 2 (show 2 ≤ i+1 by omega)
  rw [ha] at hd4
  have hh : 2 ∣ 3^a := (mul_dvd_mul_iff_right (by decide : (2 : ℕ) ≠ 0)).mp hd4
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hh)

-- All positive Frobenius iterates of the prime denominator are nonzero at −1.
-- At 2 the initial denominator vanishes. Cancel it first, then use that 2 is a unit
-- in characteristic 3 to keep δ(w) = (φ(w) − w²)/2 regular.
private theorem primeFractions_regular (hG : Hyp G) (p : Nat.Primes)
    (K : Ideal B) (hK : ∀ y ∈ K, ε y = 0) : primeFractions N σ p K ≤ regularFractions τ ρ (Lp p) := by
  let m := polyPsi G σ p.val p.property.ne_zero
  let u := (ρ).comp τ
  let S : Submonoid B :=
    { carrier := {t | ∀ i : ℕ, i ≠ 0 ∨ p.val ≠ 2 → u (m^[i] t) ≠ 0}
      one_mem' := fun i _ => by rw [iterate_map_one, map_one]; exact one_ne_zero
      mul_mem' := fun {x y} hx hy i hi => by
        rw [iterate_map_mul, map_mul]; exact mul_ne_zero (hx i hi) (hy i hi) }
  have ht : algebraMap A B (N.d p.val) ∈ S := by
    have hd (i : ℕ) : m^[i] (algebraMap A B (N.d p.val)) ∣
        algebraMap A B (N.d (p.val ^ (i+1))) := by
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨c, hc⟩ := psi_denom N p i
        rw [Function.iterate_succ_apply']
        refine (map_dvd m ih).trans ?_
        rw [polyPsi_C, hc, map_mul]
        exact dvd_mul_right _ _
    intro i hi h
    have e := map_dvd u (hd i)
    rw [h, zero_dvd_iff] at e
    apply prime_denominator_ne (k := k) N hG p i hi
    simpa only [u, RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C] using e
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨D, hm, hδ, hd⟩ := PrimeReduction.localizedDelta_spec N σ p
  have hδS (w : Lp p) (hw : w ∈ clearedFractions S (Lp p)) :
      primeDelta N σ p w ∈ clearedFractions S (Lp p) := by
    rw [← hδ]
    exact delta_mem_clearedFractions p.val m S (fun t h i _ => h (i+1) (Or.inl i.succ_ne_zero))
      (fun t => by rw [hm]; exact primePhi_algebraMap N σ p t) hd w hw
  by_cases hp : p.val = 2
  · let F := regularFractions τ ρ (Lp p)
    suffices primeFractions N σ p K ≤ F ⊓ clearedFractions S (Lp p) from this.trans inf_le_left
    apply sInf_le
    constructor
    · exact fun y hy => ⟨regular_adams_fraction N r hG p.val p.property.one_lt y (hK _ hy) _
        (mul_primeFraction N σ p y), _, ht, _, mul_primeFraction N σ p y⟩
    · intro w hw
      have hφw : primePhi N σ p w ∈ F := by
        obtain ⟨t, ht', y, hy⟩ := hw.2
        have e := congrArg (primePhi N σ p) hy
        rw [map_mul, primePhi_algebraMap, primePhi_algebraMap] at e
        exact regular_of_denominator τ ρ _ _ (ht' 1 (Or.inl one_ne_zero)) e
      have hi : Ring.inverse (p.val : Lp p) ∈ F := by
        have hu : IsUnit (p.val : Lp p) := by
          have h := IsLocalization.map_units (Lp p) (⟨_, (p.val : A),
            Submonoid.subset_closure (Or.inl rfl), rfl⟩ :
            Algebra.algebraMapSubmonoid B (N.primeDenoms p))
          simpa only [map_natCast] using h
        apply regular_of_denominator τ ρ _ _ (t := (p.val : B)) (y := 1)
        · rw [map_natCast, map_natCast, Ne, CharP.cast_eq_zero_iff k 3, hp]; decide
        · rw [map_natCast, map_one, Ring.mul_inverse_cancel _ hu]
      exact ⟨F.mul_mem hi (F.sub_mem hφw (F.pow_mem hw.1 _)), hδS w hw.2⟩
  · have hclear : primeFractions N σ p K ≤ clearedFractions S (Lp p) := by
      apply sInf_le
      exact ⟨fun y _ => ⟨_, ht, _, mul_primeFraction N σ p y⟩, hδS⟩
    intro w hw
    obtain ⟨t, ht', y, hy⟩ := hclear hw
    exact regular_of_denominator τ ρ _ _ (ht' 0 (Or.inr hp)) hy

private theorem adams_regular (hG : Hyp G)
    (K : Ideal B) (hK : ∀ y ∈ K, ε y = 0) : adams N σ .all K ≤ regularFractions τ ρ L := by
  apply Algebra.adjoin_le
  rintro z (hz | ⟨n, hn, y, hy, rfl⟩)
  · suffices fractions N σ K ≤ regularFractions τ ρ L from this hz
    apply Algebra.adjoin_le
    intro w hw
    obtain ⟨p, v, hv, rfl⟩ := Set.mem_iUnion.mp hw
    obtain ⟨t, y, ht, hty, h⟩ := primeFractions_regular N r hG p K hK hv
    refine ⟨t, y, ht, ?_, h⟩
    simpa only [map_mul, AlgHom.commutes] using congrArg (primeInclude N σ p) hty
  · apply regular_adams_fraction N r hG n hn.1 y (hK _ hy)
    rw [← IsScalarTower.algebraMap_apply, ← mul_assoc, (mixed_isUnit N σ n hn).mul_val_inv,
      one_mul, psiNat_of_ne _ _ (Nat.ne_zero_of_lt hn.1)]

-- If V − 8 = t · b/a with τ(b/a) = d/c regular at −1, then vV = w gives
-- τ(t)d + 8c = 0 after cancellation. At −1 this contradicts ρ(c) ≠ 0.
private theorem specialization_contradiction {D E : Type} [CommRing D] [CommRing E] [IsDomain E]
    (u : D →+* E) (e : E →+* k) (v t w a b : D) (c d : E)
    (ht : e (u t) = 0) (hv : u v ≠ 0) (hw : u w = 0)
    (ha : u a ≠ 0) (he : v * (t * b + 8 * a) = w * a)
    (hs : e c ≠ 0) (hc : c * u b = u a * d) : False := by
  have h := congrArg u he
  rw [map_mul, map_add, map_mul, map_mul, map_ofNat, map_mul, hw, zero_mul] at h
  have h' := (mul_eq_zero.mp h).resolve_left hv
  have hy : u a * (u t * d + 8 * c) = 0 := by
    linear_combination c * h' - u t * hc
  have hh := congrArg e ((mul_eq_zero.mp hy).resolve_left ha)
  rw [map_add, map_mul, map_mul, map_ofNat, ht, zero_mul, zero_add, map_zero] at hh
  have he8 : (8 : k) ≠ 0 := by
    have h8 : ((8 : ℕ) : k) ≠ 0 := (CharP.cast_eq_zero_iff k 3 8).not.mpr (by decide)
    simpa only [Nat.cast_ofNat] using h8
  exact mul_ne_zero he8 hs hh

private theorem not_dvd_of_regular {D E : Type} [CommRing D] [CommRing E] [IsDomain E]
    (u : D →+* E) (e : E →+* k) {M : Type} [CommRing M] [Algebra D M]
    (hi : Function.Injective (algebraMap D M))
    (F : Subalgebra D M) (hF : F ≤ regularFractions u e M)
    (v t w : D) (ht : e (u t) = 0) (hv : u v ≠ 0) (hw : u w = 0)
    (V : F) (hV : algebraMap D F v * V = algebraMap D F w) :
    ¬ algebraMap D F t ∣ V - 8 := by
  rintro ⟨z, hz⟩
  obtain ⟨a, b, ha, hb, c, d, hc, hd⟩ := hF z.property
  apply specialization_contradiction u e v t w a b c d ht hv hw ha _ hc hd
  have hb' : algebraMap D F a * z = algebraMap D F b := Subtype.ext hb
  have h : Function.Injective (algebraMap D F) := fun _ _ h => hi (congrArg Subtype.val h)
  apply h
  rw [map_mul, map_add, map_mul, map_mul, map_ofNat, map_mul, ← hb', ← hV,
    sub_eq_iff_eq_add.mp hz]
  ring

/-- Paper: Complete Proposition II.2.3.1.2, p. 166. The second specialization
detects the class of V − 8 modulo q + 1. -/
public theorem detect_six (hG : Hyp G) (K : Ideal B)
    (hK : ∀ y ∈ K, ε y = 0) (i : σ) (hi : r i = 0)
    (V : adams N σ .all K) (hV : algebraMap B (adams N σ .all K)
      (MvPolynomial.C (cyclotomic 6 ℤ)) * V =
      algebraMap B _ (MvPolynomial.X i ^ 6 - 3)) :
    ¬ algebraMap B (adams N σ .all K) (MvPolynomial.C (Polynomial.X + 1)) ∣ V - 8 := by
  have he : N.denoms ≤ nonZeroDivisors A := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨m, hm, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
    · rintro _ ⟨n, hn, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (N.regular n hn).ne_zero
  have hinj : Function.Injective (algebraMap B L) := by
    apply IsLocalization.injective L (M := Algebra.algebraMapSubmonoid B N.denoms)
    rintro _ ⟨x, hx, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (MvPolynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero (he hx)))
  refine not_dvd_of_regular τ ρ hinj _ (adams_regular N r hG K hK) _ _ _ ?_ ?_ ?_ V hV
  · rw [MvPolynomial.eval₂Hom_C, map_add, map_one, Polynomial.coe_mapRingHom, Polynomial.map_X,
        map_add, map_one, Polynomial.coe_evalRingHom, eval_X, neg_add_cancel]
  · rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom, map_cyclotomic]
    exact cyclotomic_ne_zero _ _
  · have h3 : (3 : k[X]) = 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero k[X] 3)
    rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', hi, map_zero, zero_pow (by decide : 6 ≠ 0),
      map_ofNat, h3, sub_zero]

end

section
variable {D : Type} [CommRing D]

private theorem cubing_identity (t v T U V : D) (hv : v = t^2 + 3*(1-t))
    (hU : t * U = T^2 - 3) (hV : v * V = T^6 - 3) :
    v * (V - t*U^3) = 3*(8 + 9*t*U + 3*t^2*U^2 - (1-t)*t*U^3) := by
  have hh : T^6 = (3 + t*U)^3 := by rw [hU]; ring
  rw [mul_sub, hV, hh, hv]
  ring

private theorem six_cocycle (t v : D) (hv : v = t^2 + 3*(1-t)) (hr : IsLeftRegular v)
    (T U V : D) (hU : t * U = T^2 - 3) (hV : v * V = T^6 - 3)
    (T' U' V' : D) (hU' : t * U' = T'^2 - 3) (hV' : v * V' = T'^6 - 3)
    {E : Type} [CommRing E] (j : D →+* E) (hj : j t = 0) :
    3 * (j V - 8) = 0 ∧ j V = j V' := by
  let b (x : D) := 8 + 9*t*x + 3*t^2*x^2 - (1-t)*t*x^3
  have hb (x : D) : j (b x) = 8 := by
    simp only [b, map_add, map_sub, map_mul, map_pow, hj, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, add_zero, sub_zero, map_ofNat]
  have h : v * (V - t*U^3) = 3 * b U := cubing_identity t v T U V hv hU hV
  have h' : v * (V' - t*U'^3) = 3 * b U' := cubing_identity t v T' U' V' hv hU' hV'
  have he : (V - t*U^3) * b U' = (V' - t*U'^3) * b U := by
    apply hr
    change v * _ = v * _
    rw [← mul_assoc, ← mul_assoc, h, h', mul_right_comm]
  have h₁ := congrArg j h
  have h₂ := congrArg j h'
  have h₃ := congrArg j he
  simp only [hv, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hj, hb, zero_mul,
    zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add, mul_one] at h₁ h₂ h₃
  constructor
  · linear_combination h₁
  · linear_combination 3*h₁ - 3*h₂ - h₃

/-- Paper: Complete Proposition II.2.3.1.2, p. 165. Cancellation before reduction
gives the two-position congruence, and each class is killed by 3. -/
public theorem congruence [Algebra ℤ[X] D]
    (T U V T' U' V' : D)
    (hr : IsLeftRegular (algebraMap ℤ[X] D (cyclotomic 6 ℤ)))
    (hU : algebraMap ℤ[X] D (X + 1) * U = T^2 - 3)
    (hV : algebraMap ℤ[X] D (cyclotomic 6 ℤ) * V = T^6 - 3)
    (hU' : algebraMap ℤ[X] D (X + 1) * U' = T'^2 - 3)
    (hV' : algebraMap ℤ[X] D (cyclotomic 6 ℤ) * V' = T'^6 - 3) :
    algebraMap ℤ[X] D (X + 1) ∣ 3 * (V - 8) ∧
    algebraMap ℤ[X] D (X + 1) ∣ (V - 8) - (V' - 8) := by
  let t := algebraMap ℤ[X] D (X + 1)
  let v := algebraMap ℤ[X] D (cyclotomic 6 ℤ)
  have hv : v = t^2 + 3*(1-t) := by
    simp only [v, t, cyclotomic_six, map_add, map_sub, map_pow, map_one]
    ring
  let j := Ideal.Quotient.mk (Ideal.span {t})
  have hj : j t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨ha, hb⟩ := six_cocycle t v hv hr T U V hU hV T' U' V' hU' hV' j hj
  have hd (x : D) (h : j x = 0) : t ∣ x :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact ⟨hd _ (by rw [map_mul, map_sub, map_ofNat, map_ofNat, ha]),
    hd _ (by rw [map_sub, map_sub, map_sub, hb, sub_self])⟩

end

section
local notation "A" => ℤ[X]
variable {G : Prism A} (N : Normalized G) {σ : Type}
local notation "B" => MvPolynomial σ A
local notation "L" => Localization (Algebra.algebraMapSubmonoid B N.denoms)

private theorem six_mixed : ADIV.MixedOrders.IsMixed 6 :=
  (ADIV.MixedOrders.isMixed_iff 6).mpr ⟨by decide, ⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩,
    fun e => (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val e), by decide, by decide⟩

/-- Paper: Complete Proposition II.2.3.1.2, p. 165. Both divisions exist in the
all-orders algebra, and Φ₆ is regular there. -/
public theorem six_div (hG : Hyp G) (K : Ideal B)
    (i : σ) (hi : MvPolynomial.X i - 3 ∈ K) :
    let F := adams N σ .all K
    let T := algebraMap B F (MvPolynomial.X i)
    let t := algebraMap A F (Polynomial.X + 1)
    let v := algebraMap A F (cyclotomic 6 ℤ)
    IsLeftRegular v ∧ t ∣ T^2 - 3 ∧ v ∣ T^6 - 3 := by
  intro F T t v
  let x : B := MvPolynomial.X i - 3
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hd (n : ℕ) (hn : 1 < n) : cyclotomic n ℤ ∣ N.d n := by
    rw [← Ideal.mem_span_singleton, ← hG.divisor n hn, ← N.generates _ hn]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hv : IsUnit (algebraMap A L (cyclotomic 6 ℤ)) :=
    isUnit_of_dvd_unit (map_dvd _ (hd 6 (by decide))) (mixed_isUnit N σ 6 six_mixed)
  refine ⟨fun a b h => Subtype.ext (hv.isRegular.left
    (show algebraMap A L (cyclotomic 6 ℤ) * a.val =
      algebraMap A L (cyclotomic 6 ℤ) * b.val from congrArg Subtype.val h)), ?_, ?_⟩
  · have hd2 : Polynomial.X + 1 ∣ N.d 2 := by
      rw [← cyclotomic_two]
      exact hd 2 (by decide)
    have hz : primeFraction N σ p x ∈ primeFractions N σ p K :=
      Algebra.mem_sInf.mpr (fun _ h => h.1 x hi)
    have hf : primeInclude N σ p (primeFraction N σ p x) ∈ fractions N σ K :=
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hz, rfl⟩)
    have hz' : primeInclude N σ p (primeFraction N σ p x) ∈ F :=
      ADIV.MixedOrders.le_fractions _ _ _ _ _ hf
    refine (map_dvd (algebraMap A F) hd2).trans ⟨⟨_, hz'⟩, Subtype.ext ?_⟩
    have h := congrArg (primeInclude N σ p) (mul_primeFraction N σ p x)
    rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h
    simp only [x, map_sub, map_ofNat, polyPsi_X, map_pow] at h
    exact h.symm
  · let z := ↑(mixed_isUnit N σ 6 six_mixed).unit⁻¹ * algebraMap B L (psiNat G σ 6 x)
    have hz : z ∈ F := Algebra.subset_adjoin (Or.inr ⟨6, six_mixed, x, hi, rfl⟩)
    have he : algebraMap A L (N.d 6) * z = algebraMap B L (MvPolynomial.X i)^6 - 3 := by
      dsimp only [z]
      rw [← mul_assoc, (mixed_isUnit N σ 6 six_mixed).mul_val_inv, one_mul,
        psiNat_of_ne _ _ (by decide : 6 ≠ 0)]
      simp only [x, map_sub, map_ofNat, polyPsi_X, map_pow]
    exact (map_dvd (algebraMap A F) (hd 6 (by decide))).trans ⟨⟨z, hz⟩, Subtype.ext he.symm⟩

end
end Masullo.PartII.Chapter2.Six
