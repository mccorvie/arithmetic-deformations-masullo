module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
import Masullo.PartII.Chapter1.Adams.FractionsExact_Imports

/-! Complete, Part II, Chapter 1.

Lemma II.1.3.2.2 (The denominators near the special fibre), p. 143, over the normalized global
prisms of Definitions II.1.2.1.1 and II.1.2.1.2. The base is `AllOrders.Prism`, which is not
assumed complete for `I`, and the ideals `Jₙ` are those of the prism at every order `n`.

The sum `Cₙ = ∑_{p ∣ n} ψ^{n/p}(J_p)A` is `MixedOrders.adamsSum`, evaluated on the divisors and
Adams operations of the prism. The mixed-order clauses of the lemma are
`MixedOrders.adamsSum_sup_pow`, which applies to the same sum. -/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti

universe u
variable {A : Type u} [CommRing A] {G : Prism A}

/-! ### The iterated denominators -/

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. The element d_{p,j} = φ_pʲ(d_p), the jth iterate of
φ_p = ψᵖ on the chosen generator d_p of J_p, for j ≥ 0. -/
@[expose] def Normalized.adamsDenom (N : Normalized G) (p : Nat.Primes) (j : ℕ) : A :=
  (G.psi p.val p.property.ne_zero)^[j] (N.d p.val)

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Defining formula d_{p,j} = φ_pʲ(d_p). -/
theorem Normalized.adamsDenom_def (N : Normalized G) (p : Nat.Primes) (j : ℕ) :
    N.adamsDenom p j = (G.psi p.val p.property.ne_zero)^[j] (N.d p.val) := by rfl

/-- Paper: Complete Definition II.1.3.2.1, p. 143. Condition (ii) chooses for each prime p a
generator d_p of J_p with d_p ≡ p modulo I. Every such choice is the family of prime generators of
a normalization, so statements about `N.d p` for all normalizations N cover every choice. -/
theorem Normalized.exists_primeGenerators (N : Normalized G) (e : Nat.Primes → A)
    (hgen : ∀ p : Nat.Primes, Ideal.span {e p} = G.J p.val)
    (hres : ∀ p : Nat.Primes, Ideal.Quotient.mk G.I (e p) = (p.val : A ⧸ G.I)) :
    ∃ N' : Normalized G, ∀ p : Nat.Primes, N'.d p.val = e p := by
  classical
  let d' : ℕ → A := fun n => if h : n.Prime then e ⟨n, h⟩ else N.d n
  have hprime (n : ℕ) (h : n.Prime) : d' n = e ⟨n, h⟩ := dite_eq_left h
  have hother (n : ℕ) (h : ¬ n.Prime) : d' n = N.d n := dite_eq_right h
  have hspan (n : ℕ) (hn : 1 < n) : Ideal.span {d' n} = G.J n := by
    by_cases h : n.Prime
    · rw [hprime n h]
      exact hgen ⟨n, h⟩
    · rw [hother n h]
      exact N.generates n hn
  refine ⟨{ N with
    d := d'
    generates := hspan
    regular := fun n hn => ?_
    residue_primePow := fun p a => ?_
    residue_mixed := fun n hn => ?_ }, fun p => hprime p.val p.property⟩
  · have hmem : N.d n ∈ Ideal.span {d' n} := by
      rw [hspan n hn, ← N.generates n hn]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have hreg := N.regular n hn
    rw [← hc] at hreg
    exact hreg.of_mul
  · by_cases h : (p.val ^ (a + 1)).Prime
    · have hp : (⟨p.val ^ (a + 1), h⟩ : Nat.Primes) = p := Subtype.ext
        (((Nat.prime_dvd_prime_iff_eq p.property h).mp (dvd_pow_self _ a.succ_ne_zero)).symm)
      rw [hprime _ h, hp]
      exact hres p
    · rw [hother _ h]
      exact N.residue_primePow p a
  · rw [hother n fun h => hn.2 h.isPrimePow]
    exact N.residue_mixed n hn

section

private theorem sw327_44_iterate_psi (p : Nat.Primes) (j : ℕ) (x : A) :
    (G.psi p.val p.property.ne_zero)^[j] x =
      G.special.adamsRingHom (pow_ne_zero j p.property.ne_zero) x := by
  rw [G.special.coe_adamsRingHom]
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, PreLambdaStructure.adams_one,
      AddMonoidHom.id_apply]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, G.psi_apply, G.special.adams_adams, pow_succ']

end

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Second part of the first assertion: for every prime p
and every j ≥ 0 the element d_{p,j} = φ_pʲ(d_p) generates the ideal J_{p^{j+1}} of the prism. -/
theorem Normalized.span_adamsDenom (N : Normalized G) (p : Nat.Primes) (j : ℕ) :
    Ideal.span {N.adamsDenom p j} = G.J (p.val ^ (j + 1)) := by
  rw [G.orbit p j, ← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton,
    N.adamsDenom_def, sw327_44_iterate_psi]

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. First part of the first assertion: for every prime p
and every j ≥ 0 the element d_{p,j} = φ_pʲ(d_p) is regular, that is, a nonzerodivisor of A. The
base need not be complete for I. -/
theorem Normalized.adamsDenom_isRegular (N : Normalized G) (p : Nat.Primes) (j : ℕ) :
    IsRegular (N.adamsDenom p j) := by
  have hn : 1 < p.val ^ (j + 1) := Nat.one_lt_pow j.succ_ne_zero p.property.one_lt
  have hmem : N.d (p.val ^ (j + 1)) ∈ Ideal.span {N.adamsDenom p j} := by
    rw [N.span_adamsDenom, ← N.generates _ hn]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hreg := N.regular _ hn
  rw [← hc] at hreg
  exact isLeftRegular_iff_isRegular.mp hreg.of_mul

/-! ### Units modulo the powers of (p, I) -/

section

private theorem sw327_44_prime_unit (G : Prism A) (p ℓ : Nat.Primes) (hne : ℓ ≠ p) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(p.val : A)} ⊔ G.I) (ℓ.val : A)) := by
  have hc : IsCoprime (p.val : A) (ℓ.val : A) := by
    simpa only [map_natCast] using ((Nat.coprime_primes p.property ℓ.property).mpr
      fun h => hne (Subtype.ext h.symm)).isCoprime.map (Int.castRingHom A)
  obtain ⟨a, c, h⟩ := hc
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  refine Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨-a, ?_⟩)
  linear_combination -h

private theorem sw327_44_unit_pow (H : Ideal A) {x : A} (h : IsUnit (Ideal.Quotient.mk H x))
    (m : ℕ) : IsUnit (Ideal.Quotient.mk (H ^ m) x) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : Subsingleton (A ⧸ H ^ 0) := Ideal.Quotient.subsingleton_iff.mpr
      ((pow_zero H).trans Ideal.one_eq_top)
    exact isUnit_of_subsingleton _
  · exact (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk H hm).mpr h

private theorem sw327_44_residue (N : Normalized G) (p : Nat.Primes) (j : ℕ) :
    N.adamsDenom p j - (p.val : A) ∈ G.I := by
  induction j with
  | zero =>
    have h := N.residue_primePow p 0
    rw [zero_add, pow_one] at h
    exact Ideal.Quotient.eq.mp (h.trans (map_natCast (Ideal.Quotient.mk G.I) p.val).symm)
  | succ j ih =>
    have hs : N.adamsDenom p (j + 1) = G.psi p.val p.property.ne_zero (N.adamsDenom p j) :=
      Function.iterate_succ_apply' _ _ _
    have h := N.psi_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ ih)
    rwa [map_sub, map_natCast, ← hs] at h

end

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. First part of the second assertion: if ℓ is a prime
different from p, then ℓ is a unit modulo every power (p, I)ᵐ. No normalization enters, so this
holds over every global prism, complete for I or not. -/
theorem Prism.prime_isUnit_mod (G : Prism A) (p ℓ : Nat.Primes) (hne : ℓ ≠ p) (m : ℕ) :
    IsUnit (Ideal.Quotient.mk ((Ideal.span {(p.val : A)} ⊔ G.I) ^ m) (ℓ.val : A)) :=
  sw327_44_unit_pow _ (sw327_44_prime_unit G p ℓ hne) m

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Second part of the second assertion: if ℓ is a prime
different from p, then for every j ≥ 0 the element d_{ℓ,j} = φ_ℓʲ(d_ℓ) is a unit modulo every power
(p, I)ᵐ. The base need not be complete for I. -/
theorem Normalized.adamsDenom_isUnit_mod (N : Normalized G) (p ℓ : Nat.Primes) (hne : ℓ ≠ p)
    (j m : ℕ) :
    IsUnit (Ideal.Quotient.mk ((Ideal.span {(p.val : A)} ⊔ G.I) ^ m) (N.adamsDenom ℓ j)) := by
  refine sw327_44_unit_pow _ ?_ m
  rw [Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (sw327_44_residue N ℓ j))]
  exact sw327_44_prime_unit G p ℓ hne

/-! ### The sum of the Adams images at a prime power -/

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Third assertion: for a prime power n the sum
Cₙ = ∑_{p ∣ n} ψ^{n/p}(J_p)A over the primes dividing n is the ideal Jₙ of the prism. No
normalization enters, so this holds over every global prism. -/
theorem Prism.adamsSum_eq_J (G : Prism A) (n : ℕ) (hn : IsPrimePow n) :
    MixedOrders.adamsSum (fun p => G.J p.val) G.psi n hn.one_lt = G.J n := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have hterm (m : ℕ) (hm : m ≠ 0) (he : m = q ^ j) :
      (G.J q).map (G.psi m hm) = G.J (q ^ (j + 1)) := by
    subst he
    exact (G.orbit ⟨q, hq⟩ j).symm
  have hdiv : q ^ (j + 1) / q = q ^ j := by rw [pow_succ, Nat.mul_div_cancel _ hq.pos]
  have hdvd : q ∣ q ^ (j + 1) := dvd_pow_self _ j.succ_ne_zero
  have hne : q ^ (j + 1) / q ≠ 0 := hdiv ▸ pow_ne_zero j hq.ne_zero
  rw [MixedOrders.adamsSum]
  refine le_antisymm (iSup₂_le fun p hp => ?_) ?_
  · obtain rfl : p = ⟨q, hq⟩ := Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.property hq).mp (p.property.dvd_of_dvd_pow hp))
    exact (hterm _ _ hdiv).le
  · refine (hterm _ hne hdiv).ge.trans ?_
    exact le_iSup₂ (f := fun (p : Nat.Primes) (hp : p.val ∣ q ^ (j + 1)) =>
      (G.J p.val).map (G.psi (q ^ (j + 1) / p.val) (Nat.div_pos
        (Nat.le_of_dvd (Nat.zero_lt_of_lt hn.one_lt) hp) p.property.pos).ne')) ⟨q, hq⟩ hdvd

/-! ### The cyclotomic base -/

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Witness on the base A = ℤ[q] of Example II.1.2.2.1,
p. 141, which is not complete for I = (q − 1). There is a normalized prism with Jₙ = (Φₙ(q)) and
d_{p,j} = Φ_{p^{j+1}}(q), and the ideals (p, I) are proper, so the unit assertions concern nonzero
quotient rings. -/
theorem exists_cyclotomic_adamsDenom :
    ∃ (G : Prism (Polynomial ℤ)) (N : Normalized G),
      G.I = Ideal.span {Polynomial.X - 1} ∧
      (∀ n : ℕ, G.J n = Ideal.span {Polynomial.cyclotomic n ℤ}) ∧
      (∀ (p : Nat.Primes) (j : ℕ),
        N.adamsDenom p j = Polynomial.cyclotomic (p.val ^ (j + 1)) ℤ) ∧
      ∀ p : Nat.Primes, Ideal.span {(p.val : Polynomial ℤ)} ⊔ G.I ≠ ⊤ := by
  obtain ⟨G, hJ, hψ, ⟨N₀⟩⟩ := PartII.Chapter2.exists_cyclotomicPrism
  have hI : G.I = Ideal.span {Polynomial.X - 1} := by
    rw [← G.J_one, hJ 1, Polynomial.cyclotomic_one]
  obtain ⟨N, hN⟩ := N₀.exists_primeGenerators (fun p => Polynomial.cyclotomic p.val ℤ)
    (fun p => (hJ p.val).symm) (fun p => by
      have : Fact p.val.Prime := ⟨p.property⟩
      have h := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ))
        (p := Polynomial.cyclotomic p.val ℤ)
      rw [Polynomial.eval_one_cyclotomic_prime, map_one, map_natCast] at h
      rw [← map_natCast (Ideal.Quotient.mk G.I), Ideal.Quotient.eq, hI]
      exact Ideal.mem_span_singleton.mpr h)
  have hexp (p : Nat.Primes) (x : Polynomial ℤ) :
      G.psi p.val p.property.ne_zero x = Polynomial.expand ℤ p.val x := by
    have h : G.psi p.val p.property.ne_zero = (Polynomial.expand ℤ p.val).toRingHom :=
      Polynomial.ringHom_ext' (Subsingleton.elim _ _)
        ((hψ p.val p.property.ne_zero).trans (Polynomial.expand_X p.val).symm)
    exact RingHom.congr_fun h x
  refine ⟨G, N, hI, hJ, fun p j => ?_, fun p => ?_⟩
  · induction j with
    | zero =>
      rw [zero_add, pow_one]
      exact hN p
    | succ j ih =>
      have hs : N.adamsDenom p (j + 1) = G.psi p.val p.property.ne_zero (N.adamsDenom p j) :=
        Function.iterate_succ_apply' _ _ _
      rw [hs, ih, hexp, Polynomial.cyclotomic_expand_eq_cyclotomic p.property
        (dvd_pow_self _ j.succ_ne_zero), ← pow_succ]
  · have : Fact p.val.Prime := ⟨p.property⟩
    let ev : Polynomial ℤ →+* ZMod p.val := Polynomial.eval₂RingHom (Int.castRingHom _) 1
    refine ne_top_of_le_ne_top (RingHom.ker_ne_top ev) (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [hI, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one]
      exact sub_eq_zero.mpr (Polynomial.eval₂_X _ _)

end Masullo.ADIV.AllOrders
