module

public import Masullo.PartII.Chapter1.Adams.Divisions
import Masullo.PartII.Chapter3.PrimeBase.UniversalEnvelope_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §2.1. The global universal property and its cyclotomic presentation. -/

public section
noncomputable section
namespace Masullo.ADIV

open TauCeti

section LambdaHelpers

open TauCeti MvPolynomial Finset

/-! ### Part 1: Adams polynomial coordinates and `special_of_adams` -/

private theorem adamsPolynomial_coordinates {A : Type*} [CommRing A] [IsAddTorsionFree A]
    {a b : ℕ → A}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) :
    a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hn := h (k + 1) (Nat.succ_ne_zero k)
    rw [lambdaAdamsPoly_eq_sum, map_add, map_add, map_sum, map_sum] at hn
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      Nat.add_sub_cancel] at hn
    have hs : ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (k + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (k + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      rw [ih (i - 1) (by omega), h (k + 1 - i) (by omega)]
    rw [hs, add_right_inj, mul_assoc, mul_assoc] at hn
    have hunit : IsUnit ((-1 : A) ^ (k + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hunit.mul_left_cancel hn)

private theorem iterationPolynomial_zero_order (j : ℕ) :
    lambdaIterationPoly (j + 1) 0 = if j = 0 then 1 else 0 := by
  symm
  apply eq_lambdaIterationPoly
  intro B _ s
  rw [Multiset.powersetCard_zero_left, Multiset.map_singleton, Multiset.prod_zero]
  cases j with
  | zero => simp only [ite_true, map_one, Nat.zero_add, Multiset.esymm_one, Multiset.sum_singleton]
  | succ j =>
    have hp : ({(1 : B)} : Multiset B).powersetCard (j + 1 + 1) = 0 :=
      Multiset.powersetCard_eq_empty _ (by simp only [Multiset.card_singleton]; omega)
    simp only [Nat.succ_ne_zero, ite_false, map_zero, Multiset.esymm, hp,
      Multiset.map_zero, Multiset.sum_zero]

private theorem special_of_adams {A : Type*} [CommRing A] [IsAddTorsionFree A]
    (L : PreLambdaStructure A) (hline : L.IsLine 1) (ψ : ℕ → A →+* A)
    (hψ : ∀ n, n ≠ 0 → ∀ x, L.adams n x = ψ n x)
    (hcomp : ∀ n m, n ≠ 0 → m ≠ 0 → ∀ x, ψ n (ψ m x) = ψ (n * m) x) : L.IsSpecial where
  isLine_one := hline
  lambda_mul n x y := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaProductPoly_zero, map_one]
    | succ n =>
      apply congrFun (adamsPolynomial_coordinates ?_) n
      intro k hk
      rw [← L.adams_eq_aeval_lambdaAdamsPoly, ← comp_aeval_apply,
        aeval_lambdaProductPoly_lambdaAdamsPoly]
      simp only [map_mul, aeval_rename,
        Sum.elim_comp_inl, Sum.elim_comp_inr, ← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk, map_mul]
  lambda_lambda n m x := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaIterationPoly_zero_left, map_one]
    | succ n =>
      cases m with
      | zero =>
        rw [L.lambda_zero, iterationPolynomial_zero_order]
        cases n with
        | zero => simp only [ite_true, map_one, L.lambda_one]
        | succ n => simpa only [Nat.succ_ne_zero, ite_false, map_zero] using
            hline.lambda_eq_zero (n := n + 1 + 1) (by omega)
      | succ m =>
        let a : ℕ → A := fun r => L.lambda (r + 1) x
        have ha (k) (hk : k ≠ 0) :
            (fun r => aeval (fun i => aeval a (lambdaIterationPoly (i + 1) (r + 1)))
              (lambdaAdamsPoly k)) = fun r => ψ k (a r) := by
          apply adamsPolynomial_coordinates
          intro l hl
          calc
            _ = aeval a (aeval (fun r => aeval
                  (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly k))
                    (lambdaAdamsPoly l)) := by simp only [comp_aeval_apply]
            _ = ψ (k * l) x := by
              rw [aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly,
                ← L.adams_eq_aeval_lambdaAdamsPoly, hψ _ (mul_ne_zero hk hl)]
            _ = _ := by
              rw [← hcomp k l hk hl, ← hψ l hl, L.adams_eq_aeval_lambdaAdamsPoly]
              exact comp_aeval_apply a (ψ k).toIntAlgHom _
        apply congrFun (adamsPolynomial_coordinates ?_) n
        intro k hk
        rw [← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk]
        exact (congrFun (ha k hk) m).symm

/-! ### Part 2: Self-contained Dwork lemma and Wilkerson's criterion -/

private def adamsOfPrimes {R : Type*} [CommRing R] (φ : Nat.Primes → (R →+* R)) : ℕ → (R →+* R)
  | 0 => RingHom.id R
  | 1 => RingHom.id R
  | n + 2 =>
    let p : Nat.Primes := ⟨(n + 2).minFac, Nat.minFac_prime (by omega)⟩
    (φ p).comp (adamsOfPrimes φ ((n + 2) / p.val))
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

private theorem adamsOfPrimes_prime_mul {R : Type*} [CommRing R] (φ : Nat.Primes → (R →+* R))
    (hcomm : ∀ p q x, φ p (φ q x) = φ q (φ p x)) (p : Nat.Primes) :
    ∀ m, m ≠ 0 → ∀ x, adamsOfPrimes φ (p.val * m) x = φ p (adamsOfPrimes φ m x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm x
    have hpm : 2 ≤ p.val * m := by
      have hp := p.property.two_le
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      nlinarith
    obtain ⟨k, hk⟩ : ∃ k, p.val * m = k + 2 := ⟨p.val * m - 2, by omega⟩
    rw [hk, adamsOfPrimes]
    simp only [RingHom.comp_apply, ← hk]
    let q : Nat.Primes := ⟨(p.val * m).minFac, Nat.minFac_prime (by omega)⟩
    by_cases hqp : q = p
    · have hqval : q.val = p.val := congrArg Subtype.val hqp
      change φ q (adamsOfPrimes φ (p.val * m / q.val) x) = _
      rw [hqval, Nat.mul_div_cancel_left m p.property.pos, hqp]
    · have hqdvd : q.val ∣ p.val * m := Nat.minFac_dvd (p.val * m)
      have hqm : q.val ∣ m := by
        rcases q.property.dvd_mul.mp hqdvd with hqp' | hqm
        · exfalso
          exact hqp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hqp'))
        · exact hqm
      obtain ⟨m', hm'⟩ := hqm
      have hm'0 : m' ≠ 0 := fun h => hm (by rw [hm', h, mul_zero])
      have hm'lt : m' < m := by
        have hq2 := q.property.one_lt
        have hm'pos : 0 < m' := Nat.pos_of_ne_zero hm'0
        nlinarith
      change φ q (adamsOfPrimes φ (p.val * m / q.val) x) = _
      have hdiv : p.val * m / q.val = p.val * m' := by
        rw [hm', ← mul_assoc, mul_comm p.val q.val, mul_assoc,
          Nat.mul_div_cancel_left _ q.property.pos]
      rw [hdiv, ih m' hm'lt hm'0 x, hcomm q p]
      have hqm_eq : adamsOfPrimes φ m x = φ q (adamsOfPrimes φ m' x) := by
        have hq' : 2 ≤ m := by
          have hq2 := q.property.two_le
          have hm'1 : 1 ≤ m' := Nat.one_le_iff_ne_zero.mpr hm'0
          nlinarith
        obtain ⟨k', hk'⟩ : ∃ k', m = k' + 2 := ⟨m - 2, by omega⟩
        have hmin : m.minFac = q.val := by
          apply le_antisymm
          · exact Nat.minFac_le_of_dvd q.property.two_le (hm' ▸ dvd_mul_right q.val m')
          · have h1 : m.minFac ∣ p.val * m := dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
            exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le h1
        rw [hk', adamsOfPrimes]
        simp only [RingHom.comp_apply, ← hk']
        have hqeq : (⟨m.minFac, Nat.minFac_prime (by omega)⟩ : Nat.Primes) = q :=
          Subtype.ext hmin
        change φ ⟨m.minFac, _⟩ (adamsOfPrimes φ (m / m.minFac) x) = _
        rw [hqeq, hmin, hm', Nat.mul_div_cancel_left m' q.property.pos]
      rw [hqm_eq]

private theorem adamsOfPrimes_one {R : Type*} [CommRing R] (φ : Nat.Primes → (R →+* R)) (x : R) :
    adamsOfPrimes φ 1 x = x := by
  unfold adamsOfPrimes; rfl

private theorem adamsOfPrimes_mul {R : Type*} [CommRing R] (φ : Nat.Primes → (R →+* R))
    (hcomm : ∀ p q x, φ p (φ q x) = φ q (φ p x)) :
    ∀ n m, n ≠ 0 → m ≠ 0 → ∀ x,
      adamsOfPrimes φ (n * m) x = adamsOfPrimes φ n (adamsOfPrimes φ m x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hn hm x
    rcases n with _ | _ | k
    · exact absurd rfl hn
    · rw [Nat.zero_add, one_mul, adamsOfPrimes_one]
    · let p : Nat.Primes := ⟨(k + 2).minFac, Nat.minFac_prime (by omega)⟩
      have hp : p.val ∣ k + 2 := Nat.minFac_dvd (k + 2)
      obtain ⟨r, hr⟩ := hp
      have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hr; omega
      have hrlt : r < k + 2 := by
        have := p.property.one_lt
        have : 0 < r := Nat.pos_of_ne_zero hr0
        nlinarith
      rw [hr, mul_assoc, adamsOfPrimes_prime_mul φ hcomm p _ (mul_ne_zero hr0 hm),
        ih r hrlt m hr0 hm x, adamsOfPrimes_prime_mul φ hcomm p r hr0]

private theorem adamsOfPrimes_prime {R : Type*} [CommRing R] (φ : Nat.Primes → (R →+* R))
    (hcomm : ∀ p q x, φ p (φ q x) = φ q (φ p x)) (p : Nat.Primes) (x : R) :
    adamsOfPrimes φ p.val x = φ p x := by
  have h := adamsOfPrimes_prime_mul φ hcomm p 1 one_ne_zero x
  rw [mul_one, adamsOfPrimes_one] at h
  exact h

private theorem dvd_pow_sub_pow_of_dvd {R : Type*} [CommRing R] {p : ℕ}
    {a b : R} {k : ℕ} (hk : 1 ≤ k) (hab : (p : R) ^ k ∣ a - b) :
    (p : R) ^ (k + 1) ∣ a ^ p - b ^ p := by
  obtain ⟨c, hc⟩ := hab
  have ha : a = (p : R) ^ k * c + b := by rw [add_comm]; exact eq_add_of_sub_eq' hc
  rw [ha, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi => ?_
  rw [mul_pow, ← pow_mul]
  rcases i with _ | j
  · simp only [Nat.zero_add, pow_one, mul_one, Nat.choose_one_right]
    refine ⟨c * b ^ (p - 1), ?_⟩
    rw [pow_succ]
    ring
  · have hge : k + 1 ≤ k * (j + 2) := by nlinarith
    have hdvd : (p : R) ^ (k + 1) ∣ (p : R) ^ (k * (j + 2)) := pow_dvd_pow (p : R) hge
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _) _

private theorem dvd_pow_sub_pow_of_pow_dvd {R : Type*} [CommRing R] {p : ℕ}
    {a b : R} (hab : (p : R) ∣ a - b) :
    ∀ k e : ℕ, p ^ k ∣ e → (p : R) ^ (k + 1) ∣ a ^ e - b ^ e := by
  intro k
  induction k with
  | zero =>
    intro e _
    rw [zero_add, pow_one]
    exact dvd_trans hab (sub_dvd_pow_sub_pow a b e)
  | succ k ih =>
    intro e he
    have hp : p ∣ e := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) he
    obtain ⟨m, rfl⟩ := hp
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [zero_mul, pow_zero, sub_self, dvd_zero]
    · have hm : p ^ k ∣ m := by
        rw [pow_succ'] at he
        exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp0)).mp he
      rw [mul_comm, pow_mul, pow_mul]
      exact dvd_pow_sub_pow_of_dvd (Nat.succ_le_succ (Nat.zero_le k)) (ih m hm)

private theorem natCast_dvd_of_primeFactors {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) {x : R}
    (h : ∀ p ∈ n.primeFactors, (p : R) ^ (n.factorization p) ∣ x) : (n : R) ∣ x := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    simpa only [Finsupp.prod, Nat.support_factorization] using this
  rw [← hprod, Nat.cast_prod]
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (fun p q => IsCoprime ((p ^ n.factorization p : ℕ) : R) ((q ^ n.factorization q : ℕ) : R)) := by
    intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hc : IsCoprime (((p ^ n.factorization p : ℕ) : ℤ)) (((q ^ n.factorization q : ℕ) : ℤ)) :=
      (((Nat.coprime_primes hp' hq').mpr hpq).pow _ _).isCoprime
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hc.map (Int.castRingHom R)
  exact Finset.prod_dvd_of_coprime hcop fun p hp => by
    simpa only [Nat.cast_pow] using h p hp

private def ghostPoly {R : Type*} [CommRing R] (n : ℕ) (x : ℕ → R) : R :=
  ∑ d ∈ n.divisors, (d : R) * x d ^ (n / d)

private theorem ghostPoly_sub_phi_div {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (φ : R →+* R) (hφ : ∀ a : R, (p : R) ∣ φ a - a ^ p) (n : ℕ) (hn : n ≠ 0) (hpn : p ∣ n)
    (x : ℕ → R) :
    (p : R) ^ (n.factorization p) ∣ ghostPoly n x - φ (ghostPoly (n / p) x) := by
  obtain ⟨m, rfl⟩ := hpn
  have hm : m ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.mul_div_cancel_left m hp.pos]
  unfold ghostPoly
  rw [map_sum, ← Finset.sum_sdiff (Nat.divisors_subset_of_dvd hn (dvd_mul_left m p)),
    add_sub_assoc, ← Finset.sum_sub_distrib]
  refine dvd_add (Finset.dvd_sum fun d hd => ?_) (Finset.dvd_sum fun d hd => ?_)
  · obtain ⟨hd, hdm⟩ := Finset.mem_sdiff.mp hd
    have hdn : d ∣ p * m := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
    have hnot : ¬ d ∣ m := fun h => hdm (Nat.mem_divisors.mpr ⟨h, hm⟩)
    have hfac : (p * m).factorization p ≤ d.factorization p := by
      by_contra hlt
      push Not at hlt
      have hdm' : d ∣ m := by
        rw [← Nat.factorization_le_iff_dvd hd0 hm]
        intro q
        have hle := (Nat.factorization_le_iff_dvd hd0 hn).mpr hdn q
        rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply, hp.factorization] at hle
        by_cases hqp : q = p
        · subst hqp
          rw [Finsupp.single_eq_same] at hle
          rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply, hp.factorization,
            Finsupp.single_eq_same] at hlt
          omega
        · rw [Finsupp.single_eq_of_ne hqp, zero_add] at hle
          exact hle
      exact hnot hdm'
    have hpdvd : p ^ (p * m).factorization p ∣ d :=
      dvd_trans (pow_dvd_pow p hfac) (Nat.ordProj_dvd d p)
    exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.cast_dvd_cast (α := R) hpdvd) _
  · obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := left_ne_zero_of_mul hm
    have he0 : e ≠ 0 := right_ne_zero_of_mul hm
    have h₁ : p * (d * e) / d = p * e := by
      rw [mul_left_comm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    have h₂ : (p * (d * e)).factorization p = d.factorization p + (e.factorization p + 1) := by
      rw [Nat.factorization_mul hp.ne_zero hm, Nat.factorization_mul hd0 he0,
        Finsupp.add_apply, Finsupp.add_apply, hp.factorization, Finsupp.single_eq_same]
      ring
    simp only [map_mul, map_natCast, map_pow]
    rw [h₁, Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0), ← mul_sub, pow_mul, h₂, pow_add]
    have key : (p : R) ^ (e.factorization p + 1) ∣ φ (x d) ^ e - (x d ^ p) ^ e :=
      dvd_pow_sub_pow_of_pow_dvd (hφ (x d)) (e.factorization p) e (Nat.ordProj_dvd e p)
    rw [← dvd_neg, neg_sub] at key
    have hd_dvd : (p : R) ^ (d.factorization p) ∣ (d : R) := by
      exact_mod_cast Nat.cast_dvd_cast (α := R) (Nat.ordProj_dvd d p)
    exact mul_dvd_mul hd_dvd key

open scoped Classical in
private def ghostPreimage {R : Type*} [CommRing R] (b : ℕ → R) (n : ℕ) : R :=
  if h : ∃ y : R, (n : R) * y =
      b n - ∑ d ∈ n.properDivisors.attach, (d.val : R) * ghostPreimage b d.val ^ (n / d.val) then
    h.choose
  else 0
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

private theorem dwork_exists {R : Type*} [CommRing R]
    (φ : Nat.Primes → (R →+* R))
    (hfrob : ∀ p x, (p.val : R) ∣ φ p x - x ^ p.val)
    (b : ℕ → R)
    (hb : ∀ (p : Nat.Primes) (n : ℕ), n ≠ 0 → p.val ∣ n → b n = φ p (b (n / p.val))) :
    ∃ a : ℕ → R, ∀ n, n ≠ 0 → ghostPoly n a = b n := by
  refine ⟨ghostPreimage b, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hlow : ∀ d ∈ n.properDivisors, ghostPoly d (ghostPreimage b) = b d := fun d hd =>
      ih d (Nat.mem_properDivisors.mp hd).2 (ne_zero_of_dvd_ne_zero hn (Nat.mem_properDivisors.mp hd).1)
    have hdvd : (n : R) ∣ b n - ∑ d ∈ n.properDivisors,
        (d : R) * ghostPreimage b d ^ (n / d) := by
      apply natCast_dvd_of_primeFactors hn
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hghost := ghostPoly_sub_phi_div hp' (φ ⟨p, hp'⟩) (hfrob ⟨p, hp'⟩) n hn hpn (ghostPreimage b)
      have hsplit : ghostPoly n (ghostPreimage b) =
          ∑ d ∈ n.properDivisors, (d : R) * ghostPreimage b d ^ (n / d) +
            (n : R) * ghostPreimage b n := by
        unfold ghostPoly
        rw [← Nat.cons_self_properDivisors hn, Finset.sum_cons, Nat.div_self (Nat.pos_of_ne_zero hn),
          pow_one, add_comm]
      have hdiv_mem : n / p ∈ n.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hpn, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp'.one_lt⟩
      rw [hsplit, hlow (n / p) hdiv_mem] at hghost
      have hbn := hb ⟨p, hp'⟩ n hn hpn
      have hdiv : (p : R) ^ (n.factorization p) ∣ (n : R) * ghostPreimage b n :=
        dvd_mul_of_dvd_left (by exact_mod_cast Nat.cast_dvd_cast (α := R) (Nat.ordProj_dvd n p)) _
      have hrem : b n - ∑ d ∈ n.properDivisors, (d : R) * ghostPreimage b d ^ (n / d) =
          -(∑ d ∈ n.properDivisors, (d : R) * ghostPreimage b d ^ (n / d) +
            (n : R) * ghostPreimage b n - φ ⟨p, hp'⟩ (b (n / p))) +
          (n : R) * ghostPreimage b n := by
        rw [← hbn]; ring
      rw [hrem]
      exact dvd_add (dvd_neg.mpr hghost) hdiv
    obtain ⟨y, hy⟩ := hdvd
    have hex : ∃ y : R, (n : R) * y = b n - ∑ d ∈ n.properDivisors.attach,
        (d.val : R) * ghostPreimage b d.val ^ (n / d.val) :=
      ⟨y, by rw [Finset.sum_attach n.properDivisors fun d => (d : R) * ghostPreimage b d ^ (n / d), hy]⟩
    have hn' : (n : R) * ghostPreimage b n = b n - ∑ d ∈ n.properDivisors.attach,
        (d.val : R) * ghostPreimage b d.val ^ (n / d.val) := by
      conv_lhs => rw [ghostPreimage, dite_eq_left hex]
      exact hex.choose_spec
    unfold ghostPoly
    rw [← Nat.cons_self_properDivisors hn, Finset.sum_cons, Nat.div_self (Nat.pos_of_ne_zero hn),
      pow_one, hn', Finset.sum_attach n.properDivisors fun d => (d : R) * ghostPreimage b d ^ (n / d),
      sub_add_cancel]

private theorem coeff_prodOneSubCMulXPow_eq_of_le {R : Type*} [CommRing R]
    {N n : ℕ} (hN : n ≤ N) (a : ℕ → R) :
    PowerSeries.coeff n (PowerSeries.prodOneSubCMulXPow N a) =
      PowerSeries.coeff n (PowerSeries.prodOneSubCMulXPow n a) := by
  simp only [PowerSeries.prodOneSubCMulXPow_eq_prod]
  apply PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
  · exact Finset.Ioc_subset_Ioc_right hN
  · intro d hd
    have hd' : n + 1 ≤ d := by
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hd).1).1
      have h2 := (Finset.mem_sdiff.mp hd).2
      simp only [Finset.mem_Ioc, not_and, not_le] at h2
      have := h2 h1
      omega
    simpa using (pow_dvd_pow (PowerSeries.X : PowerSeries R) hd').mul_left (PowerSeries.C (a d))

private theorem X_mul_deriv_one_sub_add {R : Type*} [CommRing R] (N : ℕ) {d : ℕ} (hd : 0 < d)
    (c : R) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) +
      (1 - PowerSeries.C c * PowerSeries.X ^ d) *
        ∑ i ∈ Finset.Ioc 0 N, PowerSeries.C ((d : R) * c ^ i) * PowerSeries.X ^ (d * i) =
      -(PowerSeries.C (d : R) * (PowerSeries.C c * PowerSeries.X ^ d) ^ (N + 1)) := by
  have h1 : PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      -(PowerSeries.C (d : R) * (PowerSeries.C c * PowerSeries.X ^ d)) := by
    have hX : (PowerSeries.X : PowerSeries R) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_X_pow, map_natCast]
    linear_combination -(PowerSeries.C c * (d : PowerSeries R)) * hX
  have hsum : ∑ i ∈ Finset.Ioc 0 N, PowerSeries.C ((d : R) * c ^ i) * PowerSeries.X ^ (d * i) =
      PowerSeries.C (d : R) * ∑ i ∈ Finset.range N, (PowerSeries.C c * PowerSeries.X ^ d) ^ (i + 1) := by
    rw [Finset.mul_sum]
    have hrange : Finset.Ico 0 N = Finset.range N := Nat.Ico_zero_eq_range N
    have hIoc : Finset.Ioc 0 N = Finset.Ico (0 + 1) (N + 1) := rfl
    rw [hIoc, ← Finset.sum_Ico_add' _ 0 N 1, hrange]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_assoc]
  rw [h1, hsum]
  set y : PowerSeries R := PowerSeries.C c * PowerSeries.X ^ d
  have hgeom : (1 - y) * ∑ i ∈ Finset.range N, y ^ (i + 1) = y - y ^ (N + 1) := by
    have h := geom_sum_mul_neg y N
    have h' : (∑ i ∈ Finset.range N, y ^ (i + 1)) = (∑ i ∈ Finset.range N, y ^ i) * y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => pow_succ y i
    rw [h', ← mul_assoc, mul_comm (1 - y), h]
    ring
  calc -(PowerSeries.C (d : R) * y) + (1 - y) * (PowerSeries.C (d : R) * ∑ i ∈ Finset.range N, y ^ (i + 1))
      = -(PowerSeries.C (d : R) * y) + PowerSeries.C (d : R) * ((1 - y) * ∑ i ∈ Finset.range N, y ^ (i + 1)) := by ring
    _ = -(PowerSeries.C (d : R) * y) + PowerSeries.C (d : R) * (y - y ^ (N + 1)) := by rw [hgeom]
    _ = -(PowerSeries.C (d : R) * y ^ (N + 1)) := by ring

private theorem coeff_euler_logDeriv {R : Type*} [CommRing R] (N : ℕ) (a : ℕ → R) :
    PowerSeries.coeff N (PowerSeries.X * PowerSeries.derivative (PowerSeries.prodOneSubCMulXPow N a) +
      PowerSeries.prodOneSubCMulXPow N a *
        ∑ m ∈ Finset.Ioc 0 N, PowerSeries.C (ghostPoly m a) * PowerSeries.X ^ m) = 0 := by
  let f : ℕ → PowerSeries R := fun d => 1 - PowerSeries.C (a d) * PowerSeries.X ^ d
  let g : ℕ → PowerSeries R := fun d =>
    ∑ i ∈ Finset.Ioc 0 N, PowerSeries.C ((d : R) * a d ^ i) * PowerSeries.X ^ (d * i)
  have hprod_deriv : ∀ s : Finset ℕ,
      PowerSeries.X * PowerSeries.derivative (∏ d ∈ s, f d) +
      (∏ d ∈ s, f d) * (∑ d ∈ s, g d) =
      ∑ d ∈ s, (∏ j ∈ s.erase d, f j) *
        (PowerSeries.X * PowerSeries.derivative (f d) + f d * g d) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, PowerSeries.derivative_one, mul_zero, add_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
        Finset.erase_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hsum_er : ∑ d ∈ s, (∏ j ∈ (insert a s).erase d, f j) *
          (PowerSeries.X * PowerSeries.derivative (f d) + f d * g d) =
          f a * ∑ d ∈ s, (∏ j ∈ s.erase d, f j) *
            (PowerSeries.X * PowerSeries.derivative (f d) + f d * g d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hda : a ≠ d := fun h => ha (h ▸ hd)
        have ha_not : a ∉ s.erase d := fun h => ha (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hda, Finset.prod_insert ha_not]
        ring
      rw [hsum_er, ← ih]
      ring
  have hdiv : PowerSeries.X ^ (N + 1) ∣
      PowerSeries.X * PowerSeries.derivative (PowerSeries.prodOneSubCMulXPow N a) +
      PowerSeries.prodOneSubCMulXPow N a * ∑ d ∈ Finset.Ioc 0 N, g d := by
    rw [PowerSeries.prodOneSubCMulXPow_eq_prod]
    change PowerSeries.X ^ (N + 1) ∣ PowerSeries.X * PowerSeries.derivative (∏ d ∈ Finset.Ioc 0 N, f d) +
      (∏ d ∈ Finset.Ioc 0 N, f d) * ∑ d ∈ Finset.Ioc 0 N, g d
    rw [hprod_deriv (Finset.Ioc 0 N)]
    refine Finset.dvd_sum fun d hd => dvd_mul_of_dvd_right ?_ _
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    rw [X_mul_deriv_one_sub_add N hdpos (a d), dvd_neg, mul_pow, ← pow_mul]
    have hge : N + 1 ≤ d * (N + 1) := Nat.le_mul_of_pos_left _ hdpos
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hge) _) _
  have hghost_coeff : ∀ k ≤ N, PowerSeries.coeff k (∑ d ∈ Finset.Ioc 0 N, g d) =
      PowerSeries.coeff k (∑ m ∈ Finset.Ioc 0 N, PowerSeries.C (ghostPoly m a) * PowerSeries.X ^ m) := by
    intro k hk
    rw [map_sum, map_sum]
    by_cases hk0 : k = 0
    · subst hk0
      have hL : ∑ d ∈ Finset.Ioc 0 N, PowerSeries.coeff 0 (g d) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hdi : d * i ≠ 0 := mul_ne_zero (Finset.mem_Ioc.mp hd).1.ne' (Finset.mem_Ioc.mp hi).1.ne'
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm hdi]
      have hR : ∑ m ∈ Finset.Ioc 0 N, PowerSeries.coeff 0 (PowerSeries.C (ghostPoly m a) * PowerSeries.X ^ m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm (Finset.mem_Ioc.mp hm).1.ne']
      rw [hL, hR]
    · have hkmem : k ∈ Finset.Ioc 0 N := Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩
      have hR : ∑ m ∈ Finset.Ioc 0 N,
          PowerSeries.coeff k (PowerSeries.C (ghostPoly m a) * PowerSeries.X ^ m) =
          ghostPoly k a := by
        rw [Finset.sum_eq_single k]
        · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h => absurd rfl h]
        · intro m _ hmk
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm hmk]
        · intro hnot
          exact absurd hkmem hnot
      rw [hR]
      unfold ghostPoly
      have hL : ∑ d ∈ Finset.Ioc 0 N, PowerSeries.coeff k (g d) =
          ∑ d ∈ Finset.Ioc 0 N, if d ∣ k then (d : R) * a d ^ (k / d) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [map_sum]
        have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
        by_cases hdk : d ∣ k
        · rw [ite_eq_left_iff.mpr fun h => absurd hdk h]
          have hqmem : k / d ∈ Finset.Ioc 0 N :=
            Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk) hdpos,
              le_trans (Nat.div_le_self k d) hk⟩
          rw [Finset.sum_eq_single (k / d)]
          · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h => absurd (Nat.mul_div_cancel' hdk).symm h]
          · intro i _ hik
            rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun hmul => absurd (by
              rw [hmul, Nat.mul_div_cancel_left i hdpos]) hik]
          · intro hnot
            exact absurd hqmem hnot
        · rw [ite_eq_right_iff.mpr fun h => absurd h hdk]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun hmul => absurd ⟨i, hmul⟩ hdk]
      rw [hL, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hdk⟩ => ⟨hdk, hk0⟩, fun ⟨hdk, _⟩ =>
        ⟨⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hk0 hdk),
          le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk) hk⟩, hdk⟩⟩
  have h0 : PowerSeries.coeff N (PowerSeries.X * PowerSeries.derivative (PowerSeries.prodOneSubCMulXPow N a) +
      PowerSeries.prodOneSubCMulXPow N a * ∑ d ∈ Finset.Ioc 0 N, g d) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hdiv N (Nat.lt_succ_self N)
  rw [map_add] at h0 ⊢
  rw [← h0]
  congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  rw [hghost_coeff p.2 (by omega)]

private theorem wilkerson_lambdaStructure {R : Type*} [CommRing R] [IsAddTorsionFree R]
    (φ : Nat.Primes → (R →+* R))
    (hcomm : ∀ p q x, φ p (φ q x) = φ q (φ p x))
    (hfrob : ∀ p x, (p.val : R) ∣ φ p x - x ^ p.val) :
    ∃ Λ : PreLambdaStructure R, Λ.IsSpecial ∧
      ∀ p : Nat.Primes, ∀ x, Λ.adams p.val x = φ p x := by
  let ψ := adamsOfPrimes φ
  have hseq (x : R) : ∃ a : ℕ → R, ∀ n, n ≠ 0 → ghostPoly n a = ψ n x :=
    dwork_exists φ hfrob (fun n => ψ n x) fun p n hn hpn => by
      have hdiv0 : n / p.val ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn) p.property.pos).ne'
      conv_lhs => rw [← Nat.mul_div_cancel' hpn]
      exact adamsOfPrimes_prime_mul φ hcomm p (n / p.val) hdiv0 x
  let aFun : R → ℕ → R := fun x => (hseq x).choose
  have ha_ghost (x : R) {n : ℕ} (hn : n ≠ 0) : ghostPoly n (aFun x) = ψ n x :=
    (hseq x).choose_spec n hn
  let E : R → PowerSeries R := fun x =>
    PowerSeries.mk fun n => PowerSeries.coeff n (PowerSeries.prodOneSubCMulXPow n (aFun x))
  let Ψ : R → PowerSeries R := fun x =>
    PowerSeries.mk fun n => if n = 0 then 0 else ψ n x
  have hE0 (x : R) : PowerSeries.constantCoeff (E x) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk,
      PowerSeries.prodOneSubCMulXPow_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
  have hE1 (x : R) : PowerSeries.coeff 1 (E x) = -x := by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_prodOneSubCMulXPow 1 1 Nat.one_pos le_rfl]
    simp only [Nat.sub_self, PowerSeries.prodOneSubCMulXPow_zero, PowerSeries.coeff_one,
      one_ne_zero, ite_false, zero_sub]
    have h1 := ha_ghost x one_ne_zero
    simp only [ghostPoly, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_mul,
      Nat.div_one, pow_one, ψ, adamsOfPrimes, RingHom.id_apply] at h1
    rw [h1]
  have hE_eq (x : R) {N d : ℕ} (hd : d ≤ N) :
      PowerSeries.coeff d (E x) = PowerSeries.coeff d (PowerSeries.prodOneSubCMulXPow N (aFun x)) := by
    rw [PowerSeries.coeff_mk, coeff_prodOneSubCMulXPow_eq_of_le hd]
  have hE_ode (x : R) : PowerSeries.X * PowerSeries.derivative (E x) + E x * Ψ x = 0 := by
    ext N
    rw [map_zero, map_add]
    have h0 := coeff_euler_logDeriv N (aFun x)
    rw [map_add] at h0
    rw [← h0]
    congr 1
    · cases N with
      | zero => simp only [PowerSeries.coeff_zero_X_mul]
      | succ M =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hE_eq x le_rfl]
    · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsum : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
      rw [hE_eq x (N := N) (by omega)]
      congr 1
      rw [PowerSeries.coeff_mk, map_sum]
      by_cases hp2 : p.2 = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd hp2 h]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd (h.symm.trans hp2) (Finset.mem_Ioc.mp hk).1.ne']
      · rw [ite_eq_right_iff.mpr fun h => absurd h hp2]
        have hp2mem : p.2 ∈ Finset.Ioc 0 N := Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hp2, by omega⟩
        rw [Finset.sum_eq_single p.2]
        · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h => absurd rfl h, ha_ghost x hp2]
        · intro k _ hkp2
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm hkp2]
        · intro hnot
          exact absurd hp2mem hnot
  have hode_unique {f g h : PowerSeries R} (hf0 : PowerSeries.constantCoeff f = 1)
      (hg0 : PowerSeries.constantCoeff g = 1)
      (hf : PowerSeries.X * PowerSeries.derivative f + f * h = 0)
      (hg : PowerSeries.X * PowerSeries.derivative g + g * h = 0) : f = g := by
    have hgu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (hg0.symm ▸ isUnit_one)
    obtain ⟨u, hu⟩ := hgu
    let q : PowerSeries R := f * ↑u⁻¹
    have hq0 : PowerSeries.constantCoeff q = 1 := by
      have huinv : PowerSeries.constantCoeff (↑u⁻¹ : PowerSeries R) = 1 := by
        have := congrArg PowerSeries.constantCoeff (show g * ↑u⁻¹ = 1 by rw [← hu]; exact u.mul_inv)
        rw [map_mul, map_one, hg0, one_mul] at this
        exact this
      rw [map_mul, hf0, huinv, mul_one]
    have hqg : q * g = f := by
      simp only [q, mul_assoc, ← hu, Units.inv_mul, mul_one]
    have hq_deriv : PowerSeries.X * PowerSeries.derivative q * g = 0 := by
      have h1 : PowerSeries.X * PowerSeries.derivative (q * g) =
          PowerSeries.X * PowerSeries.derivative q * g + q * (PowerSeries.X * PowerSeries.derivative g) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [hqg] at h1
      have hf' : PowerSeries.X * PowerSeries.derivative f = -(f * h) := eq_neg_of_add_eq_zero_left hf
      have hg' : PowerSeries.X * PowerSeries.derivative g = -(g * h) := eq_neg_of_add_eq_zero_left hg
      rw [hf', hg', ← hqg] at h1
      linear_combination h1.symm
    have hqX : PowerSeries.X * PowerSeries.derivative q = 0 := by
      have := congrArg (· * (↑u⁻¹ : PowerSeries R)) hq_deriv
      simpa only [mul_assoc, ← hu, Units.mul_inv, mul_one, zero_mul] using this
    have hq1 : q = 1 := by
      ext n
      cases n with
      | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, hq0, map_one]
      | succ k =>
        have h := congrArg (PowerSeries.coeff (k + 1)) hqX
        rw [map_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
        rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h0 => absurd h0 (Nat.succ_ne_zero k)]
        exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
          (by
            rw [nsmul_eq_mul, nsmul_eq_mul, mul_zero]
            simpa only [Nat.cast_succ, mul_comm] using h)
    rw [← hqg, hq1, one_mul]
  have hE_add (x y : R) : E (x + y) = E x * E y := by
    have hΨ_add : Ψ (x + y) = Ψ x + Ψ y := by
      ext n
      simp only [Ψ, map_add, PowerSeries.coeff_mk]
      split_ifs <;> simp only [add_zero]
    refine hode_unique (hE0 (x + y)) (by rw [map_mul, hE0, hE0, mul_one]) (hE_ode (x + y)) ?_
    rw [hΨ_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hx := hE_ode x
    have hy := hE_ode y
    linear_combination E y * hx + E x * hy
  have hE_one : E 1 = 1 - PowerSeries.X := by
    have hΨ1 : Ψ 1 = PowerSeries.mk fun n => if n = 0 then 0 else 1 := by
      ext n
      simp only [Ψ, PowerSeries.coeff_mk]
      split_ifs <;> simp only [map_one]
    refine hode_unique (hE0 1) (by rw [map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero])
      (hE_ode 1) ?_
    rw [hΨ1]
    ext n
    rw [map_zero, map_add, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
      zero_sub, mul_neg, mul_one]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_neg, map_mul, map_sub,
        PowerSeries.constantCoeff_X, map_one, sub_zero, PowerSeries.constantCoeff_mk,
        ite_true, mul_zero, neg_zero, add_zero]
    | succ k =>
      rw [map_neg, PowerSeries.coeff_X, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
        ite_eq_right_iff.mpr fun h0 => absurd h0 (Nat.succ_ne_zero k), PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      cases k with
      | zero => simp
      | succ m => simp
  let Λ : PreLambdaStructure R :=
    { lambda := fun n x => (-1 : R) ^ n * PowerSeries.coeff n (E x)
      lambda_zero := fun x => by
        rw [pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, hE0]
      lambda_one := fun x => by
        rw [pow_one, hE1]; ring
      lambda_add := fun n x y => by
        rw [hE_add, PowerSeries.coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring }
  have hrescale (x : R) : PowerSeries.rescale (-1) (Λ.totalSeries x) = E x := by
    ext n
    rw [PreLambdaStructure.coeff_rescale_totalSeries]
    change (-1 : R) ^ n * ((-1 : R) ^ n * PowerSeries.coeff n (E x)) = _
    rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  have hline : Λ.IsLine 1 := by
    rw [PreLambdaStructure.isLine_iff]
    intro n hn
    change (-1 : R) ^ n * PowerSeries.coeff n (E 1) = 0
    rw [hE_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero, mul_zero]
  have hadams : ∀ n, n ≠ 0 → ∀ x, Λ.adams n x = ψ n x := by
    intro n hn x
    have hseries : Ψ x = Λ.adamsSeries x := by
      rw [PreLambdaStructure.eq_adamsSeries_iff, hrescale]
      exact eq_neg_of_add_eq_zero_right (hE_ode x)
    have := congrArg (PowerSeries.coeff n) hseries.symm
    simpa only [PreLambdaStructure.coeff_adamsSeries, Ψ, PowerSeries.coeff_mk,
      ite_eq_right_iff.mpr fun h0 => absurd h0 hn] using this
  refine ⟨Λ, special_of_adams Λ hline ψ hadams
    (fun n m hn hm x => (adamsOfPrimes_mul φ hcomm n m hn hm x).symm), fun p x => ?_⟩
  rw [hadams p.val p.property.ne_zero x, adamsOfPrimes_prime φ hcomm]

/-! ### Part 3: Universal λ-ring, Adams as λ-hom, and Borger's criterion -/

private theorem dvd_add_pow_sub_pow_add_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a b : R) : (p : R) ∣ (a + b) ^ p - a ^ p - b ^ p := by
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  have hppos : 0 < p := hp.pos
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hppos).symm⟩
  rw [hm, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_sub_cancel_right, ← hm]
  refine Finset.dvd_sum fun i hi => ?_
  have hi1 : 0 < i + 1 := Nat.succ_pos i
  have hi2 : i + 1 < p := by
    have := Finset.mem_range.mp hi
    omega
  have hch : (p : R) ∣ (p.choose (i + 1) : R) := by
    have hnot_fac : ∀ k < p, ¬ p ∣ k.factorial := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.factorial_zero]; exact hp.not_dvd_one
      | succ m ih =>
        intro hm h
        rw [Nat.factorial_succ] at h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
        · exact ih (by omega) h2
    have hnat : p ∣ p.choose (i + 1) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hi2)
      have hdvd : p ∣ p.choose (i + 1) * (i + 1).factorial * (p - (i + 1)).factorial := by
        rw [hfac]; exact Nat.dvd_factorial hp.pos le_rfl
      exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hdvd).resolve_right (hnot_fac _ (by omega)))).resolve_right
        (hnot_fac _ hi2)
    obtain ⟨q, hq⟩ := hnat
    exact ⟨(q : R), by rw [← Nat.cast_mul, hq]⟩
  exact dvd_mul_of_dvd_right hch _

private theorem dvd_neg_pow_add_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (a : R) :
    (p : R) ∣ (-a) ^ p + a ^ p := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact ⟨a ^ 2, by ring⟩
  · have h : (-a) ^ p = -(a ^ p) := by
      rw [neg_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_mul]
    rw [h, neg_add_cancel]
    exact dvd_zero _

private def frobeniusLiftSubring {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (φ : R →+* R) :
    Subring R where
  carrier := {x | (p : R) ∣ φ x - x ^ p}
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_pow hp.ne_zero, sub_zero, dvd_zero]
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, one_pow, sub_self, dvd_zero]
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have h1 := dvd_add ha hb
    have h2 := dvd_add_pow_sub_pow_add_pow hp a b
    have heq : φ (a + b) - (a + b) ^ p =
        (φ a - a ^ p) + (φ b - b ^ p) - ((a + b) ^ p - a ^ p - b ^ p) := by
      rw [map_add]; ring
    rw [heq]
    exact dvd_sub h1 h2
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h1 := dvd_neg.mpr ha
    have h2 := dvd_neg_pow_add_pow hp a
    have heq : φ (-a) - (-a) ^ p = -(φ a - a ^ p) - ((-a) ^ p + a ^ p) := by
      rw [map_neg]; ring
    rw [heq]
    exact dvd_sub h1 h2
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have heq : φ (a * b) - (a * b) ^ p = φ a * (φ b - b ^ p) + (φ a - a ^ p) * b ^ p := by
      rw [map_mul, mul_pow]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)

private theorem esymm_pow_eq_sum_powersetCard {S : Type*} [CommRing S] (s : Multiset S)
    (k n : ℕ) :
    (((s.powersetCard k).map Multiset.prod).map (· ^ n)).sum = (s.map (· ^ n)).esymm k := by
  rw [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, Multiset.prod_map_pow, Multiset.map_id']

private theorem univLambda_exists :
    ∃ Λ : PreLambdaStructure (MvPolynomial ℕ ℤ), Λ.IsSpecial ∧
      ∀ r : ℕ, Λ.lambda (r + 1) (X 0) = X r := by
  let φ : Nat.Primes → (MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ) := fun p =>
    (aeval (fun r => aeval (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly p.val))).toRingHom
  have hφ_eval (p : Nat.Primes) {S : Type} [CommRing S] (s : Multiset S) (F : MvPolynomial ℕ ℤ) :
      aeval (fun r => s.esymm (r + 1)) (φ p F) =
        aeval (fun r => (s.map (· ^ p.val)).esymm (r + 1)) F := by
    have hcomp := comp_aeval_apply (R := ℤ)
      (fun r => aeval (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly p.val))
      (aeval (fun r => s.esymm (r + 1))) F
    change aeval (fun r => s.esymm (r + 1)) (aeval _ F) = _
    rw [hcomp]
    refine congrArg (fun g => aeval g F) (funext fun r => ?_)
    have hcomp2 := comp_aeval_apply (R := ℤ) (fun i => lambdaIterationPoly (i + 1) (r + 1))
      (aeval (fun r => s.esymm (r + 1))) (lambdaAdamsPoly p.val)
    rw [hcomp2]
    have hiter : (fun i => (aeval (fun r => s.esymm (r + 1))) (lambdaIterationPoly (i + 1) (r + 1))) =
        fun i => ((s.powersetCard (r + 1)).map Multiset.prod).esymm (i + 1) := by
      funext i
      exact aeval_lambdaIterationPoly (i + 1) (r + 1) s
    rw [hiter, aeval_lambdaAdamsPoly p.property.ne_zero, esymm_pow_eq_sum_powersetCard]
  have hcomm : ∀ p q F, φ p (φ q F) = φ q (φ p F) := by
    intro p q F
    apply eq_of_forall_aeval_multiset_esymm
    intro S _ s
    rw [hφ_eval p s, hφ_eval q, hφ_eval q s, hφ_eval p, Multiset.map_map, Multiset.map_map]
    refine congrArg (fun g => aeval g F) (funext fun r => ?_)
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, ← pow_mul, mul_comm]
  have hfrob : ∀ p F, (p.val : MvPolynomial ℕ ℤ) ∣ φ p F - F ^ p.val := by
    intro p F
    let l : ℕ := p.val
    have hl : l.Prime := p.property
    let S := frobeniusLiftSubring hl (φ p)
    change F ∈ S
    induction F using MvPolynomial.induction_on with
    | C z =>
      have : (C z : MvPolynomial ℕ ℤ) = (z : MvPolynomial ℕ ℤ) :=
        (map_intCast (C : ℤ →+* MvPolynomial ℕ ℤ) z).symm
      rw [this]
      simpa only [zsmul_eq_mul, mul_one] using zsmul_mem S.one_mem z
    | add a b ha hb => exact S.add_mem ha hb
    | mul_X a r ha =>
      refine S.mul_mem ha ?_
      change (l : MvPolynomial ℕ ℤ) ∣ φ p (X r) - X r ^ l
      have hX : φ p (X r) - X r ^ l =
          aeval (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly l - X 0 ^ l) := by
        rw [map_sub, map_pow, aeval_X, Nat.zero_add, lambdaIterationPoly_one_left (Nat.succ_ne_zero r),
          Nat.succ_sub_one]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, l]
      rw [hX]
      obtain ⟨q, hq⟩ := natCast_dvd_lambdaAdamsPoly_sub_X_pow hl
      rw [hq, map_mul, map_natCast]
      exact dvd_mul_right _ _
  obtain ⟨Λ, hΛ, hΛ_adams⟩ := wilkerson_lambdaStructure φ hcomm hfrob
  have hΛ_eval (n : ℕ) (hn : n ≠ 0) {S : Type} [CommRing S] (s : Multiset S) (F : MvPolynomial ℕ ℤ) :
      aeval (fun r => s.esymm (r + 1)) (Λ.adams n F) =
        aeval (fun r => (s.map (· ^ n)).esymm (r + 1)) F := by
    induction n using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      rcases n with _ | _ | k
      · exact absurd rfl hn
      · simp only [Nat.zero_add, PreLambdaStructure.adams_one, AddMonoidHom.id_apply, pow_one,
          Multiset.map_id']
      · let p : Nat.Primes := ⟨(k + 2).minFac, Nat.minFac_prime (by omega)⟩
        obtain ⟨m, hm⟩ := Nat.minFac_dvd (k + 2)
        have hm0 : m ≠ 0 := fun h => by rw [h, mul_zero] at hm; omega
        have hmlt : m < k + 2 := by
          have := p.property.one_lt
          have := Nat.pos_of_ne_zero hm0
          nlinarith
        have hpm : p.val * m = k + 2 := hm.symm
        rw [← hpm, ← hΛ.adams_adams, hΛ_adams p, hφ_eval p s, ih m hmlt hm0, Multiset.map_map]
        refine congrArg (fun g => aeval g F) (funext fun r => ?_)
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp only [Function.comp_apply, ← pow_mul, mul_comm]
  have hX0 : ∀ r : ℕ, Λ.lambda (r + 1) (X 0) = X r := by
    have := adamsPolynomial_coordinates (a := fun r => Λ.lambda (r + 1) (X 0)) (b := X) fun n hn => by
      rw [← Λ.adams_eq_aeval_lambdaAdamsPoly]
      have hXid : ∀ (inst : Algebra ℤ (MvPolynomial ℕ ℤ)) (P : MvPolynomial ℕ ℤ),
          @aeval ℤ (MvPolynomial ℕ ℤ) ℕ _ _ inst X P = P := by
        intro inst P
        induction P using MvPolynomial.induction_on with
        | C z =>
          have : (C z : MvPolynomial ℕ ℤ) = (z : MvPolynomial ℕ ℤ) :=
            (map_intCast (C : ℤ →+* MvPolynomial ℕ ℤ) z).symm
          rw [this, map_intCast]
        | add p q hp hq => rw [map_add, hp, hq]
        | mul_X p r hp => rw [map_mul, aeval_X, hp]
      rw [hXid]
      apply eq_of_forall_aeval_multiset_esymm
      intro S _ s
      rw [hΛ_eval n hn s (X 0), aeval_X, Multiset.esymm_one, aeval_lambdaAdamsPoly hn]
    exact fun r => congrFun this r
  exact ⟨Λ, hΛ, hX0⟩

private theorem aeval_lambda_isPreLambdaHom {R : Type*} [CommRing R]
    (ΛU : PreLambdaStructure (MvPolynomial ℕ ℤ)) (hU : ΛU.IsSpecial)
    (hX0 : ∀ r : ℕ, ΛU.lambda (r + 1) (X 0) = X r)
    (Λ : PreLambdaStructure R) (hΛ : Λ.IsSpecial) (x : R) :
    ∀ (n : ℕ) (F : MvPolynomial ℕ ℤ),
      aeval (fun r => Λ.lambda (r + 1) x) (ΛU.lambda n F) =
        Λ.lambda n (aeval (fun r => Λ.lambda (r + 1) x) F) := by
  let ev : MvPolynomial ℕ ℤ →+* R := (aeval (fun r => Λ.lambda (r + 1) x)).toRingHom
  let S : Subring (MvPolynomial ℕ ℤ) :=
    { carrier := {F | ∀ n, ev (ΛU.lambda n F) = Λ.lambda n (ev F)}
      zero_mem' := fun n => by
        simp only [map_zero, PreLambdaStructure.lambda_apply_zero]
        split_ifs <;> simp only [map_one, map_zero]
      one_mem' := fun n => by
        rcases n with _ | _ | k
        · simp only [PreLambdaStructure.lambda_zero, map_one]
        · simp only [Nat.zero_add, PreLambdaStructure.lambda_one, map_one]
        · rw [hU.isLine_one.lambda_eq_zero (by omega), map_zero, map_one,
            hΛ.isLine_one.lambda_eq_zero (by omega)]
      add_mem' := fun {F G} hF hG n => by
        simp only [Set.mem_ofPred_eq] at hF hG ⊢
        rw [ΛU.lambda_add, map_add, Λ.lambda_add, map_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [map_mul, hF, hG]
      neg_mem' := fun {F} hF n => by
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          cases n with
          | zero => simp only [PreLambdaStructure.lambda_zero, map_one]
          | succ k =>
            rw [ΛU.lambda_neg_of_ne_zero (Nat.succ_ne_zero k), map_neg, map_neg,
              Λ.lambda_neg_of_ne_zero (Nat.succ_ne_zero k), map_sum]
            congr 1
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp' := Finset.mem_filter.mp hp
            have hsum : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp'.1
            have hp2 : p.2 ≠ 0 := hp'.2
            rw [map_mul, ih p.1 (by omega), map_neg, hF p.2]
      mul_mem' := fun {F G} hF hG n => by
        simp only [Set.mem_ofPred_eq] at hF hG ⊢
        rw [hU.lambda_mul, map_mul, hΛ.lambda_mul]
        have hcomp := comp_aeval_apply (R := ℤ)
          (Sum.elim (fun r => ΛU.lambda (r + 1) F) fun r => ΛU.lambda (r + 1) G)
          ev.toIntAlgHom (lambdaProductPoly n)
        change ev.toIntAlgHom _ = _
        rw [hcomp]
        refine congrArg (fun g => aeval g (lambdaProductPoly n)) (funext fun i => ?_)
        cases i with
        | inl r => exact hF (r + 1)
        | inr r => exact hG (r + 1) }
  have hmem : ∀ F : MvPolynomial ℕ ℤ, F ∈ S := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C z =>
      have : (C z : MvPolynomial ℕ ℤ) = (z : MvPolynomial ℕ ℤ) := (map_intCast (C : ℤ →+* MvPolynomial ℕ ℤ) z).symm
      rw [this]
      exact zsmul_mem S.one_mem z |> fun h => by simpa only [zsmul_eq_mul, mul_one] using h
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p r hp =>
      refine S.mul_mem hp fun n => ?_
      have hevXr : ev (X r) = Λ.lambda (r + 1) x := by
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [hevXr, ← hX0 r, hU.lambda_lambda, hΛ.lambda_lambda]
      have hcomp := comp_aeval_apply (R := ℤ) (fun i => ΛU.lambda (i + 1) (X 0))
        ev.toIntAlgHom (lambdaIterationPoly n (r + 1))
      change ev.toIntAlgHom _ = _
      rw [hcomp]
      refine congrArg (fun g => aeval g (lambdaIterationPoly n (r + 1))) (funext fun i => ?_)
      simp only [hX0, ev, AlgHom.toRingHom_eq_coe, RingHom.toIntAlgHom_apply, RingHom.coe_coe, aeval_X]
  exact fun n F => hmem F n

private theorem adamsRingHom_map_lambda {R : Type*} [CommRing R]
    (Λ : PreLambdaStructure R) (hΛ : Λ.IsSpecial) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℕ) (x : R) :
    Λ.adams ℓ (Λ.lambda k x) = Λ.lambda k (Λ.adams ℓ x) := by
  obtain ⟨ΛU, hU, hX0⟩ := univLambda_exists
  let ev : PreLambdaHom ΛU Λ :=
    ⟨(aeval (fun r => Λ.lambda (r + 1) x)).toRingHom, fun n F =>
      aeval_lambda_isPreLambdaHom ΛU hU hX0 Λ hΛ x n F⟩
  have hU_comm : ΛU.adams ℓ (ΛU.lambda k (X 0)) = ΛU.lambda k (ΛU.adams ℓ (X 0)) := by
    cases k with
    | zero =>
      rw [ΛU.lambda_zero, ΛU.lambda_zero, hU.adams_apply_one hℓ]
    | succ k =>
      have := adamsPolynomial_coordinates
        (a := fun r => ΛU.adams ℓ (ΛU.lambda (r + 1) (X 0)))
        (b := fun r => ΛU.lambda (r + 1) (ΛU.adams ℓ (X 0))) fun m hm => by
          rw [← ΛU.adams_eq_aeval_lambdaAdamsPoly, hU.adams_adams, mul_comm m ℓ, ← hU.adams_adams]
          have hcomp := comp_aeval_apply (R := ℤ) (fun r => ΛU.lambda (r + 1) (X 0))
            (hU.adamsRingHom hℓ).toIntAlgHom (lambdaAdamsPoly m)
          rw [← ΛU.adams_eq_aeval_lambdaAdamsPoly] at hcomp
          simpa only [RingHom.toIntAlgHom_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom] using hcomp.symm
      exact congrFun this k
  have hev := congrArg ev hU_comm
  rw [ev.map_adams, ev.map_lambda, ev.map_lambda, ev.map_adams] at hev
  have hevX0 : ev (X 0) = x := by
    change aeval (fun r => Λ.lambda (r + 1) x) (X 0) = x
    rw [aeval_X, Nat.zero_add, Λ.lambda_one]
  rwa [hevX0] at hev

private theorem adams_canonicalDelta {R : Type*} [CommRing R]
    (Λ : PreLambdaStructure R) (hΛ : Λ.IsSpecial) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (p : Nat.Primes) (x : R) :
    Λ.adams ℓ (canonicalDelta Λ p x) =
      canonicalDelta Λ p (Λ.adams ℓ x) := by
  let ψ : PreLambdaHom Λ Λ :=
    ⟨hΛ.adamsRingHom hℓ, fun k y => by
      change (hΛ.adamsRingHom hℓ) (Λ.lambda k y) = Λ.lambda k ((hΛ.adamsRingHom hℓ) y)
      rw [hΛ.coe_adamsRingHom]
      exact adamsRingHom_map_lambda Λ hΛ hℓ k y⟩
  have h := ψ.map_aeval_lambda x (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose
  change (hΛ.adamsRingHom hℓ) (canonicalDelta Λ p x) =
    canonicalDelta Λ p ((hΛ.adamsRingHom hℓ) x) at h
  simpa only [hΛ.coe_adamsRingHom] using h

private theorem multiset_sum_mul {R : Type*} [CommSemiring R] (s : Multiset R) (a : R) :
    s.sum * a = (s.map (· * a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.sum_zero, zero_mul, Multiset.map_zero]
  | cons x t ih => simp only [Multiset.sum_cons, add_mul, ih, Multiset.map_cons]

private theorem esymm_map_C_mul_X {S : Type*} [CommRing S] (s : Multiset S) (r : ℕ) :
    (s.map fun a => Polynomial.C a * Polynomial.X).esymm r =
      Polynomial.C (s.esymm r) * Polynomial.X ^ r := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
    map_multiset_sum, multiset_sum_mul, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  have hcard : t.card = r := (Multiset.mem_powersetCard.mp ht).2
  simp only [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, hcard, map_multiset_prod]

private theorem nthRootsFinset_eq_image_range {K : Type*} [CommRing K] [IsDomain K]
    {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) :
    (Finset.range n).prod (fun k => Polynomial.X - Polynomial.C (ζ ^ k)) =
      Polynomial.X ^ n - 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Polynomial.X_pow_sub_one_eq_prod hn hζ]
  refine Finset.prod_bij (fun k _ => ζ ^ k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro a ha b hb hab
    exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  · intro y hy
    rw [Polynomial.mem_nthRootsFinset hn] at hy
    obtain ⟨k, hkn, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
    exact ⟨k, Finset.mem_range.mpr hkn, rfl⟩

private theorem aeval_algebraInt_eq {T : Type*} [CommRing T] (inst₁ inst₂ : Algebra ℤ T)
    (f : ℕ → T) (P : MvPolynomial ℕ ℤ) :
    @aeval ℤ T ℕ _ _ inst₁ f P = @aeval ℤ T ℕ _ _ inst₂ f P := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [@aeval_C ℤ T ℕ _ _ inst₁, @aeval_C ℤ T ℕ _ _ inst₂]
    exact RingHom.congr_fun (RingHom.ext_int _ _) z
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p r hp => rw [map_mul, map_mul, @aeval_X ℤ T ℕ _ _ inst₁, @aeval_X ℤ T ℕ _ _ inst₂, hp]

private theorem aeval_lambdaAdamsPoly_any {T : Type*} [CommRing T] [inst : Algebra ℤ T]
    {n : ℕ} (hn : n ≠ 0) (s : Multiset T) :
    @aeval ℤ T ℕ _ _ inst (fun r => s.esymm (r + 1)) (lambdaAdamsPoly n) = (s.map (· ^ n)).sum := by
  have h := aeval_lambdaAdamsPoly hn s
  rwa [aeval_algebraInt_eq inst _]

private theorem delta_iter_universal_poly (l : ℕ) (hl : l.Prime) (m : ℕ) (hm : 0 < m) :
    ∃ Q : MvPolynomial ℕ ℤ, (∀ d ∈ Q.support, ∀ r ∈ d.support, r + 1 < l * m) ∧
      aeval (fun i => lambdaIterationPoly (i + 1) m)
          (natCast_dvd_lambdaAdamsPoly_sub_X_pow hl).choose =
        C ((-1 : ℤ) ^ ((l - 1) * m)) * X (l * m - 1) + Q := by
  let δP : MvPolynomial ℕ ℤ := (natCast_dvd_lambdaAdamsPoly_sub_X_pow hl).choose
  have hδP : (l : MvPolynomial ℕ ℤ) * δP = lambdaAdamsPoly l - X 0 ^ l :=
    ((natCast_dvd_lambdaAdamsPoly_sub_X_pow hl).choose_spec).symm
  let F : MvPolynomial ℕ ℤ := aeval (fun i => lambdaIterationPoly (i + 1) m) δP
  have hpF : (l : MvPolynomial ℕ ℤ) * F =
      aeval (fun i => lambdaIterationPoly (i + 1) m) (lambdaAdamsPoly l) - X (m - 1) ^ l := by
    have := congrArg (aeval (fun i => lambdaIterationPoly (i + 1) m)) hδP
    rw [map_mul, map_natCast, map_sub, map_pow, aeval_X, Nat.zero_add,
      lambdaIterationPoly_one_left hm.ne'] at this
    exact this
  let n : ℕ := l * m
  have hn_pos : 0 < n := Nat.mul_pos hl.pos hm
  -- Step 1: weighted homogeneity of F of weight n = l * m
  let scale : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial (MvPolynomial ℕ ℤ) :=
    aeval (fun r => Polynomial.C (X r) * Polynomial.X ^ (r + 1))
  have hscale_pF : scale ((l : MvPolynomial ℕ ℤ) * F) =
      Polynomial.C ((l : MvPolynomial ℕ ℤ) * F) * Polynomial.X ^ n := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    apply eq_of_forall_aeval_multiset_esymm
    intro S _ s
    let evS : MvPolynomial ℕ ℤ →+* S := (aeval (fun r => s.esymm (r + 1))).toRingHom
    let mapS : Polynomial (MvPolynomial ℕ ℤ) →+* Polynomial S := Polynomial.mapRingHom evS
    suffices hpoly : mapS (scale ((l : MvPolynomial ℕ ℤ) * F)) =
        mapS (Polynomial.C ((l : MvPolynomial ℕ ℤ) * F) * Polynomial.X ^ n) by
      have hk := congrArg (fun P => P.coeff k) hpoly
      simpa only [mapS, Polynomial.coe_mapRingHom, Polynomial.coeff_map, evS,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hk
    have hmap_scale (G : MvPolynomial ℕ ℤ) :
        mapS (scale G) = aeval (fun r => (s.map fun a => Polynomial.C a * Polynomial.X).esymm (r + 1)) G := by
      induction G using MvPolynomial.induction_on with
      | C z =>
        have h1 : scale (C z) = (z : Polynomial (MvPolynomial ℕ ℤ)) := by
          change aeval _ (C z) = _; rw [aeval_C, eq_intCast]
        rw [h1, map_intCast, aeval_C, eq_intCast]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p r hp =>
        rw [map_mul, map_mul, map_mul, hp]
        congr 1
        change mapS (aeval _ (X r)) = aeval _ (X r)
        simp only [aeval_X, mapS, map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.map_X, evS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, esymm_map_C_mul_X]
    have hmap_rhs : mapS (Polynomial.C ((l : MvPolynomial ℕ ℤ) * F) * Polynomial.X ^ n) =
        Polynomial.C (evS ((l : MvPolynomial ℕ ℤ) * F)) * Polynomial.X ^ n := by
      simp only [mapS, map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.map_X]
    rw [hmap_scale, hmap_rhs, hpF, map_sub, map_pow, aeval_X]
    have h1 : (aeval (fun r => (s.map fun a => Polynomial.C a * Polynomial.X).esymm (r + 1)))
          (aeval (fun i => lambdaIterationPoly (i + 1) m) (lambdaAdamsPoly l)) =
        Polynomial.C ((s.map (· ^ l)).esymm m) * Polynomial.X ^ n := by
      rw [comp_aeval_apply]
      have hiter : (fun i => (aeval (fun r => (s.map fun a => Polynomial.C a * Polynomial.X).esymm (r + 1)))
          (lambdaIterationPoly (i + 1) m)) =
          fun i => (((s.map fun a => Polynomial.C a * Polynomial.X).powersetCard m).map Multiset.prod).esymm (i + 1) := by
        funext i; exact aeval_lambdaIterationPoly (i + 1) m _
      rw [hiter, aeval_lambdaAdamsPoly_any hl.ne_zero, esymm_pow_eq_sum_powersetCard,
        Multiset.map_map]
      have hmap_pow : ((s.map (fun a => (Polynomial.C a * Polynomial.X) ^ l)).esymm m) =
          Polynomial.C ((s.map (· ^ l)).esymm m) * Polynomial.X ^ n := by
        rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.powersetCard_map,
          Multiset.map_map, Multiset.map_map, map_multiset_sum, multiset_sum_mul,
          Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun t ht => ?_
        have hcard : t.card = m := (Multiset.mem_powersetCard.mp ht).2
        simp only [Function.comp_apply, mul_pow, ← map_pow, Multiset.prod_map_mul,
          Multiset.map_const', Multiset.prod_replicate, hcard, map_multiset_prod, ← pow_mul, n,
          Multiset.map_map]
      simpa only [Function.comp_apply] using hmap_pow
    have h2 : ((s.map fun a => Polynomial.C a * Polynomial.X).esymm (m - 1 + 1)) ^ l =
        Polynomial.C ((s.esymm m) ^ l) * Polynomial.X ^ n := by
      rw [Nat.sub_add_cancel hm, esymm_map_C_mul_X, mul_pow, ← map_pow, ← pow_mul, mul_comm m l]
    have h3 : evS (aeval (fun i => lambdaIterationPoly (i + 1) m) (lambdaAdamsPoly l) -
          X (m - 1) ^ l) =
        (s.map (· ^ l)).esymm m - (s.esymm m) ^ l := by
      change aeval (fun r => s.esymm (r + 1)) _ = _
      rw [map_sub, map_pow, aeval_X, Nat.sub_add_cancel hm, comp_aeval_apply]
      have hiter : (fun i => (aeval (fun r => s.esymm (r + 1))) (lambdaIterationPoly (i + 1) m)) =
          fun i => ((s.powersetCard m).map Multiset.prod).esymm (i + 1) := by
        funext i; exact aeval_lambdaIterationPoly (i + 1) m s
      rw [hiter, aeval_lambdaAdamsPoly_any hl.ne_zero, esymm_pow_eq_sum_powersetCard]
    rw [h1, h2, h3, map_sub, sub_mul]
  have hscale_F : scale F = Polynomial.C F * Polynomial.X ^ n := by
    rw [map_mul, map_natCast, map_mul, map_natCast, mul_assoc] at hscale_pF
    exact eq_of_nsmul_eq_nsmul_of_addCommute hl.ne_zero (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hscale_pF)
  -- Read off weights of all monomials in support of F
  let wt : (ℕ →₀ ℕ) → ℕ := fun d => d.sum fun r k => k * (r + 1)
  have hscale_monomial (d : ℕ →₀ ℕ) (c : ℤ) :
      scale (monomial d c) = Polynomial.C (monomial d c) * Polynomial.X ^ (wt d) := by
    rw [monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, mul_assoc]
    have hC : scale (C c) = Polynomial.C (C c) := by
      change aeval _ (C c) = _
      rw [aeval_C, eq_intCast]
      exact (map_intCast (Polynomial.C.comp (C : ℤ →+* MvPolynomial ℕ ℤ)) c).symm
    rw [hC]
    congr 1
    have hprod : ∏ r ∈ d.support, (Polynomial.C (X r : MvPolynomial ℕ ℤ) * Polynomial.X ^ (r + 1)) ^ d r =
        (∏ r ∈ d.support, Polynomial.C ((X r : MvPolynomial ℕ ℤ) ^ d r)) *
          Polynomial.X ^ (∑ r ∈ d.support, d r * (r + 1)) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (r + 1) (d r)]
    have hscale_prod : ∏ r ∈ d.support, scale (X r ^ d r) =
        ∏ r ∈ d.support, (Polynomial.C (X r) * Polynomial.X ^ (r + 1)) ^ d r := by
      refine Finset.prod_congr rfl fun r _ => by rw [map_pow, aeval_X]
    rw [hscale_prod, hprod, map_prod]
    rfl
  have hwt : ∀ d ∈ F.support, wt d = n := by
    intro d hd
    have hcoeff_L : ((scale F).coeff (wt d)).coeff d = F.coeff d := by
      have hsum_coeff (s : Finset (ℕ →₀ ℕ)) (g : (ℕ →₀ ℕ) → Polynomial (MvPolynomial ℕ ℤ)) (k : ℕ) :
          (∑ x ∈ s, g x).coeff k = ∑ x ∈ s, (g x).coeff k :=
        map_sum (Polynomial.lcoeff (MvPolynomial ℕ ℤ) k) g s
      have hmv_coeff_sum (s : Finset (ℕ →₀ ℕ)) (g : (ℕ →₀ ℕ) → MvPolynomial ℕ ℤ) :
          (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d := by
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; rw [AddMonoidAlgebra.coeff_zero]; rfl
        | cons a t ha ih => simp only [Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
      conv_lhs => rw [F.as_sum, map_sum, hsum_coeff]
      rw [hmv_coeff_sum]
      rw [Finset.sum_eq_single d]
      · rw [hscale_monomial, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_iff.mpr (fun h => absurd rfl h), MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · intro e _ hed
        rw [hscale_monomial, Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hed]
        · rw [AddMonoidAlgebra.coeff_zero]; rfl
      · intro hnot
        exact absurd hd hnot
    have hcoeff_R : ((Polynomial.C F * Polynomial.X ^ n).coeff (wt d)).coeff d =
        if wt d = n then F.coeff d else 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · rfl
      · rw [AddMonoidAlgebra.coeff_zero]; rfl
    rw [hscale_F, hcoeff_R] at hcoeff_L
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h => absurd h hne] at hcoeff_L
    exact (MvPolynomial.mem_support_iff.mp hd) hcoeff_L.symm
  -- Step 2: peel off X (n - 1)
  let c : ℤ := F.coeff (Finsupp.single (n - 1) 1)
  let Q : MvPolynomial ℕ ℤ := F - C c * X (n - 1)
  have hQ_supp : ∀ d ∈ Q.support, d ∈ F.support ∧ d ≠ Finsupp.single (n - 1) 1 := by
    intro d hdQ
    have hd_ne : d ≠ Finsupp.single (n - 1) 1 := by
      intro heq
      subst heq
      have h0 : Q.coeff (Finsupp.single (n - 1) 1) = 0 := by
        show (F - C c * X (n - 1)).coeff (Finsupp.single (n - 1) 1) = 0
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one, sub_self]
      exact (MvPolynomial.mem_support_iff.mp hdQ) h0
    refine ⟨?_, hd_ne⟩
    rw [MvPolynomial.mem_support_iff] at hdQ ⊢
    intro h0
    apply hdQ
    show (F - C c * X (n - 1)).coeff d = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h0, zero_sub, neg_eq_zero,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_right_iff.mpr fun h => absurd h.symm hd_ne, mul_zero]
  have hQ_vars : ∀ d ∈ Q.support, ∀ r ∈ d.support, r + 1 < n := by
    intro d hdQ r hr
    obtain ⟨hdF, hd_ne⟩ := hQ_supp d hdQ
    have hdr : d r ≠ 0 := Finsupp.mem_support_iff.mp hr
    have hwd : wt d = n := hwt d hdF
    have hr_le : d r * (r + 1) ≤ n := by
      rw [← hwd]
      exact Finset.single_le_sum (f := fun i => d i * (i + 1)) (fun _ _ => Nat.zero_le _) hr
    have hdr_pos : 1 ≤ d r := Nat.one_le_iff_ne_zero.mpr hdr
    have hle : r + 1 ≤ n := le_trans (Nat.le_mul_of_pos_left _ hdr_pos) hr_le
    by_contra hge
    have hr_eq : r = n - 1 := by omega
    have hdr_eq : d (n - 1) = 1 := by
      rw [hr_eq, Nat.sub_add_cancel hn_pos] at hr_le
      rw [hr_eq] at hdr_pos
      nlinarith
    apply hd_ne
    ext i
    by_cases hi : i = n - 1
    · rw [hi, Finsupp.single_eq_same, hdr_eq]
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hi)]
      by_contra hdi0
      have hsub : {n - 1, i} ⊆ d.support := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finsupp.mem_support_iff.mpr (by omega)
        · exact Finsupp.mem_support_iff.mpr hdi0
      have hsum_ge := Finset.sum_le_sum_of_subset (f := fun j => d j * (j + 1)) hsub
      rw [Finset.sum_pair (Ne.symm hi), hdr_eq, one_mul, Nat.sub_add_cancel hn_pos] at hsum_ge
      have hdi_pos : 0 < d i * (i + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hdi0) (Nat.succ_pos i)
      have : wt d = ∑ j ∈ d.support, d j * (j + 1) := rfl
      omega
  -- Step 3: compute c = (-1)^((l - 1) * m) using AdjoinRoot (cyclotomic n ℚ)
  have hc_eq : c = (-1 : ℤ) ^ ((l - 1) * m) := by
    let Φ := Polynomial.cyclotomic n ℚ
    have : Fact (Irreducible Φ) := ⟨Polynomial.cyclotomic.irreducible_rat hn_pos⟩
    let K := AdjoinRoot Φ
    let ζ : K := AdjoinRoot.root Φ
    have hζ : IsPrimitiveRoot ζ n := by
      have : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr hn_pos.ne'⟩
      rw [← Polynomial.isRoot_cyclotomic_iff (n := n) (R := K)]
      have hmap : Polynomial.cyclotomic n K = Polynomial.map (algebraMap ℚ K) Φ :=
        (Polynomial.map_cyclotomic n (algebraMap ℚ K)).symm
      rw [Polynomial.IsRoot, hmap, Polynomial.eval_map]
      exact AdjoinRoot.eval₂_root Φ
    let s : Multiset K := (Finset.range n).val.map fun k => ζ ^ k
    have hs_card : s.card = n := by simp only [s, Multiset.card_map, Finset.card_val, Finset.card_range]
    have hs_prod : (s.map fun t => Polynomial.X - Polynomial.C t).prod = Polynomial.X ^ n - 1 := by
      have h := nthRootsFinset_eq_image_range hn_pos hζ
      simpa only [s, Multiset.map_map, Function.comp_apply, Finset.prod_eq_multiset_prod] using h
    have hs_esymm (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < n) : s.esymm r = 0 := by
      have hc := Multiset.prod_X_sub_C_coeff s (k := n - r) (by rw [hs_card]; omega)
      rw [hs_prod, hs_card, Nat.sub_sub_self (le_of_lt hr2), Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero] at hc
      have hu : IsUnit ((-1 : K) ^ r) := isUnit_one.neg.pow r
      exact hu.mul_right_eq_zero.mp hc.symm
    have hs_esymm_top : s.esymm n = (-1 : K) ^ (n - 1) := by
      have hc := Multiset.prod_X_sub_C_coeff s (k := 0) (Nat.zero_le _)
      rw [hs_prod, hs_card, Nat.sub_zero, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hn_pos.ne'),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_sub] at hc
      have hmul := congrArg ((-1 : K) ^ (n - 1) * ·) hc.symm
      have hpow : (-1 : K) ^ (n - 1) * (-1 : K) ^ n = -1 := by
        rw [← pow_add]
        have : n - 1 + n = 2 * (n - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [← mul_assoc, hpow, neg_one_mul, mul_neg_one] at hmul
      exact neg_inj.mp hmul
    have hQ_eval : aeval (fun r => s.esymm (r + 1)) Q = 0 := by
      rw [Q.as_sum, map_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdF : d ∈ F.support := (hQ_supp d hd).1
      have hd_ne0 : d ≠ 0 := by
        intro h0
        have := hwt d hdF
        rw [h0] at this
        simp only [wt, Finsupp.sum_zero_index] at this
        omega
      obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hd_ne0
      have hr_lt : r + 1 < n := hQ_vars d hd r hr
      rw [aeval_monomial, Finsupp.prod]
      have hprod0 : ∏ i ∈ d.support, s.esymm (i + 1) ^ d i = 0 := by
        refine Finset.prod_eq_zero hr ?_
        rw [hs_esymm (r + 1) (Nat.succ_pos r) hr_lt, zero_pow (Finsupp.mem_support_iff.mp hr)]
      rw [hprod0, mul_zero]
    have hF_eval : aeval (fun r => s.esymm (r + 1)) F = (c : K) * (-1 : K) ^ (n - 1) := by
      have hdecomp : F = C c * X (n - 1) + Q := by simp only [Q, add_sub_cancel]
      rw [hdecomp, map_add, hQ_eval, add_zero, map_mul, aeval_C, aeval_X,
        Nat.sub_add_cancel hn_pos, hs_esymm_top, eq_intCast]
    have hpow_prod : ((s.map (· ^ l)).map fun t => Polynomial.X - Polynomial.C t).prod =
        (Polynomial.X ^ m - 1) ^ l := by
      have hζp : IsPrimitiveRoot (ζ ^ l) m := by
        have := hζ.pow_of_dvd hl.ne_zero (dvd_mul_right l m)
        rwa [Nat.mul_div_cancel_left m hl.pos] at this
      have hprod_m := nthRootsFinset_eq_image_range hm hζp
      have hsplit : (Finset.range n).prod (fun k => Polynomial.X - Polynomial.C ((ζ ^ k) ^ l)) =
          (∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C ((ζ ^ l) ^ r))) ^ l := by
        have hbij : (Finset.range n).prod (fun k => Polynomial.X - Polynomial.C ((ζ ^ k) ^ l)) =
            ∏ q ∈ Finset.range l, ∏ r ∈ Finset.range m,
              (Polynomial.X - Polynomial.C ((ζ ^ (q * m + r)) ^ l)) := by
          rw [← Finset.prod_product']
          refine Finset.prod_bij (fun k _ => (k / m, k % m)) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_range] at hk
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
              Finset.mem_range.mpr (Nat.mod_lt k hm)⟩
          · intro a _ b _ hab
            have h1 : a / m = b / m := congrArg Prod.fst hab
            have h2 : a % m = b % m := congrArg Prod.snd hab
            calc a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
              _ = m * (b / m) + b % m := by rw [h1, h2]
              _ = b := Nat.div_add_mod b m
          · intro ⟨q, r⟩ hqr
            obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqr
            rw [Finset.mem_range] at hq hr
            dsimp only at hq hr
            refine ⟨q * m + r, Finset.mem_range.mpr ?_, ?_⟩
            · have : q + 1 ≤ l := hq
              have : n = l * m := rfl
              nlinarith
            · ext
              · dsimp only
                rw [mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
              · dsimp only
                rw [mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          · intro k _
            congr 3
            rw [mul_comm (k / m) m, Nat.div_add_mod k m]
        rw [hbij]
        have hinner (q : ℕ) : ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C ((ζ ^ (q * m + r)) ^ l)) =
            ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C ((ζ ^ l) ^ r)) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          congr 2
          have hpow1 : (ζ ^ (q * m + r)) ^ l = (ζ ^ n) ^ q * (ζ ^ l) ^ r := by
            rw [← pow_mul, add_mul, pow_add, ← pow_mul, ← pow_mul]
            congr 1
            · congr 1; dsimp only [n]; ring
            · congr 1; ring
          rw [hpow1, hζ.pow_eq_one, one_pow, one_mul]
        simp only [hinner, Finset.prod_const, Finset.card_range]
      rw [← hprod_m, ← hsplit]
      simp only [s, Multiset.map_map, Function.comp_apply, Finset.prod_eq_multiset_prod]
    have hsp_esymm : (s.map (· ^ l)).esymm m = (-1 : K) ^ (m - 1) * (l : K) := by
      have hcard' : (s.map (· ^ l)).card = n := by rw [Multiset.card_map, hs_card]
      have hnm : n - m = (l - 1) * m := by
        have := hl.one_lt
        rw [Nat.sub_mul, one_mul]
      have hc := Multiset.prod_X_sub_C_coeff (s.map (· ^ l)) (k := n - m) (by rw [hcard']; omega)
      rw [hpow_prod, hcard', Nat.sub_sub_self (Nat.le_mul_of_pos_left m hl.pos), hnm] at hc
      have hbinom : ((Polynomial.X ^ m - 1 : Polynomial K) ^ l).coeff ((l - 1) * m) = -(l : K) := by
        have hsum_coeff (s : Finset ℕ) (g : ℕ → Polynomial K) (k : ℕ) :
            (∑ x ∈ s, g x).coeff k = ∑ x ∈ s, (g x).coeff k :=
          map_sum (Polynomial.lcoeff K k) g s
        rw [sub_eq_add_neg, add_pow, hsum_coeff]
        have hp1 : l - 1 ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by have := hl.pos; omega)
        rw [Finset.sum_eq_single (l - 1)]
        · rw [Nat.sub_sub_self hl.pos, pow_one, ← pow_mul, mul_comm m (l - 1),
            Nat.choose_symm_of_eq_add (Nat.sub_add_cancel hl.pos).symm, Nat.choose_one_right,
            mul_neg_one, neg_mul, Polynomial.coeff_neg]
          have hterm : (Polynomial.X ^ ((l - 1) * m) * (l : Polynomial K)) =
              Polynomial.C (l : K) * Polynomial.X ^ ((l - 1) * m) := by
            rw [map_natCast]; ring
          rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h => absurd rfl h]
        · intro j _ hjp
          rw [← pow_mul, mul_comm m j]
          have hne : j * m ≠ (l - 1) * m := fun heq => hjp (Nat.eq_of_mul_eq_mul_right hm heq)
          have hterm : (Polynomial.X ^ (j * m) * (-1 : Polynomial K) ^ (l - j) * (l.choose j : Polynomial K)) =
              Polynomial.C (((-1 : K) ^ (l - j)) * (l.choose j : K)) * Polynomial.X ^ (j * m) := by
            rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
          rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm hne]
        · intro hnot
          exact absurd hp1 hnot
      rw [hbinom] at hc
      have hmul := congrArg ((-1 : K) ^ (m - 1) * ·) hc.symm
      have hpow : (-1 : K) ^ (m - 1) * (-1 : K) ^ m = -1 := by
        rw [← pow_add]
        have : m - 1 + m = 2 * (m - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [← mul_assoc, hpow, neg_one_mul, mul_neg] at hmul
      exact neg_inj.mp hmul
    have hboth := congrArg (aeval (fun r => s.esymm (r + 1))) hpF
    have hmltn : m < n := by
      have hp2 := hl.one_lt
      have : n = l * m := rfl
      nlinarith
    rw [map_mul, map_natCast, hF_eval, map_sub, map_pow, aeval_X, Nat.sub_add_cancel hm,
      hs_esymm m hm hmltn, zero_pow hl.ne_zero, sub_zero, comp_aeval_apply] at hboth
    have hiter : (fun i => (aeval (fun r => s.esymm (r + 1))) (lambdaIterationPoly (i + 1) m)) =
        fun i => ((s.powersetCard m).map Multiset.prod).esymm (i + 1) := by
      funext i; exact aeval_lambdaIterationPoly (i + 1) m s
    rw [hiter, aeval_lambdaAdamsPoly_any hl.ne_zero, esymm_pow_eq_sum_powersetCard,
      hsp_esymm] at hboth
    have hpK : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have hcancel : (c : K) * (-1 : K) ^ (n - 1) = (-1 : K) ^ (m - 1) := by
      apply mul_left_cancel₀ hpK
      rw [hboth, mul_comm]
    have hcK : (c : K) = (((-1 : ℤ) ^ ((l - 1) * m) : ℤ) : K) := by
      have hmul := congrArg (· * (-1 : K) ^ (n - 1)) hcancel
      rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, ← pow_add] at hmul
      rw [hmul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hpar : (m - 1) + (n - 1) = (l - 1) * m + 2 * (m - 1) := by
        have := hl.one_lt
        have : n = (l - 1) * m + m := by rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hl.pos)]
        omega
      rw [hpar, pow_add, pow_mul (-1 : K) 2 (m - 1), neg_one_sq, one_pow, mul_one]
    exact Int.cast_injective hcK
  exact ⟨Q, hQ_vars, by simp only [F, Q, n, hc_eq]; ring⟩

private theorem canonicalDelta_lambda_eq_universal {T : Type*} [CommRing T]
    (Λ : PreLambdaStructure T) (hΛ : Λ.IsSpecial) (p : Nat.Primes) (m : ℕ) (hm : 0 < m)
    (Q : MvPolynomial ℕ ℤ)
    (hQ_eq : aeval (fun i => lambdaIterationPoly (i + 1) m)
        (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose =
      C ((-1 : ℤ) ^ ((p.val - 1) * m)) * X (p.val * m - 1) + Q) (y : T) :
    canonicalDelta Λ p (Λ.lambda m y) =
      (-1 : T) ^ ((p.val - 1) * m) * Λ.lambda (p.val * m) y +
        aeval (fun r => Λ.lambda (r + 1) y) Q := by
  unfold canonicalDelta
  have hcomp := comp_aeval_apply (R := ℤ) (fun i => lambdaIterationPoly (i + 1) m)
    (aeval (fun r => Λ.lambda (r + 1) y))
    (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose
  have harg : (fun i => Λ.lambda (i + 1) (Λ.lambda m y)) =
      fun i => (aeval (fun r => Λ.lambda (r + 1) y)) (lambdaIterationPoly (i + 1) m) := by
    funext i
    exact hΛ.lambda_lambda (i + 1) m y
  have hpm_pos : 1 ≤ p.val * m := Nat.mul_pos p.property.pos hm
  rw [harg, ← hcomp, hQ_eq, map_add, map_mul, aeval_C, aeval_X, Nat.sub_add_cancel hpm_pos]
  simp only [eq_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem preLambdaHom_of_map_canonicalDelta {R S : Type*} [CommRing R] [CommRing S]
    (ΛR : PreLambdaStructure R) (hR : ΛR.IsSpecial)
    (ΛS : PreLambdaStructure S) (hS : ΛS.IsSpecial)
    (f : R →+* S)
    (hf : ∀ (p : Nat.Primes) (x : R),
      f (canonicalDelta ΛR p x) = canonicalDelta ΛS p (f x)) :
    ∀ (n : ℕ) (x : R), f (ΛR.lambda n x) = ΛS.lambda n (f x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x
    rcases n with _ | _ | k
    · rw [ΛR.lambda_zero, ΛS.lambda_zero, map_one]
    · rw [Nat.zero_add, ΛR.lambda_one, ΛS.lambda_one]
    · let p : Nat.Primes := ⟨(k + 2).minFac, Nat.minFac_prime (by omega)⟩
      have hpdvd : p.val ∣ k + 2 := Nat.minFac_dvd (k + 2)
      let m : ℕ := (k + 2) / p.val
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) p.property.pos
      have hpm : p.val * m = k + 2 := Nat.mul_div_cancel' hpdvd
      have hm_lt : m < k + 2 := Nat.div_lt_self (by omega) p.property.one_lt
      obtain ⟨Q, hQ_vars, hQ_eq⟩ := delta_iter_universal_poly p.val p.property m hm_pos
      have hR_eq := congrArg f (canonicalDelta_lambda_eq_universal ΛR hR p m hm_pos Q hQ_eq x)
      have hS_eq := canonicalDelta_lambda_eq_universal ΛS hS p m hm_pos Q hQ_eq (f x)
      rw [hf p (ΛR.lambda m x), ih m hm_lt x, hS_eq] at hR_eq
      rw [map_add, map_mul, map_pow, map_neg, map_one] at hR_eq
      have hQ_f : f (aeval (fun r => ΛR.lambda (r + 1) x) Q) =
          aeval (fun r => ΛS.lambda (r + 1) (f x)) Q := by
        rw [Q.as_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [aeval_monomial, aeval_monomial, map_mul, eq_intCast, eq_intCast, map_intCast,
          Finsupp.prod, Finsupp.prod, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [map_pow, ih (r + 1) (hpm ▸ hQ_vars d hd r hr) x]
      rw [hQ_f, hpm] at hR_eq
      have hmul := add_right_cancel hR_eq.symm
      have hu : IsUnit ((-1 : S) ^ ((p.val - 1) * m)) := isUnit_one.neg.pow _
      exact hu.mul_left_cancel hmul

end LambdaHelpers

section GeneralHelpers

open CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

private theorem isAddTorsionFree_of_normalization {A : Type*} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) : IsAddTorsionFree A := by
  refine ⟨fun {n} hn {a b} _ hab => ?_⟩
  have hsub : n • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
  suffices h0 : a - b = 0 from sub_eq_zero.mp h0
  let x := a - b
  have hx : n • x = 0 := hsub
  rcases N.principal with hbot | ⟨h, hh, hspan⟩
  · have hmk : n • Ideal.Quotient.mk G.I x = 0 := by
      rw [← map_nsmul, hx, map_zero]
    have hmk0 : Ideal.Quotient.mk G.I x = 0 :=
      N.torsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
        (by simpa only [smul_zero] using hmk)
    have hmem : x ∈ G.I := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rw [hbot] at hmem
    exact hmem
  · have hpow : ∀ k : ℕ, x ∈ G.I ^ k := by
      intro k
      induction k with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ k ih =>
        rw [hspan, Ideal.span_singleton_pow] at ih
        rw [hspan, Ideal.span_singleton_pow]
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ih
        have hmul : h ^ k * (n • y) = h ^ k * 0 := by
          rw [mul_zero, nsmul_eq_mul, ← mul_assoc, mul_comm (h ^ k) (n : A), mul_assoc, ← hy,
            ← nsmul_eq_mul, hx]
        have hy0 : n • y = 0 := (hh.pow k) hmul
        have hmk : n • Ideal.Quotient.mk G.I y = 0 := by rw [← map_nsmul, hy0, map_zero]
        have hmk0 : Ideal.Quotient.mk G.I y = 0 :=
          N.torsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
            (by simpa only [smul_zero] using hmk)
        have hymem : y ∈ Ideal.span {h} := hspan ▸ Ideal.Quotient.eq_zero_iff_mem.mp hmk0
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hymem
        refine Ideal.mem_span_singleton.mpr ⟨z, ?_⟩
        rw [hy, hz, pow_succ, mul_assoc]
    exact N.complete.toIsHausdorff.haus' x fun k => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact hpow k

private theorem mem_nonZeroDivisors_natCast_of_isAddTorsionFree {R : Type*} [CommRing R]
    [IsAddTorsionFree R] {n : ℕ} (hn : n ≠ 0) : (n : R) ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    (by simpa only [nsmul_eq_mul, smul_zero] using hx)

private theorem isRegular_natCast_of_isAddTorsionFree {R : Type*} [CommRing R]
    [IsAddTorsionFree R] {n : ℕ} (hn : n ≠ 0) : IsRegular (n : R) :=
  isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_natCast_of_isAddTorsionFree hn)

private theorem isAddTorsionFree_of_flat {A R : Type*} [CommRing A] [CommRing R]
    [IsAddTorsionFree A] {f : A →+* R} (hf : f.Flat) : IsAddTorsionFree R := by
  refine ⟨fun {n} hn {a b} _ hab => ?_⟩
  have hmem : (n : R) ∈ nonZeroDivisors R := by
    have := hf.map_mem_nonZeroDivisors (mem_nonZeroDivisors_natCast_of_isAddTorsionFree (R := A) hn)
    rwa [map_natCast] at this
  have hsub : (n : R) * (a - b) = 0 := by
    rw [← nsmul_eq_mul, smul_sub, hab, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hmem) (a - b) hsub)

private theorem isUnit_one_add_of_isAdicComplete {A : Type*} [CommRing A] {I : Ideal A}
    (hI : IsAdicComplete I A) {y : A} (hy : y ∈ I) : IsUnit (1 + y) := by
  let s : ℕ → A := fun n => ∑ j ∈ Finset.range n, (-y) ^ j
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → s m ≡ s n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hdiff : s n - s m = ∑ j ∈ Finset.Ico m n, (-y) ^ j := by
      simp only [s]
      rw [← Finset.sum_range_add_sum_Ico (fun j => (-y) ^ j) hmn, add_sub_cancel_left]
    have hneg : s m - s n = -(s n - s m) := by ring
    rw [hneg, hdiff]
    refine neg_mem (Submodule.sum_mem _ fun j hj => ?_)
    have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
    exact Ideal.pow_le_pow_right hmj (Ideal.pow_mem_pow (neg_mem hy) j)
  obtain ⟨u, hu⟩ := hI.toIsPrecomplete.prec' s hcauchy
  have hmul : (1 + y) * u = 1 := by
    suffices h0 : (1 + y) * u - 1 = 0 from sub_eq_zero.mp h0
    apply hI.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hgeom : (1 + y) * s n = 1 - (-y) ^ n := by
      have h1 := geom_sum_mul (-y) n
      have h3 : (1 + y) * s n = -((s n) * (-y - 1)) := by ring
      rw [h3, h1]; ring
    have hdiff : (1 + y) * u - 1 = (1 + y) * (u - s n) - (-y) ^ n := by
      calc (1 + y) * u - 1 = (1 + y) * (u - s n) + ((1 + y) * s n - 1) := by ring
        _ = (1 + y) * (u - s n) - (-y) ^ n := by rw [hgeom]; ring
    rw [hdiff]
    have hun : u - s n ∈ I ^ n := by
      have h := SModEq.sub_mem.mp (hu n).symm
      rwa [smul_eq_mul, Ideal.mul_top] at h
    exact sub_mem (Ideal.mul_mem_left _ _ hun) (Ideal.pow_mem_pow (neg_mem hy) n)
  exact isUnit_iff_exists_inv.mpr ⟨u, hmul⟩

private theorem exists_coprime_prime_of_mod_sup_I {A : Type*} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (ℓ : Nat.Primes) {a : A}
    (ha : IsUnit (Ideal.Quotient.mk (Ideal.span {(ℓ.val : A)} ⊔ G.I) a)) :
    (∃ u v : A, u * a + (ℓ.val : A) * v = 1) ∧
    (∃ u v : A, u * G.phi ℓ a + (ℓ.val : A) * v = 1) := by
  obtain ⟨⟨u0, v0, huv, _⟩, hu0⟩ := ha
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v0
  have hmul : Ideal.Quotient.mk (Ideal.span {(ℓ.val : A)} ⊔ G.I) (b * a - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ← hu0, mul_comm, huv, sub_self]
  have hmem : b * a - 1 ∈ Ideal.span {(ℓ.val : A)} ⊔ G.I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hmul
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
  have h1y : b * a - (ℓ.val : A) * c = 1 + y := by
    linear_combination -hxy + hc
  obtain ⟨w, hw⟩ := isUnit_one_add_of_isAdicComplete N.complete hy
  have h1 : (w.inv * b) * a + (ℓ.val : A) * (-(w.inv * c)) = 1 := by
    calc (w.inv * b) * a + (ℓ.val : A) * (-(w.inv * c))
        = w.inv * (b * a - (ℓ.val : A) * c) := by ring
      _ = w.inv * (1 + y) := by rw [h1y]
      _ = w.inv * w.val := by rw [hw]
      _ = 1 := w.inv_val
  refine ⟨⟨w.inv * b, -(w.inv * c), h1⟩, ?_⟩
  let J : Ideal A := Ideal.span {(ℓ.val : A)}
  have hu_a : IsUnit (Ideal.Quotient.mk J a) := by
    refine isUnit_iff_exists_inv'.mpr ⟨Ideal.Quotient.mk J (w.inv * b), ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    have : w.inv * b * a - 1 = (ℓ.val : A) * (w.inv * c) := by linear_combination h1
    rw [this]
    exact Ideal.mem_span_singleton.mpr ⟨w.inv * c, rfl⟩
  have hphi_mk : Ideal.Quotient.mk J (G.phi ℓ a) = (Ideal.Quotient.mk J a) ^ ℓ.val := by
    rw [GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special ℓ a,
      map_add, map_pow, map_mul]
    have hℓ0 : Ideal.Quotient.mk J (ℓ.val : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hℓ0, zero_mul, add_zero]
  have hu_phi : IsUnit (Ideal.Quotient.mk J (G.phi ℓ a)) := by
    rw [hphi_mk]
    exact hu_a.pow ℓ.val
  obtain ⟨⟨u1, v1, huv1, _⟩, hu1⟩ := hu_phi
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v1
  have hsub : u * G.phi ℓ a - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu1, mul_comm, huv1, sub_self]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hsub
  exact ⟨u, -v, by linear_combination hv⟩

private theorem dvd_addCorrection_right {R : Type*} [CommRing R] {l : ℕ} (y z : R) :
    z ∣ DeltaRing.addCorrection l y z := by
  rw [DeltaRing.addCorrection_def]
  refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
  have hi2 : i < l := (Finset.mem_Ioo.mp hi).2
  have hpos : 1 ≤ l - i := by omega
  have hpow : z ∣ z ^ (l - i) := dvd_pow_self z (by omega)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _

private theorem delta_continuous_pow {R : Type*} [CommRing R] {l : ℕ} [hp : Fact l.Prime]
    (δ : DeltaRing l R) {hR : R} (hh : hR ∣ δ.delta hR) :
    (∀ b : ℕ, 1 ≤ b → hR ^ b ∣ δ.delta (hR ^ b)) ∧
    (∀ b : ℕ, 1 ≤ b → ∀ y w : R, hR ^ b ∣ δ.delta (y + hR ^ b * w) - δ.delta y) := by
  have hpow : ∀ b : ℕ, 1 ≤ b → hR ^ b ∣ δ.delta (hR ^ b) := by
    intro b hb
    induction b with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa only [Nat.zero_add, pow_one] using hh
      | succ m =>
        have hk : 1 ≤ m + 1 := Nat.succ_pos m
        have ihk := ih hk
        rw [pow_succ, δ.delta_mul]
        have h1 : hR ^ (m + 1 + 1) ∣ (hR ^ (m + 1)) ^ l * δ.delta hR := by
          obtain ⟨c, hc⟩ := hh
          rw [hc, ← pow_mul]
          have hle : m + 1 + 1 ≤ (m + 1) * l + 1 := by
            have := hp.out.two_le; nlinarith
          have : (hR ^ ((m + 1) * l)) * (hR * c) = hR ^ ((m + 1) * l + 1) * c := by
            rw [pow_succ]; ring
          rw [this]
          exact dvd_mul_of_dvd_left (pow_dvd_pow hR hle) c
        have h2 : hR ^ (m + 1 + 1) ∣ hR ^ l * δ.delta (hR ^ (m + 1)) := by
          obtain ⟨c, hc⟩ := ihk
          rw [hc]
          have hle : m + 1 + 1 ≤ l + (m + 1) := by have := hp.out.two_le; omega
          have : hR ^ l * (hR ^ (m + 1) * c) = hR ^ (l + (m + 1)) * c := by
            rw [pow_add]; ring
          rw [this]
          exact dvd_mul_of_dvd_left (pow_dvd_pow hR hle) c
        have h3 : hR ^ (m + 1 + 1) ∣ (l : R) * δ.delta (hR ^ (m + 1)) * δ.delta hR := by
          obtain ⟨c1, hc1⟩ := ihk
          obtain ⟨c2, hc2⟩ := hh
          rw [hc1, hc2]
          exact ⟨(l : R) * c1 * c2, by rw [pow_succ]; ring⟩
        rw [← pow_succ]
        exact dvd_add (dvd_add h1 h2) h3
  refine ⟨hpow, fun b hb y w => ?_⟩
  rw [δ.delta_add, add_assoc, add_sub_cancel_left]
  have hmul : hR ^ b ∣ δ.delta (hR ^ b * w) := by
    rw [δ.delta_mul]
    have h1 : hR ^ b ∣ (hR ^ b) ^ l * δ.delta w :=
      dvd_mul_of_dvd_left (dvd_pow_self _ hp.out.ne_zero) _
    have h2 : hR ^ b ∣ w ^ l * δ.delta (hR ^ b) :=
      dvd_mul_of_dvd_right (hpow b hb) _
    have h3 : hR ^ b ∣ (l : R) * δ.delta (hR ^ b) * δ.delta w :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpow b hb) _) _
    exact dvd_add (dvd_add h1 h2) h3
  have hcorr : hR ^ b ∣ DeltaRing.addCorrection l y (hR ^ b * w) :=
    dvd_trans (dvd_mul_right (hR ^ b) w) (dvd_addCorrection_right y (hR ^ b * w))
  exact dvd_add hmul hcorr

private theorem invertible_span_singleton_of_mem_nonZeroDivisors {R : Type*} [CommRing R]
    {r : R} (hr : r ∈ nonZeroDivisors R) : Module.Invertible R (Ideal.span {r}) := by
  let f : R →ₗ[R] Ideal.span {r} :=
    { toFun := fun x => ⟨x * r, Ideal.mem_span_singleton.mpr ⟨x, mul_comm x r⟩⟩
      map_add' := fun x y => Subtype.ext (by simp only [Submodule.coe_add, add_mul])
      map_smul' := fun c x => Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul, mul_assoc]) }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have heq : x * r = y * r := congrArg Subtype.val hxy
      have hsub : (x - y) * r = 0 := by rw [sub_mul, heq, sub_self]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hr) (x - y) hsub)
    · rintro ⟨z, hz⟩
      obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hz
      exact ⟨x, Subtype.ext (by change x * r = z; rw [hx, mul_comm])⟩
  exact Module.Invertible.congr (LinearEquiv.ofBijective f hbij)

private theorem isLocallyPrincipal_of_isPrincipal {R : Type*} [CommRing R] {K : Ideal R}
    (hK : K.IsPrincipal) : IsLocallyPrincipal K := by
  refine ⟨{1}, ?_, fun f hf => ?_⟩
  · simp only [Finset.coe_singleton, Ideal.span_singleton_one]
  · obtain ⟨r, hr⟩ := hK
    refine ⟨⟨algebraMap R (Localization.Away f) r, ?_⟩⟩
    rw [hr, Ideal.map_span, Set.image_singleton]

private theorem torsionBound_baseChange_of_flat {A E : Type*} [CommRing A] [CommRing E]
    {f : A →+* E} (hf : f.Flat) (J : Ideal A) (p : Nat.Primes) (c : ℕ)
    (hc : TorsionBound p c (A ⧸ J)) : TorsionBound p c (E ⧸ J.map f) := by
  let _ : Algebra A E := f.toAlgebra
  have : Module.Flat A E := hf
  -- Linear equivalence (A ⧸ J) ⊗[A] E ≃ₗ[A] E ⧸ J.map f
  let liftF : A ⧸ J →+* E ⧸ J.map f :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk (J.map f)).comp f) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f ha)
  let toQuot : (A ⧸ J) ⊗[A] E →ₗ[A] E ⧸ J.map f :=
    TensorProduct.lift
      { toFun := fun q =>
          { toFun := fun e => liftF q * Ideal.Quotient.mk (J.map f) e
            map_add' := fun e₁ e₂ => by rw [map_add, mul_add]
            map_smul' := fun a e => by
              simp only [RingHom.id_apply, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra]
              change liftF q * (Ideal.Quotient.mk (J.map f) (f a) * Ideal.Quotient.mk (J.map f) e) =
                Ideal.Quotient.mk (J.map f) (f a) * (liftF q * Ideal.Quotient.mk (J.map f) e)
              ring }
        map_add' := fun q₁ q₂ => by
          ext e
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul, LinearMap.add_apply]
        map_smul' := fun a q => by
          ext e
          simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
          change liftF (Ideal.Quotient.mk J a * q) * Ideal.Quotient.mk (J.map f) e =
            Ideal.Quotient.mk (J.map f) (f a) * (liftF q * Ideal.Quotient.mk (J.map f) e)
          rw [map_mul]
          have ha : liftF (Ideal.Quotient.mk J a) = Ideal.Quotient.mk (J.map f) (f a) :=
            Ideal.Quotient.lift_mk _ _ _
          rw [ha, mul_assoc] }
  let fromQuotAux : E →ₗ[A] (A ⧸ J) ⊗[A] E :=
    { toFun := fun e => (1 : A ⧸ J) ⊗ₜ[A] e
      map_add' := fun e₁ e₂ => TensorProduct.tmul_add _ _ _
      map_smul' := fun a e => by
        simp only [RingHom.id_apply, TensorProduct.tmul_smul] }
  have hker : ∀ x ∈ (J.map f).restrictScalars A, fromQuotAux x = 0 := by
    intro x hx
    change x ∈ Ideal.span (f '' (J : Set A)) at hx
    refine Submodule.span_induction (fun y hy => ?_) (map_zero _)
      (fun y z _ _ hy hz => by rw [map_add, hy, hz, add_zero])
      (fun e y _ hy => ?_) hx
    · obtain ⟨a, ha, rfl⟩ := hy
      change (1 : A ⧸ J) ⊗ₜ[A] (f a) = 0
      have hfa : f a = a • (1 : E) := by
        simp only [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]
      rw [hfa, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have ha0 : a • (1 : A ⧸ J) = 0 := by
        change Ideal.Quotient.mk J a * 1 = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact ha
      rw [ha0, TensorProduct.zero_tmul]
    · -- e • y = e * y; note fromQuotAux (e * y) = 1 ⊗ₜ (e * y)
      change (1 : A ⧸ J) ⊗ₜ[A] (e * y) = 0
      let mulE : E →ₗ[A] E := LinearMap.mulLeft A e
      have hmap := congrArg (LinearMap.lTensor (A ⧸ J) mulE) hy
      simpa only [fromQuotAux, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
        LinearMap.mulLeft_apply, map_zero, mulE] using hmap
  let fromQuot : E ⧸ J.map f →ₗ[A] (A ⧸ J) ⊗[A] E :=
    Submodule.liftQ ((J.map f).restrictScalars A) fromQuotAux (fun x hx => hker x hx)
  let eqv : (A ⧸ J) ⊗[A] E ≃ₗ[A] E ⧸ J.map f :=
    LinearEquiv.ofLinearMap toQuot fromQuot
      (LinearMap.ext fun q => Quotient.inductionOn q fun e => by
        change toQuot (fromQuot (Ideal.Quotient.mk (J.map f) e)) = Ideal.Quotient.mk (J.map f) e
        have hfr : fromQuot (Ideal.Quotient.mk (J.map f) e) = (1 : A ⧸ J) ⊗ₜ[A] e := rfl
        rw [hfr]
        change liftF (Ideal.Quotient.mk J 1) * Ideal.Quotient.mk (J.map f) e =
          Ideal.Quotient.mk (J.map f) e
        have h1 : liftF (Ideal.Quotient.mk J 1) = 1 := by
          simp only [liftF, map_one]
        rw [h1, one_mul])
      (TensorProduct.ext' fun q e => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        change fromQuot (toQuot (Ideal.Quotient.mk J a ⊗ₜ[A] e)) = Ideal.Quotient.mk J a ⊗ₜ[A] e
        have hto : toQuot (Ideal.Quotient.mk J a ⊗ₜ[A] e) =
            Ideal.Quotient.mk (J.map f) (f a * e) := by
          change liftF (Ideal.Quotient.mk J a) * Ideal.Quotient.mk (J.map f) e = _
          have ha : liftF (Ideal.Quotient.mk J a) = Ideal.Quotient.mk (J.map f) (f a) :=
            Ideal.Quotient.lift_mk _ _ _
          rw [ha, map_mul]
        rw [hto]
        change (1 : A ⧸ J) ⊗ₜ[A] (f a * e) = Ideal.Quotient.mk J a ⊗ₜ[A] e
        have hfa : f a * e = a • e := by
          simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        rw [hfa, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        change Ideal.Quotient.mk J a * 1 = Ideal.Quotient.mk J a
        rw [mul_one])
  intro x ⟨n, hn, hnx⟩
  let m : ℕ := max n c - c
  have hcm : c + m = max n c := by omega
  have hmcx : p.val ^ m • (p.val ^ c • x) = 0 := by
    rw [← mul_smul, ← pow_add, add_comm m c, hcm]
    have hle : n ≤ max n c := le_max_left n c
    rw [← Nat.add_sub_of_le hle, pow_add, mul_comm, mul_smul, hnx, smul_zero]
  let fc : (A ⧸ J) →ₗ[A] (A ⧸ J) := (p.val ^ c : ℕ) • LinearMap.id
  let gm : (A ⧸ J) →ₗ[A] (A ⧸ J) := (p.val ^ m : ℕ) • LinearMap.id
  have hgm_inj : Function.Injective (gm.comp (LinearMap.range fc).subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, ⟨z, rfl⟩⟩ hy
    apply Subtype.ext
    change p.val ^ c • z = 0
    have hzm : p.val ^ (m + c) • z = 0 := by
      rw [pow_add, mul_smul]
      exact hy
    by_cases hmc0 : m + c = 0
    · have : c = 0 := by omega
      rw [this, pow_zero, one_smul]
      rw [hmc0, pow_zero, one_smul] at hzm
      exact hzm
    · exact hc z ⟨m + c, Nat.pos_of_ne_zero hmc0, hzm⟩
  have hrt_inj : Function.Injective ((gm.comp (LinearMap.range fc).subtype).rTensor E) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hgm_inj
  let y : (A ⧸ J) ⊗[A] E := eqv.symm x
  have hfc_eq : ∀ t : (A ⧸ J) ⊗[A] E, fc.rTensor E t = p.val ^ c • t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q e =>
      simp only [LinearMap.rTensor_tmul, fc, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.smul_tmul']
    | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  have hgm_eq : ∀ t : (A ⧸ J) ⊗[A] E, gm.rTensor E t = p.val ^ m • t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q e =>
      simp only [LinearMap.rTensor_tmul, gm, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.smul_tmul']
    | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  let u : (LinearMap.range fc) ⊗[A] E := fc.rangeRestrict.rTensor E y
  have hu0 : (gm.comp (LinearMap.range fc).subtype).rTensor E u = 0 := by
    dsimp only [u]
    rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc,
      LinearMap.subtype_comp_rangeRestrict, LinearMap.rTensor_comp_apply, hgm_eq, hfc_eq]
    have : p.val ^ m • (p.val ^ c • eqv.symm x) = eqv.symm (p.val ^ m • (p.val ^ c • x)) := by
      simp only [map_nsmul]
    rw [this, hmcx, map_zero]
  have hu_eq : u = 0 := hrt_inj (by rw [hu0, map_zero])
  have hfcy : fc.rTensor E y = 0 := by
    have : fc.rTensor E y = (LinearMap.range fc).subtype.rTensor E u := by
      rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_rangeRestrict]
    rw [this, hu_eq, map_zero]
  rw [hfc_eq] at hfcy
  have hmap := congrArg eqv hfcy
  rw [map_nsmul, map_zero, eqv.apply_symm_apply] at hmap
  exact hmap

private theorem isDerivedCompleteModule_of_tauCeti.{u'} {R : Type u'} [CommRing R] (I : Ideal R)
    (M : Type u') [AddCommGroup M] [Module R M] (hDC : TauCeti.IsDerivedComplete I M) :
    IsDerivedCompleteModule I (ModuleCat.of R M) := by
  intro f hf
  let Mod := ModuleCat.of R M
  let S := DerivedCategory.singleFunctor (ModuleCat.{u'} R) 0
  let s0 := HomologicalComplex.single (ModuleCat.{u'} R) (ComplexShape.up ℤ) 0
  -- Step 1: oneSubSmulShift Mod f is an isomorphism in ModuleCat R
  have hiso_mod : IsIso (oneSubSmulShift Mod f) := by
    let e := ModuleCat.piIsoPi (fun _ : ℕ => Mod)
    have hbij : Function.Bijective (TauCeti.telescope M f) := hDC.bijective hf
    let eqv : (ℕ → M) ≃ₗ[R] (ℕ → M) := LinearEquiv.ofBijective (TauCeti.telescope M f) hbij
    have hcomm : e.inv ≫ oneSubSmulShift Mod f ≫ e.hom =
        ModuleCat.ofHom (TauCeti.telescope M f) := by
      ext x n
      have h1 : (e.inv ≫ oneSubSmulShift Mod f ≫ e.hom ≫
          ModuleCat.ofHom (LinearMap.proj n : (ℕ → M) →ₗ[R] M)) x =
          (ModuleCat.ofHom (TauCeti.telescope M f) ≫
          ModuleCat.ofHom (LinearMap.proj n : (ℕ → M) →ₗ[R] M)) x := by
        rw [ModuleCat.piIsoPi_hom_ker_subtype, oneSubSmulShift_π,
          Preadditive.comp_sub, Linear.comp_smul, ModuleCat.piIsoPi_inv_kernel_ι,
          ModuleCat.piIsoPi_inv_kernel_ι]
        simp only [ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          TauCeti.telescope_apply]
      exact h1
    have hiso_tel : IsIso (ModuleCat.ofHom (TauCeti.telescope M f)) := by
      refine ⟨⟨ModuleCat.ofHom eqv.symm.toLinearMap, ?_, ?_⟩⟩
      · ext x n; exact congrFun (eqv.symm_apply_apply x) n
      · ext x n; exact congrFun (eqv.apply_symm_apply x) n
    have : oneSubSmulShift Mod f = e.hom ≫ ModuleCat.ofHom (TauCeti.telescope M f) ≫ e.inv := by
      rw [← hcomm]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    rw [this]
    infer_instance
  -- Step 2: s0 preserves the ℕ-product of Mod
  let K : ℕ → CochainComplex (ModuleCat.{u'} R) ℤ := fun _ => s0.obj Mod
  let α : s0.obj (∏ᶜ fun _ : ℕ => Mod) ⟶ ∏ᶜ K :=
    Pi.lift fun n => s0.map (Pi.π (fun _ : ℕ => Mod) n)
  have hiso_α : IsIso α := by
    have : ∀ i : ℤ, IsIso (α.f i) := by
      intro i
      by_cases hi : i = 0
      · subst hi
        let ev0 := HomologicalComplex.eval (ModuleCat.{u'} R) (ComplexShape.up ℤ) 0
        have hlim : IsLimit (ev0.mapCone (limit.cone (Discrete.functor K))) :=
          isLimitOfPreserves ev0 (limit.isLimit _)
        let e1 : (s0.obj (∏ᶜ fun _ : ℕ => Mod)).X 0 ≅ (∏ᶜ fun _ : ℕ => Mod) :=
          HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (∏ᶜ fun _ : ℕ => Mod)
        let e2 : (∏ᶜ K).X 0 ≅ ∏ᶜ fun _ : ℕ => (s0.obj Mod).X 0 :=
          hlim.conePointUniqueUpToIso (limit.isLimit _)
        let e3 : (∏ᶜ fun _ : ℕ => (s0.obj Mod).X 0) ≅ ∏ᶜ fun _ : ℕ => Mod :=
          { hom := Limits.Pi.map fun _ => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Mod).hom
            inv := Limits.Pi.map fun _ => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Mod).inv
            hom_inv_id := Pi.hom_ext _ _ fun n => by
              rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π,
                Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
            inv_hom_id := Pi.hom_ext _ _ fun n => by
              rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π,
                Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
        have hcomp : α.f 0 ≫ e2.hom ≫ e3.hom = e1.hom := by
          apply Pi.hom_ext
          intro n
          rw [Category.assoc, Category.assoc]
          have he3 : e3.hom ≫ Pi.π (fun _ : ℕ => Mod) n =
              Pi.π (fun _ : ℕ => (s0.obj Mod).X 0) n ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Mod).hom := by
            dsimp only [e3]
            exact Limits.Pi.map_π _ n
          rw [he3]
          have he2 : e2.hom ≫ Pi.π (fun _ : ℕ => (s0.obj Mod).X 0) n = (Pi.π K n).f 0 :=
            hlim.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨n⟩
          rw [← Category.assoc e2.hom, he2, ← Category.assoc (α.f 0), ← HomologicalComplex.comp_f,
            Pi.lift_comp_π, HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
        have hα0 : α.f 0 = e1.hom ≫ e3.inv ≫ e2.inv := by
          rw [← hcomp]
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
        rw [hα0]
        infer_instance
      · have hz1 : IsZero ((s0.obj (∏ᶜ fun _ : ℕ => Mod)).X i) :=
          HomologicalComplex.isZero_single_obj_X _ 0 _ i hi
        have hz2 : IsZero ((∏ᶜ K).X i) := by
          let evi := HomologicalComplex.eval (ModuleCat.{u'} R) (ComplexShape.up ℤ) i
          have hlim : IsLimit (evi.mapCone (limit.cone (Discrete.functor K))) :=
            isLimitOfPreserves evi (limit.isLimit _)
          let ei : (∏ᶜ K).X i ≅ ∏ᶜ fun _ : ℕ => (s0.obj Mod).X i :=
            hlim.conePointUniqueUpToIso (limit.isLimit _)
          refine IsZero.of_iso ?_ ei
          have hid : 𝟙 (∏ᶜ fun _ : ℕ => (s0.obj Mod).X i) = 0 :=
            Pi.hom_ext _ _ fun n => (HomologicalComplex.isZero_single_obj_X _ 0 _ i hi).eq_of_tgt _ _
          exact ⟨fun X => ⟨⟨⟨0⟩, fun g => by rw [← Category.id_comp g, hid, Limits.zero_comp]; rfl⟩⟩,
            fun X => ⟨⟨⟨0⟩, fun g => by rw [← Category.comp_id g, hid, Limits.comp_zero]; rfl⟩⟩⟩
        exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩
    exact HomologicalComplex.Hom.isIso_of_components α
  -- Step 3: Q maps ∏ᶜ K to ∏ᶜ (S.obj Mod)
  let hlimD : IsLimit (Stacks.DerivedProducts.productFanInDerivedCategory K) :=
    (Stacks.DerivedProducts.isLimit_productFanInDerivedCategory K).some
  let β : DerivedCategory.Q.obj (∏ᶜ K) ≅ ∏ᶜ fun _ : ℕ => S.obj Mod :=
    hlimD.conePointUniqueUpToIso (limit.isLimit _)
  let γ : S.obj (∏ᶜ fun _ : ℕ => Mod) ≅ ∏ᶜ fun _ : ℕ => S.obj Mod :=
    (asIso (DerivedCategory.Q.map α)) ≪≫ β
  have hγ_π : ∀ n : ℕ, γ.hom ≫ Pi.π (fun _ : ℕ => S.obj Mod) n =
      S.map (Pi.π (fun _ : ℕ => Mod) n) := by
    intro n
    simp only [γ, Iso.trans_hom, asIso_hom, Category.assoc]
    have hβ : β.hom ≫ Pi.π (fun _ : ℕ => S.obj Mod) n = DerivedCategory.Q.map (Pi.π K n) :=
      hlimD.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨n⟩
    rw [hβ, ← Functor.map_comp, Pi.lift_comp_π]
    rfl
  have hsq : S.map (oneSubSmulShift Mod f) ≫ γ.hom = γ.hom ≫ oneSubSmulShift (S.obj Mod) f := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, hγ_π, ← Functor.map_comp, oneSubSmulShift_π,
      Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      hγ_π, hγ_π, Functor.map_sub, Functor.map_smul]
  have heq : oneSubSmulShift (S.obj Mod) f = γ.inv ≫ S.map (oneSubSmulShift Mod f) ≫ γ.hom := by
    rw [hsq, Iso.inv_hom_id_assoc]
  rw [isDerivedCompleteAt_iff_isIso, heq]
  infer_instance

end GeneralHelpers

universe u v w t
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
variable {P : Type v} [CommRing P] [Algebra A P] {L : LambdaAlgebra G P}
variable {R : Type w} [CommRing R] [Algebra A R] (U : AdamsPresentation L R)

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. The two additional conditions (ADIV 2.1.5)
on the presenting ideal and the Cartier divisors at distinct primes. -/
structure AdamsPresentation.GlobalCompatible : Prop where
  kernel_stable (ℓ : Nat.Primes) : U.K.map (L.special.adamsRingHom ℓ.property.ne_zero) ≤ U.K
  divisors (ℓ p : Nat.Primes) (hne : ℓ ≠ p) : (G.J p).map (G.phi ℓ) = G.J p

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. Global compatibility means kernel stability
and preservation of the extended Cartier ideals at distinct primes. -/
theorem AdamsPresentation.globalCompatible_iff : U.GlobalCompatible ↔
    (∀ ℓ : Nat.Primes, U.K.map (L.special.adamsRingHom ℓ.property.ne_zero) ≤ U.K) ∧
    ∀ ℓ p : Nat.Primes, ℓ ≠ p → (G.J p).map (G.phi ℓ) = G.J p :=
  ⟨fun h => ⟨h.kernel_stable, h.divisors⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

variable {B : Type t} [CommRing B] [Algebra A B]

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. The ideal N(B) is the intersection of all
Frobenius preimages of the extended Cartier ideals. -/
@[expose] def LambdaAlgebra.divisibilityIdeal (M : LambdaAlgebra G B) : Ideal B :=
  ⨅ p : Nat.Primes, ((G.J p).map (algebraMap A B)).comap (M.special.adamsRingHom p.property.ne_zero)

namespace AdamsPresentation
local notation "E" => N.envelope L U.K
local notation "ι" => algebraMap P E
local notation "cE" => RingHom.comp ι (algebraMap A P)

section EnvelopeHelpers

open CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
private local instance instFactPrimeSec2c (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem phi_d_eq_unit_mul_d (hc : U.GlobalCompatible) (ℓ p : Nat.Primes) (hne : ℓ ≠ p) :
    ∃ u : Aˣ, G.phi ℓ (N.d p) = u.val * N.d p := by
  have hspan : Ideal.span {G.phi ℓ (N.d p)} = Ideal.span {N.d p} := by
    rw [← Set.image_singleton, ← Ideal.map_span, N.generates p, hc.divisors ℓ p hne, ← N.generates p]
  have h1 : G.phi ℓ (N.d p) ∈ Ideal.span {N.d p} := hspan ▸ Ideal.mem_span_singleton_self _
  have h2 : N.d p ∈ Ideal.span {G.phi ℓ (N.d p)} := hspan.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h1
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h2
  have huv : N.d p * (u * v) = N.d p * 1 := by
    rw [mul_one, ← mul_assoc, ← hu, ← hv]
  have huv1 : u * v = 1 := N.denom_regular p 0 huv
  exact ⟨⟨u, v, huv1, mul_comm u v ▸ huv1⟩, by rw [hu, mul_comm]⟩

private theorem phi_denom_eq_unit_mul_denom (hc : U.GlobalCompatible) (ℓ p : Nat.Primes)
    (hne : ℓ ≠ p) (j : ℕ) :
    ∃ u : Aˣ, G.phi ℓ (N.denom p j) = u.val * N.denom p j := by
  obtain ⟨u0, hu0⟩ := phi_d_eq_unit_mul_d N U hc ℓ p hne
  have hcomm : ∀ x : A, G.phi ℓ (G.phi p x) = G.phi p (G.phi ℓ x) := fun x => by
    simp only [GlobalPrism.phi, G.special.coe_adamsRingHom, G.special.adams_adams, mul_comm]
  have hiter : ∀ (k : ℕ) (x : A), G.phi ℓ ((G.phi p)^[k] x) = (G.phi p)^[k] (G.phi ℓ x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', hcomm, ih, Function.iterate_succ_apply']
  have hmap_unit : ∀ (k : ℕ) (u : Aˣ), IsUnit ((G.phi p)^[k] u.val) := by
    intro k
    induction k with
    | zero => intro u; exact u.isUnit
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply']
      exact (ih u).map (G.phi p)
  have hmap_mul : ∀ (k : ℕ) (a b : A),
      (G.phi p)^[k] (a * b) = (G.phi p)^[k] a * (G.phi p)^[k] b := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_mul]
  obtain ⟨u, hu⟩ := hmap_unit j u0
  refine ⟨u, ?_⟩
  rw [Normalization.denom, hiter, hu0, hmap_mul, hu]

private theorem lambdaAlgebra_map_adams (ℓ : Nat.Primes) (a : A) :
    L.special.adamsRingHom ℓ.property.ne_zero (algebraMap A P a) = algebraMap A P (G.phi ℓ a) := by
  let φ : PreLambdaHom G.lambda L.lambda := ⟨algebraMap A P, fun n x => (L.map_lambda n x).symm⟩
  rw [GlobalPrism.phi, G.special.coe_adamsRingHom, L.special.coe_adamsRingHom]
  change L.lambda.adams ℓ.val (φ a) = φ (G.lambda.adams ℓ.val a)
  exact (φ.map_adams ℓ.val a).symm

private theorem isUnit_loc_adams_allDenoms (hc : U.GlobalCompatible) (ℓ : Nat.Primes)
    (s : N.allDenoms P) :
    IsUnit (algebraMap P (Localization (N.allDenoms P))
      (L.special.adamsRingHom ℓ.property.ne_zero s.val)) := by
  obtain ⟨a, ha, hs⟩ := s.property
  have hs' : algebraMap A P a = s.val := hs
  rw [← hs', lambdaAlgebra_map_adams]
  let f : A →+* Localization (N.allDenoms P) :=
    (algebraMap P (Localization (N.allDenoms P))).comp ((algebraMap A P).comp (G.phi ℓ))
  change a ∈ (IsUnit.submonoid (Localization (N.allDenoms P))).comap f.toMonoidHom
  have hle : N.denoms ≤ (IsUnit.submonoid (Localization (N.allDenoms P))).comap f.toMonoidHom := by
    rw [Normalization.denoms, sup_le_iff]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      show IsUnit (algebraMap P (Localization (N.allDenoms P)) (algebraMap A P (G.phi ℓ (z : A))))
      rw [map_intCast]
      exact IsLocalization.map_units (M := N.allDenoms P) (Localization (N.allDenoms P))
        ⟨algebraMap A P (z : A), ⟨(z : A), (le_sup_left : _ ≤ N.denoms) ⟨z, hz, rfl⟩, rfl⟩⟩
    · rw [Submonoid.closure_le]
      rintro _ ⟨⟨p, j⟩, rfl⟩
      show IsUnit (algebraMap P (Localization (N.allDenoms P)) (algebraMap A P (G.phi ℓ (N.denom p j))))
      by_cases h : ℓ = p
      · subst h
        have hden : G.phi ℓ (N.denom ℓ j) = N.denom ℓ (j + 1) := by
          rw [Normalization.denom, Normalization.denom, Function.iterate_succ_apply']
        rw [hden]
        exact IsLocalization.map_units (M := N.allDenoms P) (Localization (N.allDenoms P))
          ⟨algebraMap A P (N.denom ℓ (j + 1)),
            ⟨N.denom ℓ (j + 1), (le_sup_right : _ ≤ N.denoms) (Submonoid.subset_closure ⟨(ℓ, j + 1), rfl⟩), rfl⟩⟩
      · obtain ⟨u, hu⟩ := phi_denom_eq_unit_mul_denom N U hc ℓ p h j
        rw [hu, map_mul, map_mul]
        exact (u.isUnit.map ((algebraMap P _).comp (algebraMap A P))).mul
          (IsLocalization.map_units (M := N.allDenoms P) (Localization (N.allDenoms P))
            ⟨algebraMap A P (N.denom p j),
              ⟨N.denom p j, (le_sup_right : _ ≤ N.denoms) (Submonoid.subset_closure ⟨(p, j), rfl⟩), rfl⟩⟩)
  exact hle ha

private theorem isUnit_primeLoc_adams_primeDenoms (hc : U.GlobalCompatible) (ℓ p : Nat.Primes)
    (s : N.primeDenoms P p) :
    IsUnit (algebraMap P (Localization (N.primeDenoms P p))
      (L.special.adamsRingHom ℓ.property.ne_zero s.val)) := by
  let f : P →+* Localization (N.primeDenoms P p) :=
    (algebraMap P (Localization (N.primeDenoms P p))).comp (L.special.adamsRingHom ℓ.property.ne_zero)
  change s.val ∈ (IsUnit.submonoid (Localization (N.primeDenoms P p))).comap f.toMonoidHom
  have hle : N.primeDenoms P p ≤
      (IsUnit.submonoid (Localization (N.primeDenoms P p))).comap f.toMonoidHom := by
    refine sup_le ?_ ?_
    · rw [Submonoid.powers_le]
      show IsUnit (algebraMap P (Localization (N.primeDenoms P p))
        (L.special.adamsRingHom ℓ.property.ne_zero (p.val : P)))
      rw [map_natCast]
      exact IsLocalization.map_units (M := N.primeDenoms P p) (Localization (N.primeDenoms P p))
        ⟨(p.val : P),
          (le_sup_left : Submonoid.powers (p.val : P) ≤ N.primeDenoms P p) (Submonoid.mem_powers _)⟩
    · rw [Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      show IsUnit (algebraMap P (Localization (N.primeDenoms P p))
        (L.special.adamsRingHom ℓ.property.ne_zero (algebraMap A P (N.denom p j))))
      rw [lambdaAlgebra_map_adams]
      by_cases h : ℓ = p
      · subst h
        have hden : G.phi ℓ (N.denom ℓ j) = N.denom ℓ (j + 1) := by
          rw [Normalization.denom, Normalization.denom, Function.iterate_succ_apply']
        rw [hden]
        exact IsLocalization.map_units (M := N.primeDenoms P ℓ) (Localization (N.primeDenoms P ℓ))
          ⟨algebraMap A P (N.denom ℓ (j + 1)),
            (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P ℓ) (Submonoid.subset_closure ⟨j + 1, rfl⟩)⟩
      · obtain ⟨u, hu⟩ := phi_denom_eq_unit_mul_denom N U hc ℓ p h j
        rw [hu, map_mul, map_mul]
        exact (u.isUnit.map ((algebraMap P _).comp (algebraMap A P))).mul
          (IsLocalization.map_units (M := N.primeDenoms P p) (Localization (N.primeDenoms P p))
            ⟨algebraMap A P (N.denom p j),
              (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P p) (Submonoid.subset_closure ⟨j, rfl⟩)⟩)
  exact hle s.property

private def locAdams (hc : U.GlobalCompatible) (ℓ : Nat.Primes) :
    Localization (N.allDenoms P) →+* Localization (N.allDenoms P) :=
  IsLocalization.lift (g := (algebraMap P (Localization (N.allDenoms P))).comp
    (L.special.adamsRingHom ℓ.property.ne_zero)) (fun s => isUnit_loc_adams_allDenoms N U hc ℓ s)

private def primeLocAdams (hc : U.GlobalCompatible) (ℓ p : Nat.Primes) :
    Localization (N.primeDenoms P p) →+* Localization (N.primeDenoms P p) :=
  IsLocalization.lift (g := (algebraMap P (Localization (N.primeDenoms P p))).comp
    (L.special.adamsRingHom ℓ.property.ne_zero)) (fun s => isUnit_primeLoc_adams_primeDenoms N U hc ℓ p s)

private theorem locAdams_algebraMap (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (x : P) :
    locAdams N U hc ℓ (algebraMap P _ x) =
      algebraMap P _ (L.special.adamsRingHom ℓ.property.ne_zero x) :=
  IsLocalization.lift_eq (fun s => isUnit_loc_adams_allDenoms N U hc ℓ s) x

private theorem primeLocAdams_algebraMap (hc : U.GlobalCompatible) (ℓ p : Nat.Primes) (x : P) :
    primeLocAdams N U hc ℓ p (algebraMap P _ x) =
      algebraMap P _ (L.special.adamsRingHom ℓ.property.ne_zero x) :=
  IsLocalization.lift_eq (fun s => isUnit_primeLoc_adams_primeDenoms N U hc ℓ p s) x

private theorem locAdams_comm (hc : U.GlobalCompatible) (ℓ q : Nat.Primes)
    (z : Localization (N.allDenoms P)) :
    locAdams N U hc ℓ (locAdams N U hc q z) = locAdams N U hc q (locAdams N U hc ℓ z) := by
  have h : (locAdams N U hc ℓ).comp (locAdams N U hc q) =
      (locAdams N U hc q).comp (locAdams N U hc ℓ) := by
    apply IsLocalization.ringHom_ext (N.allDenoms P)
    ext x
    simp only [RingHom.comp_apply, locAdams_algebraMap, L.special.coe_adamsRingHom,
      L.special.adams_adams, mul_comm]
  exact RingHom.congr_fun h z

private theorem includeLocalization_primeLocAdams (hc : U.GlobalCompatible) (ℓ p : Nat.Primes)
    (z : Localization (N.primeDenoms P p)) :
    N.includeLocalization p (primeLocAdams N U hc ℓ p z) =
      locAdams N U hc ℓ (N.includeLocalization p z) := by
  have h : (N.includeLocalization p).comp (primeLocAdams N U hc ℓ p) =
      (locAdams N U hc ℓ).comp (N.includeLocalization p) := by
    apply IsLocalization.ringHom_ext (N.primeDenoms P p)
    ext x
    simp only [RingHom.comp_apply, primeLocAdams_algebraMap, Normalization.includeLocalization]
    rw [IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq (N.primeDenoms_le p),
      RingHom.id_apply, RingHom.id_apply, locAdams_algebraMap]
  exact RingHom.congr_fun h z

private theorem primeLocAdams_self_eq_frobenius (hc : U.GlobalCompatible) (p : Nat.Primes) :
    primeLocAdams N U hc p p =
      @DeltaRing.frobenius p.val (Localization (N.primeDenoms P p)) _ _ (N.localizedDelta L p) := by
  apply IsLocalization.ringHom_ext (N.primeDenoms P p)
  ext x
  simp only [RingHom.comp_apply, primeLocAdams_algebraMap, L.special.coe_adamsRingHom]
  rw [@DeltaRing.frobenius_apply p.val (Localization (N.primeDenoms P p)) _ _ (N.localizedDelta L p)]
  exact (N.existsUnique_localizedDelta L p).exists.choose_spec x

private theorem primeLocAdams_comm_delta (hc : U.GlobalCompatible) (ℓ p : Nat.Primes)
    (z : Localization (N.primeDenoms P p)) :
    primeLocAdams N U hc ℓ p ((N.localizedDelta L p).delta z) =
      (N.localizedDelta L p).delta (primeLocAdams N U hc ℓ p z) := by
  let frob : Localization (N.primeDenoms P p) →+* Localization (N.primeDenoms P p) :=
    @DeltaRing.frobenius p.val (Localization (N.primeDenoms P p)) _ _ (N.localizedDelta L p)
  have hfrob_apply (w : Localization (N.primeDenoms P p)) :
      frob w = w ^ p.val + (p.val : Localization (N.primeDenoms P p)) * (N.localizedDelta L p).delta w :=
    @DeltaRing.frobenius_apply p.val (Localization (N.primeDenoms P p)) _ _ (N.localizedDelta L p) w
  have hcomm_frob : (primeLocAdams N U hc ℓ p).comp frob =
      frob.comp (primeLocAdams N U hc ℓ p) := by
    have hself : frob = primeLocAdams N U hc p p := (primeLocAdams_self_eq_frobenius N U hc p).symm
    rw [hself]
    apply IsLocalization.ringHom_ext (N.primeDenoms P p)
    ext x
    simp only [RingHom.comp_apply, primeLocAdams_algebraMap, L.special.coe_adamsRingHom,
      L.special.adams_adams, mul_comm]
  have hp_unit : IsUnit (p.val : Localization (N.primeDenoms P p)) := by
    have := IsLocalization.map_units (M := N.primeDenoms P p) (Localization (N.primeDenoms P p))
      ⟨(p.val : P), (le_sup_left : Submonoid.powers (p.val : P) ≤ N.primeDenoms P p)
        (Submonoid.mem_powers _)⟩
    simpa only [map_natCast] using this
  apply hp_unit.mul_left_cancel
  have h1 : (p.val : Localization (N.primeDenoms P p)) *
      primeLocAdams N U hc ℓ p ((N.localizedDelta L p).delta z) =
      primeLocAdams N U hc ℓ p (frob z - z ^ p.val) := by
    rw [hfrob_apply, add_sub_cancel_left, map_mul, map_natCast]
  have h2 : (p.val : Localization (N.primeDenoms P p)) *
      (N.localizedDelta L p).delta (primeLocAdams N U hc ℓ p z) =
      frob (primeLocAdams N U hc ℓ p z) - (primeLocAdams N U hc ℓ p z) ^ p.val := by
    rw [hfrob_apply, add_sub_cancel_left]
  rw [h1, h2, map_sub, map_pow]
  exact congrArg (· - _) (RingHom.congr_fun hcomm_frob z)

private theorem delta_mem_primeFractions (p : Nat.Primes) {w : Localization (N.primeDenoms P p)}
    (hw : w ∈ N.primeFractions L U.K p) :
    (N.localizedDelta L p).delta w ∈ N.primeFractions L U.K p := by
  have hle : Algebra.adjoin P {(N.localizedDelta L p).delta w} ≤ N.primeFractions L U.K p := by
    dsimp only [Normalization.primeFractions]
    refine le_sInf fun C hC => ?_
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hC.2 w ((sInf_le hC : N.primeFractions L U.K p ≤ C) hw)
  exact hle (Algebra.subset_adjoin (Set.mem_singleton _))

private theorem fraction_mem_primeFractions (p : Nat.Primes) {x : P} (hx : x ∈ U.K) :
    N.fraction L p x ∈ N.primeFractions L U.K p := by
  have hle : Algebra.adjoin P {N.fraction L p x} ≤ N.primeFractions L U.K p := by
    dsimp only [Normalization.primeFractions]
    refine le_sInf fun C hC => ?_
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hC.1 x hx
  exact hle (Algebra.subset_adjoin (Set.mem_singleton _))

private theorem primeLocAdams_mem_primeFractions (hc : U.GlobalCompatible) (ℓ p : Nat.Primes)
    {z : Localization (N.primeDenoms P p)} (hz : z ∈ N.primeFractions L U.K p) :
    primeLocAdams N U hc ℓ p z ∈ N.primeFractions L U.K p := by
  let B : Subalgebra P (Localization (N.primeDenoms P p)) :=
    { carrier := {w | primeLocAdams N U hc ℓ p w ∈ N.primeFractions L U.K p}
      mul_mem' := fun {a b} ha hb => by
        change primeLocAdams N U hc ℓ p (a * b) ∈ N.primeFractions L U.K p
        rw [map_mul]; exact mul_mem ha hb
      one_mem' := by
        change primeLocAdams N U hc ℓ p 1 ∈ N.primeFractions L U.K p
        rw [map_one]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        change primeLocAdams N U hc ℓ p (a + b) ∈ N.primeFractions L U.K p
        rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        change primeLocAdams N U hc ℓ p 0 ∈ N.primeFractions L U.K p
        rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun x => by
        change primeLocAdams N U hc ℓ p (algebraMap P _ x) ∈ N.primeFractions L U.K p
        rw [primeLocAdams_algebraMap]
        exact Subalgebra.algebraMap_mem _ _ }
  have hle : N.primeFractions L U.K p ≤ B := by
    refine sInf_le ⟨fun x hx => ?_, fun w hw => ?_⟩
    · change primeLocAdams N U hc ℓ p (N.fraction L p x) ∈ N.primeFractions L U.K p
      have hfrac_mem : N.fraction L p x ∈ N.primeFractions L U.K p :=
        fraction_mem_primeFractions N U p hx
      by_cases h : ℓ = p
      · subst h
        rw [primeLocAdams_self_eq_frobenius,
          @DeltaRing.frobenius_apply ℓ.val (Localization (N.primeDenoms P ℓ)) _ _ (N.localizedDelta L ℓ)]
        have hdelta : (N.localizedDelta L ℓ).delta (N.fraction L ℓ x) ∈ N.primeFractions L U.K ℓ :=
          delta_mem_primeFractions N U ℓ hfrac_mem
        exact add_mem (pow_mem hfrac_mem _) (mul_mem (natCast_mem _ _) hdelta)
      · obtain ⟨u, hu⟩ := phi_d_eq_unit_mul_d N U hc ℓ p h
        have hx' : L.special.adamsRingHom ℓ.property.ne_zero x ∈ U.K :=
          hc.kernel_stable ℓ (Ideal.mem_map_of_mem _ hx)
        have hfrac_x' : N.fraction L p (L.special.adamsRingHom ℓ.property.ne_zero x) ∈
            N.primeFractions L U.K p :=
          fraction_mem_primeFractions N U p hx'
        have heq : primeLocAdams N U hc ℓ p (N.fraction L p x) =
            algebraMap P _ (algebraMap A P u.inv) *
              N.fraction L p (L.special.adamsRingHom ℓ.property.ne_zero x) := by
          have hd_unit : IsUnit (algebraMap P (Localization (N.primeDenoms P p))
              (algebraMap A P (N.d p))) :=
            IsLocalization.map_units (M := N.primeDenoms P p) (Localization (N.primeDenoms P p))
              ⟨algebraMap A P (N.d p),
                (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
          have hu_unit : IsUnit (algebraMap P (Localization (N.primeDenoms P p))
              (algebraMap A P u.val)) :=
            u.isUnit.map ((algebraMap P _).comp (algebraMap A P))
          apply (hu_unit.mul hd_unit).mul_left_cancel
          have hspec : algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P (N.d p)) *
              N.fraction L p x = algebraMap P _ (L.lambda.adams p.val x) := by
            rw [Normalization.fraction, Localization.mk_eq_mk']
            exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P p)) _ _
          have hspec' : algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P (N.d p)) *
              N.fraction L p (L.special.adamsRingHom ℓ.property.ne_zero x) =
              algebraMap P _ (L.lambda.adams p.val (L.special.adamsRingHom ℓ.property.ne_zero x)) := by
            rw [Normalization.fraction, Localization.mk_eq_mk']
            exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P p)) _ _
          have hLHS : (algebraMap P _ (algebraMap A P u.val) *
              algebraMap P _ (algebraMap A P (N.d p))) *
              primeLocAdams N U hc ℓ p (N.fraction L p x) =
              algebraMap P _ (L.special.adamsRingHom ℓ.property.ne_zero (L.lambda.adams p.val x)) := by
            have hphi_d : algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P u.val) *
                algebraMap P _ (algebraMap A P (N.d p)) =
                primeLocAdams N U hc ℓ p (algebraMap P _ (algebraMap A P (N.d p))) := by
              rw [primeLocAdams_algebraMap, lambdaAlgebra_map_adams, hu, map_mul, map_mul]
            rw [hphi_d, ← map_mul, hspec, primeLocAdams_algebraMap]
          have hRHS : (algebraMap P _ (algebraMap A P u.val) *
              algebraMap P _ (algebraMap A P (N.d p))) *
              (algebraMap P _ (algebraMap A P u.inv) *
                N.fraction L p (L.special.adamsRingHom ℓ.property.ne_zero x)) =
              algebraMap P _ (L.lambda.adams p.val (L.special.adamsRingHom ℓ.property.ne_zero x)) := by
            have huv : algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P u.val) *
                algebraMap P _ (algebraMap A P u.inv) = 1 := by
              rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
            calc (algebraMap P _ (algebraMap A P u.val) * algebraMap P _ (algebraMap A P (N.d p))) *
                  (algebraMap P _ (algebraMap A P u.inv) *
                    N.fraction L p (L.special.adamsRingHom ℓ.property.ne_zero x))
                = (algebraMap P _ (algebraMap A P u.val) * algebraMap P _ (algebraMap A P u.inv)) *
                  (algebraMap P _ (algebraMap A P (N.d p)) *
                    N.fraction L p (L.special.adamsRingHom ℓ.property.ne_zero x)) := by ring
              _ = algebraMap P _ (L.lambda.adams p.val (L.special.adamsRingHom ℓ.property.ne_zero x)) := by
                rw [huv, one_mul, hspec']
          rw [hLHS, hRHS]
          simp only [L.special.coe_adamsRingHom, L.special.adams_adams, mul_comm]
        rw [heq]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) hfrac_x'
    · show primeLocAdams N U hc ℓ p ((N.localizedDelta L p).delta w) ∈ N.primeFractions L U.K p
      rw [primeLocAdams_comm_delta]
      exact delta_mem_primeFractions N U p hw
  exact hle hz

private theorem locAdams_mem_fractions (hc : U.GlobalCompatible) (ℓ : Nat.Primes)
    {z : Localization (N.allDenoms P)} (hz : z ∈ N.fractions L U.K) :
    locAdams N U hc ℓ z ∈ N.fractions L U.K := by
  let S : Subalgebra P (Localization (N.allDenoms P)) :=
    { carrier := {w | locAdams N U hc ℓ w ∈ N.fractions L U.K}
      mul_mem' := fun {a b} ha hb => by
        change locAdams N U hc ℓ (a * b) ∈ N.fractions L U.K; rw [map_mul]; exact mul_mem ha hb
      one_mem' := by
        change locAdams N U hc ℓ 1 ∈ N.fractions L U.K; rw [map_one]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        change locAdams N U hc ℓ (a + b) ∈ N.fractions L U.K; rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        change locAdams N U hc ℓ 0 ∈ N.fractions L U.K; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun x => by
        change locAdams N U hc ℓ (algebraMap P _ x) ∈ N.fractions L U.K
        rw [locAdams_algebraMap]
        exact Subalgebra.algebraMap_mem _ _ }
  have hle : N.fractions L U.K ≤ S := by
    dsimp only [Normalization.fractions]
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨p, rfl⟩, w, hw, rfl⟩
    change locAdams N U hc ℓ (N.includeLocalization p w) ∈ N.fractions L U.K
    rw [← includeLocalization_primeLocAdams]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, primeLocAdams N U hc ℓ p w,
      primeLocAdams_mem_primeFractions N U hc ℓ p hw, rfl⟩)
  exact hle hz

private def fractionsAdams (hc : U.GlobalCompatible) (ℓ : Nat.Primes) :
    N.fractions L U.K →+* N.fractions L U.K :=
  { toFun := fun x => ⟨locAdams N U hc ℓ x.val, locAdams_mem_fractions N U hc ℓ x.property⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

private def fractionsAdamsAlgHom (hc : U.GlobalCompatible) (ℓ : Nat.Primes) :
    N.fractions L U.K →ₐ[ℤ] N.fractions L U.K :=
  { fractionsAdams N U hc ℓ with
    commutes' := fun z => by
      change fractionsAdams N U hc ℓ (algebraMap ℤ (N.fractions L U.K) z) =
        algebraMap ℤ (N.fractions L U.K) z
      rw [eq_intCast, map_intCast] }

private theorem fractionsAdams_comm (hc : U.GlobalCompatible) (ℓ q : Nat.Primes)
    (x : N.fractions L U.K) :
    fractionsAdams N U hc ℓ (fractionsAdams N U hc q x) =
      fractionsAdams N U hc q (fractionsAdams N U hc ℓ x) :=
  Subtype.ext (locAdams_comm N U hc ℓ q x.val)

private theorem fractionsAdams_algebraMap_P (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (x : P) :
    fractionsAdams N U hc ℓ (algebraMap P (N.fractions L U.K) x) =
      algebraMap P (N.fractions L U.K) (L.special.adamsRingHom ℓ.property.ne_zero x) :=
  Subtype.ext (locAdams_algebraMap N U hc ℓ x)

private theorem fractionsAdams_algebraMap_A (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (a : A) :
    fractionsAdams N U hc ℓ (algebraMap P (N.fractions L U.K) (algebraMap A P a)) =
      algebraMap P (N.fractions L U.K) (algebraMap A P (G.phi ℓ a)) := by
  rw [fractionsAdams_algebraMap_P, lambdaAlgebra_map_adams]

private theorem fractionsAdams_frob (hc : U.GlobalCompatible) (ℓ : Nat.Primes)
    (x : N.fractions L U.K) :
    (ℓ.val : N.fractions L U.K) ∣ fractionsAdams N U hc ℓ x - x ^ ℓ.val := by
  let F := N.fractions L U.K
  let S : Subring F := frobeniusLiftSubring ℓ.property (fractionsAdams N U hc ℓ)
  suffices hall : ∀ (w : Localization (N.allDenoms P)) (hw : w ∈ F), (⟨w, hw⟩ : F) ∈ S from
    hall x.val x.property
  intro w hw
  have hgen : w ∈ Algebra.adjoin P
      (⋃ p : Nat.Primes, N.includeLocalization p '' (N.primeFractions L U.K p : Set _)) := hw
  refine Algebra.adjoin_induction
    (p := fun w hw => (⟨w, hw⟩ : F) ∈ S)
    (fun z hz => ?_)
    (fun y => ?_)
    (fun a b ha hb iha ihb => ?_)
    (fun a b ha hb iha ihb => ?_)
    hgen
  · obtain ⟨_, ⟨p, rfl⟩, t, ht, rfl⟩ := hz
    have hwF : N.includeLocalization p t ∈ F :=
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, t, ht, rfl⟩)
    let zF : F := ⟨N.includeLocalization p t, hwF⟩
    change (ℓ.val : F) ∣ fractionsAdams N U hc ℓ zF - zF ^ ℓ.val
    by_cases h : ℓ = p
    · subst h
      have hδ_mem : (N.localizedDelta L ℓ).delta t ∈ N.primeFractions L U.K ℓ :=
        delta_mem_primeFractions N U ℓ ht
      have hδF : N.includeLocalization ℓ ((N.localizedDelta L ℓ).delta t) ∈ F :=
        Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨ℓ, (N.localizedDelta L ℓ).delta t, hδ_mem, rfl⟩)
      refine ⟨⟨N.includeLocalization ℓ ((N.localizedDelta L ℓ).delta t), hδF⟩, ?_⟩
      apply Subtype.ext
      change locAdams N U hc ℓ (N.includeLocalization ℓ t) - (N.includeLocalization ℓ t) ^ ℓ.val =
        (ℓ.val : Localization (N.allDenoms P)) *
          N.includeLocalization ℓ ((N.localizedDelta L ℓ).delta t)
      rw [← includeLocalization_primeLocAdams, primeLocAdams_self_eq_frobenius,
        @DeltaRing.frobenius_apply ℓ.val (Localization (N.primeDenoms P ℓ)) _ _ (N.localizedDelta L ℓ),
        map_add, map_pow, map_mul, map_natCast, add_sub_cancel_left]
    · obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (N.primeDenoms P p) t
      let baseDen : Submonoid A :=
        Submonoid.powers (p.val : A) ⊔ Submonoid.closure (Set.range fun j => N.denom p j)
      have hs_base : N.primeDenoms P p ≤ baseDen.map (algebraMap A P).toMonoidHom := by
        refine sup_le ?_ ?_
        · rw [Submonoid.powers_le]
          exact ⟨(p.val : A), (le_sup_left : _ ≤ baseDen) (Submonoid.mem_powers _),
            map_natCast (algebraMap A P) p.val⟩
        · rw [Submonoid.closure_le]
          rintro _ ⟨j, rfl⟩
          exact ⟨N.denom p j, (le_sup_right : _ ≤ baseDen) (Submonoid.subset_closure ⟨j, rfl⟩), rfl⟩
      obtain ⟨a, ha, hsa⟩ := hs_base s.property
      have hsa' : algebraMap A P a = s.val := hsa
      have ha_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {(ℓ.val : A)} ⊔ G.I) a) := by
        let qmap := Ideal.Quotient.mk (Ideal.span {(ℓ.val : A)} ⊔ G.I)
        let f1 : A ⧸ (Ideal.span {(ℓ.val : A)} ⊔ G.I) ^ (1 : ℕ+).val →+*
            A ⧸ (Ideal.span {(ℓ.val : A)} ⊔ G.I) :=
          Ideal.Quotient.factor (le_of_eq (by simp only [PNat.val_ofNat, pow_one]))
        have hle_u : baseDen ≤ (IsUnit.submonoid _).comap qmap.toMonoidHom := by
          rw [sup_le_iff]
          constructor
          · rw [Submonoid.powers_le]
            show IsUnit (qmap (p.val : A))
            have h1 := (N.prime_unit_mod ℓ p h 1).map f1
            simpa only [map_natCast] using h1
          · rw [Submonoid.closure_le]
            rintro _ ⟨j, rfl⟩
            show IsUnit (qmap (N.denom p j))
            have h1 := (N.denom_unit_mod ℓ p h j 1).map f1
            simpa only [f1, Ideal.Quotient.factor_mk] using h1
        exact hle_u ha
      obtain ⟨_, ⟨u, v, huv⟩⟩ := exists_coprime_prime_of_mod_sup_I N ℓ ha_unit
      let aF : F := algebraMap P F (algebraMap A P a)
      let yF : F := algebraMap P F y
      have hclear : aF * zF = yF := by
        apply Subtype.ext
        change algebraMap P (Localization (N.allDenoms P)) (algebraMap A P a) *
            N.includeLocalization p t = algebraMap P _ y
        have h1 := congrArg (N.includeLocalization p) hys
        rw [map_mul, Normalization.includeLocalization,
          IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq (N.primeDenoms_le p),
          RingHom.id_apply, RingHom.id_apply, ← hsa', mul_comm] at h1
        exact h1
      have hphi_clear : fractionsAdams N U hc ℓ aF * (fractionsAdams N U hc ℓ zF - zF ^ ℓ.val) =
          (fractionsAdams N U hc ℓ yF - yF ^ ℓ.val) -
            (fractionsAdams N U hc ℓ aF - aF ^ ℓ.val) * zF ^ ℓ.val := by
        have h1 := congrArg (fractionsAdams N U hc ℓ) hclear
        rw [map_mul] at h1
        have h2 : aF ^ ℓ.val * zF ^ ℓ.val = yF ^ ℓ.val := by rw [← mul_pow, hclear]
        linear_combination h1 - h2
      have hdvd_y : (ℓ.val : F) ∣ fractionsAdams N U hc ℓ yF - yF ^ ℓ.val := by
        rw [fractionsAdams_algebraMap_P, ← map_pow, ← map_sub, L.special.coe_adamsRingHom,
          adams_eq_pow_add_delta L.lambda L.special ℓ y, add_sub_cancel_left, map_mul, map_natCast]
        exact dvd_mul_right _ _
      have hdvd_a : (ℓ.val : F) ∣ fractionsAdams N U hc ℓ aF - aF ^ ℓ.val := by
        rw [fractionsAdams_algebraMap_P, ← map_pow, ← map_sub, L.special.coe_adamsRingHom,
          adams_eq_pow_add_delta L.lambda L.special ℓ (algebraMap A P a), add_sub_cancel_left,
          map_mul, map_natCast]
        exact dvd_mul_right _ _
      have hdvd_prod : (ℓ.val : F) ∣
          fractionsAdams N U hc ℓ aF * (fractionsAdams N U hc ℓ zF - zF ^ ℓ.val) := by
        rw [hphi_clear]
        exact dvd_sub hdvd_y (dvd_mul_of_dvd_left hdvd_a _)
      have hcop : algebraMap P F (algebraMap A P u) * fractionsAdams N U hc ℓ aF +
          (ℓ.val : F) * algebraMap P F (algebraMap A P v) = 1 := by
        have hℓF : (ℓ.val : F) = algebraMap P F (algebraMap A P (ℓ.val : A)) := by
          rw [map_natCast, map_natCast]
        rw [fractionsAdams_algebraMap_A, hℓF, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
          ← map_add, ← map_add, huv, map_one, map_one]
      have hdecomp : fractionsAdams N U hc ℓ zF - zF ^ ℓ.val =
          algebraMap P F (algebraMap A P u) *
            (fractionsAdams N U hc ℓ aF * (fractionsAdams N U hc ℓ zF - zF ^ ℓ.val)) +
          (ℓ.val : F) * (algebraMap P F (algebraMap A P v) *
            (fractionsAdams N U hc ℓ zF - zF ^ ℓ.val)) := by
        linear_combination -(fractionsAdams N U hc ℓ zF - zF ^ ℓ.val) * hcop
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_prod _) (dvd_mul_right _ _)
  · have hmem : (⟨algebraMap P (Localization (N.allDenoms P)) y,
        Subalgebra.algebraMap_mem F y⟩ : F) = algebraMap P F y := Subtype.ext rfl
    rw [hmem]
    change (ℓ.val : F) ∣ fractionsAdams N U hc ℓ (algebraMap P F y) - (algebraMap P F y) ^ ℓ.val
    rw [fractionsAdams_algebraMap_P, ← map_pow, ← map_sub, L.special.coe_adamsRingHom,
      adams_eq_pow_add_delta L.lambda L.special ℓ y, add_sub_cancel_left, map_mul, map_natCast]
    exact dvd_mul_right _ _
  · have hadd : (⟨a + b, add_mem ha hb⟩ : F) = ⟨a, ha⟩ + ⟨b, hb⟩ := Subtype.ext rfl
    rw [hadd]
    exact S.add_mem iha ihb
  · have hmul : (⟨a * b, mul_mem ha hb⟩ : F) = ⟨a, ha⟩ * ⟨b, hb⟩ := Subtype.ext rfl
    rw [hmul]
    exact S.mul_mem iha ihb

private theorem fractionIdeal_le_comap_fractionsAdams (hc : U.GlobalCompatible) (ℓ : Nat.Primes) :
    N.fractionIdeal L U.K ≤ (N.fractionIdeal L U.K).comap (fractionsAdamsAlgHom N U hc ℓ) := by
  rw [Normalization.fractionIdeal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro a ha
  change fractionsAdams N U hc ℓ (algebraMap P (N.fractions L U.K) (algebraMap A P a)) ∈
    N.fractionIdeal L U.K
  rw [fractionsAdams_algebraMap_A]
  have ha' : G.phi ℓ a ∈ G.I := N.adams_I ℓ.val ℓ.property.ne_zero (Ideal.mem_map_of_mem _ ha)
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha')

private def envelopeAdams (hc : U.GlobalCompatible) (ℓ : Nat.Primes) : E →+* E :=
  (AdicCompletion.mapₐ (R := ℤ) (fractionsAdamsAlgHom N U hc ℓ)
    (fractionIdeal_le_comap_fractionsAdams N U hc ℓ)).toRingHom

private theorem envelopeAdams_toEnvelope (hc : U.GlobalCompatible) (ℓ : Nat.Primes)
    (x : N.fractions L U.K) :
    envelopeAdams N U hc ℓ (N.toEnvelope L U.K x) =
      N.toEnvelope L U.K (fractionsAdams N U hc ℓ x) := by
  change AdicCompletion.mapₐ (R := ℤ) (fractionsAdamsAlgHom N U hc ℓ) _
    (AdicCompletion.of (N.fractionIdeal L U.K) (N.fractions L U.K) x) = _
  rw [AdicCompletion.mapₐ_of]
  rfl

private theorem envelopeAdams_algebraMap_P (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (x : P) :
    envelopeAdams N U hc ℓ (ι x) = ι (L.special.adamsRingHom ℓ.property.ne_zero x) := by
  have hi : ι x = N.toEnvelope L U.K (algebraMap P (N.fractions L U.K) x) :=
    ((N.toEnvelope L U.K).commutes x).symm
  rw [hi, envelopeAdams_toEnvelope, fractionsAdams_algebraMap_P, (N.toEnvelope L U.K).commutes]

private theorem envelopeAdams_algebraMap_A (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (a : A) :
    envelopeAdams N U hc ℓ (cE a) = cE (G.phi ℓ a) := by
  simp only [RingHom.comp_apply]
  rw [envelopeAdams_algebraMap_P, lambdaAlgebra_map_adams]

private theorem envelopeAdams_comm (hc : U.GlobalCompatible) (ℓ q : Nat.Primes) (x : E) :
    envelopeAdams N U hc ℓ (envelopeAdams N U hc q x) =
      envelopeAdams N U hc q (envelopeAdams N U hc ℓ x) := by
  let xC : AdicCompletion (N.fractionIdeal L U.K) (N.fractions L U.K) := x
  change ((AdicCompletion.mapₐ (R := ℤ) (fractionsAdamsAlgHom N U hc ℓ)
      (fractionIdeal_le_comap_fractionsAdams N U hc ℓ)).comp
      (AdicCompletion.mapₐ (R := ℤ) (fractionsAdamsAlgHom N U hc q)
      (fractionIdeal_le_comap_fractionsAdams N U hc q))) xC =
    ((AdicCompletion.mapₐ (R := ℤ) (fractionsAdamsAlgHom N U hc q)
      (fractionIdeal_le_comap_fractionsAdams N U hc q)).comp
      (AdicCompletion.mapₐ (R := ℤ) (fractionsAdamsAlgHom N U hc ℓ)
      (fractionIdeal_le_comap_fractionsAdams N U hc ℓ))) xC
  rw [AdicCompletion.mapₐ_comp, AdicCompletion.mapₐ_comp]
  exact AdicCompletion.mapₐ_congr (fun y => fractionsAdams_comm N U hc ℓ q y) xC

private theorem isAddTorsionFree_fractions : IsAddTorsionFree (N.fractions L U.K) := by
  have : IsAddTorsionFree A := isAddTorsionFree_of_normalization N
  have : IsAddTorsionFree P := isAddTorsionFree_of_flat (RingHom.flat_algebraMap_iff.mpr U.flat)
  refine ⟨fun {n} hn {x y} _ hxy => ?_⟩
  apply Subtype.ext
  have hval : n • (x.val - y.val) = 0 := by
    have h0 : (n • x - n • y).val = 0 := by rw [hxy, sub_self]; rfl
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_nsmul, AddSubmonoidClass.coe_nsmul] at h0
    rw [nsmul_eq_mul, mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact h0
  suffices h0 : x.val - y.val = 0 from sub_eq_zero.mp h0
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (N.allDenoms P) (x.val - y.val)
  have hns : algebraMap P (Localization (N.allDenoms P)) (n • a) = 0 := by
    rw [map_nsmul, ← has, ← smul_mul_assoc, hval, zero_mul]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff (N.allDenoms P) _ _).mp hns
  have hta : t.val * a = 0 := by
    apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    simpa only [smul_mul_assoc, mul_comm t.val, smul_zero] using ht
  have hzero : algebraMap P (Localization (N.allDenoms P)) a = 0 :=
    (IsLocalization.map_eq_zero_iff (N.allDenoms P) _ _).mpr ⟨t, hta⟩
  rw [hzero] at has
  exact (IsLocalization.map_units (Localization (N.allDenoms P)) s).mul_left_eq_zero.mp has

private theorem envelopeAdams_frob (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (x : E) :
    (ℓ.val : E) ∣ envelopeAdams N U hc ℓ x - x ^ ℓ.val := by
  let l : ℕ := ℓ.val
  have hl : l.Prime := ℓ.property
  have : Fact l.Prime := ⟨hl⟩
  let F := N.fractions L U.K
  let J := N.fractionIdeal L U.K
  have : IsAddTorsionFree F := isAddTorsionFree_fractions N U
  rcases N.principal with hbot | ⟨h, hh, hspan⟩
  · have hJbot : J = ⊥ := by simp only [J, Normalization.fractionIdeal, hbot, Ideal.map_bot]
    obtain ⟨e, he⟩ := U.completion_mod_I N 1
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ x))
    have hxy : N.toEnvelope L U.K y = x := by
      have h1 := congrArg e hy
      rw [e.apply_symm_apply, he y] at h1
      have hJmap : (J.map (N.toEnvelope L U.K).toRingHom) ^ (1 : ℕ+).val = ⊥ := by
        rw [hJbot, Ideal.map_bot, PNat.val_ofNat, pow_one]
      have hsub := Ideal.Quotient.eq.mp h1
      rw [hJmap] at hsub
      exact sub_eq_zero.mp hsub
    obtain ⟨d, hd⟩ := fractionsAdams_frob N U hc ℓ y
    refine ⟨N.toEnvelope L U.K d, ?_⟩
    rw [← hxy, envelopeAdams_toEnvelope, ← map_pow, ← map_sub, hd, map_mul, map_natCast]
  · let δF : DeltaRing l F := DeltaRing.ofFrobeniusLift
      (isRegular_natCast_of_isAddTorsionFree hl.ne_zero)
      (fractionsAdams N U hc ℓ)
      ⟨fun y => fractionsAdams_frob N U hc ℓ y⟩
    have hF_spec (y : F) : fractionsAdams N U hc ℓ y = y ^ l + (l : F) * δF.delta y := by
      have h := DeltaRing.natCast_mul_delta_ofFrobeniusLift
        (isRegular_natCast_of_isAddTorsionFree hl.ne_zero)
        (fractionsAdams N U hc ℓ) ⟨fun y => fractionsAdams_frob N U hc ℓ y⟩ y
      linear_combination -h
    let hF : F := algebraMap P F (algebraMap A P h)
    have hJspan : J = Ideal.span {hF} := by
      simp only [J, Normalization.fractionIdeal, hspan, Ideal.map_span, Set.image_singleton, hF]
      rfl
    have hh_delta_A : h ∣ canonicalDelta G.lambda ℓ h := by
      have hphi_mem : G.phi ℓ h ∈ G.I :=
        N.adams_I l hl.ne_zero (Ideal.mem_map_of_mem _ (hspan ▸ Ideal.mem_span_singleton_self h))
      have hmk0 : Ideal.Quotient.mk G.I (G.phi ℓ h) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hphi_mem
      rw [GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special ℓ h,
        map_add, map_pow, map_mul] at hmk0
      have hh0 : Ideal.Quotient.mk G.I h = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hspan ▸ Ideal.mem_span_singleton_self h)
      rw [hh0, zero_pow hl.ne_zero, zero_add] at hmk0
      have hδ0 : Ideal.Quotient.mk G.I (canonicalDelta G.lambda ℓ h) = 0 :=
        N.torsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hl.ne_zero (AddCommute.all _ _)
          (by simpa only [nsmul_eq_mul, smul_zero, map_natCast] using hmk0)
      exact Ideal.mem_span_singleton.mp (hspan ▸ Ideal.Quotient.eq_zero_iff_mem.mp hδ0)
    have hh_delta_F : hF ∣ δF.delta hF := by
      obtain ⟨c, hc_eq⟩ := hh_delta_A
      refine ⟨algebraMap P F (algebraMap A P c), ?_⟩
      apply (isRegular_natCast_of_isAddTorsionFree (R := F) hl.ne_zero).left
      dsimp only
      have h1 : (l : F) * δF.delta hF = fractionsAdams N U hc ℓ hF - hF ^ l := by
        linear_combination -(hF_spec hF)
      rw [h1, fractionsAdams_algebraMap_A, GlobalPrism.phi, G.special.coe_adamsRingHom,
        adams_eq_pow_add_delta G.lambda G.special ℓ h, map_add, map_add, map_pow, map_pow,
        add_sub_cancel_left, map_mul, map_mul, map_natCast, map_natCast, hc_eq, map_mul, map_mul]
    have hcont := (delta_continuous_pow δF hh_delta_F).2
    -- Build compatible family δE ∈ AdicCompletion J F = E via AdicCauchySequence
    let xC : AdicCompletion J F := x
    let rep : ℕ → F := fun n => (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n xC)).choose
    have hrep (n : ℕ) : Ideal.Quotient.mk (J ^ n) (rep n) = AdicCompletion.evalₐ J n xC :=
      (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n xC)).choose_spec
    let seq : AdicCompletion.AdicCauchySequence J F :=
      ⟨fun n => δF.delta (rep n), fun {m n} hmn => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        cases m with
        | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ k =>
          have hfac := AdicCompletion.factor_evalₐTC hmn xC
          rw [← hrep n, ← hrep (k + 1), Ideal.Quotient.factor_mk] at hfac
          have hdiff : rep n - rep (k + 1) ∈ J ^ (k + 1) := Ideal.Quotient.eq.mp hfac
          rw [hJspan, Ideal.span_singleton_pow] at hdiff
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hdiff
          have hrepn : rep n = rep (k + 1) + hF ^ (k + 1) * w := by linear_combination hw
          have hdvd := hcont (k + 1) (Nat.succ_pos k) (rep (k + 1)) w
          rw [← hrepn] at hdvd
          rw [hJspan, Ideal.span_singleton_pow]
          have hneg : δF.delta (rep (k + 1)) - δF.delta (rep n) =
              -(δF.delta (rep n) - δF.delta (rep (k + 1))) := by ring
          rw [hneg]
          exact neg_mem (Ideal.mem_span_singleton.mpr hdvd)⟩
    let δE : AdicCompletion J F := AdicCompletion.mk J F seq
    refine ⟨δE, ?_⟩
    change AdicCompletion.mapₐ (R := ℤ) (fractionsAdamsAlgHom N U hc ℓ)
        (fractionIdeal_le_comap_fractionsAdams N U hc ℓ) xC - xC ^ l = (l : AdicCompletion J F) * δE
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_sub, map_pow, map_mul, map_natCast, AdicCompletion.evalₐ_mapₐ,
      AdicCompletion.evalₐ_mk, ← hrep n, Ideal.quotientMap_mk, ← map_pow, ← map_sub]
    have hseq : (seq : ℕ → F) n = δF.delta (rep n) := rfl
    rw [hseq, ← map_natCast (Ideal.Quotient.mk (J ^ n)) l, ← map_mul]
    congr 1
    change fractionsAdams N U hc ℓ (rep n) - rep n ^ l = (l : F) * δF.delta (rep n)
    linear_combination hF_spec (rep n)

private theorem envelope_complete :
    IsDerivedCompleteModule (G.I.map cE) (ModuleCat.of E E) := by
  let F := N.fractions L U.K
  let J := N.fractionIdeal L U.K
  let C := AdicCompletion J F
  have hJ_fg : J.FG := (G.locallyPrincipal.fg.map _).map _
  have : IsAdicComplete J C := AdicCompletion.isAdicComplete hJ_fg
  let JC : Ideal C := J.map (algebraMap F C)
  have : IsAdicComplete JC C :=
    (IsAdicComplete.map_algebraMap_iff (R := F) (S := C) (M := C) (I := J)).mpr inferInstance
  have hDC : IsDerivedCompleteModule JC (ModuleCat.of C C) :=
    isDerivedCompleteModule_of_tauCeti JC C TauCeti.IsDerivedComplete.of_isAdicComplete
  have hJmap : JC = G.I.map cE := by
    change ((G.I.map (algebraMap A P)).map (algebraMap P F)).map (algebraMap F C) = _
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
  exact hJmap ▸ hDC

end EnvelopeHelpers

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. Under (ADIV 2.1.5), the extended ideals and
the exterior powers extending those of P give a bounded global prism. -/
theorem globalPrism_exists (hc : U.GlobalCompatible) :
    ∃ Q : GlobalPrism E, Q.Bounded ∧ Q.I = G.I.map cE ∧
      (∀ p, Q.J p = (G.J p).map cE) ∧
      ∀ n x, Q.lambda.lambda n (ι x) = ι (L.lambda.lambda n x) := by
  have : IsAddTorsionFree A := isAddTorsionFree_of_normalization N
  have : IsAddTorsionFree E := isAddTorsionFree_of_flat (U.envelope_flat N)
  obtain ⟨ΛE, hΛE_spec, hΛE_adams⟩ := wilkerson_lambdaStructure
    (envelopeAdams N U hc) (envelopeAdams_comm N U hc) (envelopeAdams_frob N U hc)
  have hphi_eq (p : Nat.Primes) : hΛE_spec.adamsRingHom p.property.ne_zero =
      envelopeAdams N U hc p := by
    ext x
    rw [hΛE_spec.coe_adamsRingHom, hΛE_adams p]
  have hI_principal : (G.I.map cE).IsPrincipal := by
    rcases N.principal with hbot | ⟨h, _, hspan⟩
    · rw [hbot, Ideal.map_bot]; exact ⟨⟨0, by simp only [Ideal.span_singleton_zero]⟩⟩
    · rw [hspan, Ideal.map_span, Set.image_singleton]; exact ⟨⟨cE h, rfl⟩⟩
  let Q : GlobalPrism E :=
    { lambda := ΛE
      special := hΛE_spec
      I := G.I.map cE
      J := fun p => (G.J p).map cE
      locallyPrincipal := isLocallyPrincipal_of_isPrincipal hI_principal
      complete := envelope_complete N U
      cartier := fun p => by
        rw [← N.generates p, Ideal.map_span, Set.image_singleton]
        have hreg : N.d p ∈ nonZeroDivisors A :=
          isRegular_iff_mem_nonZeroDivisors.mp
            ⟨N.denom_regular p 0, (N.denom_regular p 0).right_of_commute (fun b => mul_comm _ b)⟩
        exact invertible_span_singleton_of_mem_nonZeroDivisors
          ((U.envelope_flat N).map_mem_nonZeroDivisors hreg)
      map_I_le := fun p => by
        rw [hphi_eq p, Ideal.map_map]
        have hcomm : (envelopeAdams N U hc p).comp cE = (cE).comp (G.phi p) := by
          ext a; exact envelopeAdams_algebraMap_A N U hc p a
        rw [hcomm, ← Ideal.map_map]
        exact Ideal.map_mono (G.map_I_le p)
      le_radical := fun p => by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp (G.le_radical p ha)
        refine Ideal.mem_radical_iff.mpr ⟨k, ?_⟩
        have hmem : cE (a ^ k) ∈ (Ideal.span {(p.val : A)} ⊔ G.I).map cE :=
          Ideal.mem_map_of_mem cE hk
        rw [map_pow, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at hmem
        exact hmem
      prime_mem := fun p => by
        have hp := Ideal.mem_map_of_mem cE (G.prime_mem p)
        rw [map_natCast, Ideal.map_sup] at hp
        have hcomm : (cE).comp (G.special.adamsRingHom p.property.ne_zero) =
            (hΛE_spec.adamsRingHom p.property.ne_zero).comp cE := by
          ext a
          rw [hphi_eq p]
          exact (envelopeAdams_algebraMap_A N U hc p a).symm
        have h2 : Ideal.map cE (Ideal.map (G.special.adamsRingHom p.property.ne_zero) (G.J p)) =
            Ideal.map (hΛE_spec.adamsRingHom p.property.ne_zero) (Ideal.map cE (G.J p)) := by
          rw [Ideal.map_map, hcomm, ← Ideal.map_map]
        rwa [h2] at hp }
  refine ⟨Q, fun p => ?_, rfl, fun _ => rfl, fun n x => ?_⟩
  · obtain ⟨c, hc_bound⟩ := N.bounded p
    exact ⟨c, torsionBound_baseChange_of_flat (U.envelope_flat N) (G.J p) p c hc_bound⟩
  · cases n with
    | zero => rw [Q.lambda.lambda_zero, L.lambda.lambda_zero, map_one]
    | succ k =>
      have hadams_all : ∀ m : ℕ, m ≠ 0 → ∀ y : P,
          Q.lambda.adams m (ι y) = ι (L.lambda.adams m y) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm y
          rcases m with _ | _ | r
          · exact absurd rfl hm
          · simp only [Nat.zero_add, PreLambdaStructure.adams_one, AddMonoidHom.id_apply]
          · let p : Nat.Primes := ⟨(r + 2).minFac, Nat.minFac_prime (by omega)⟩
            obtain ⟨q, hq⟩ := Nat.minFac_dvd (r + 2)
            have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; omega
            have hqlt : q < r + 2 := by
              have := p.property.one_lt
              have := Nat.pos_of_ne_zero hq0
              nlinarith
            have hpq : p.val * q = r + 2 := hq.symm
            rw [← hpq, ← Q.special.adams_adams, ← L.special.adams_adams, ih q hqlt hq0 y]
            change ΛE.adams p.val (ι (L.lambda.adams q y)) = _
            rw [hΛE_adams p, envelopeAdams_algebraMap_P, L.special.coe_adamsRingHom]
      have hcoord := adamsPolynomial_coordinates
        (a := fun r => Q.lambda.lambda (r + 1) (ι x))
        (b := fun r => ι (L.lambda.lambda (r + 1) x)) fun m hm => by
          rw [← Q.lambda.adams_eq_aeval_lambdaAdamsPoly, hadams_all m hm x,
            L.lambda.adams_eq_aeval_lambdaAdamsPoly]
          exact MvPolynomial.comp_aeval_apply (R := ℤ) (fun r => L.lambda.lambda (r + 1) x)
            (RingHom.toIntAlgHom ι) (lambdaAdamsPoly m)
      exact congrFun hcoord k

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. The global prism on the Adams envelope. -/
@[expose] def envelopePrism (hc : U.GlobalCompatible) : GlobalPrism E :=
  (U.globalPrism_exists N hc).choose

section GlobalRestrictionHelpers

open CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors
private local instance instFactPrimeSec2cR (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem envelopePrism_spec (hc : U.GlobalCompatible) :
    let Q := U.envelopePrism N hc
    Q.Bounded ∧ Q.I = G.I.map cE ∧ (∀ p, Q.J p = (G.J p).map cE) ∧
      ∀ n x, Q.lambda.lambda n (ι x) = ι (L.lambda.lambda n x) :=
  (U.globalPrism_exists N hc).choose_spec

private theorem envelopePrism_phi_algebraMap_P (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (x : P) :
    (U.envelopePrism N hc).phi ℓ (ι x) = ι (L.special.adamsRingHom ℓ.property.ne_zero x) := by
  let Q := U.envelopePrism N hc
  have hlam := (envelopePrism_spec N U hc).2.2.2
  let φ : PreLambdaHom L.lambda Q.lambda := ⟨ι, fun n y => (hlam n y).symm⟩
  rw [GlobalPrism.phi, Q.special.coe_adamsRingHom, L.special.coe_adamsRingHom]
  change Q.lambda.adams ℓ.val (φ x) = φ (L.lambda.adams ℓ.val x)
  exact (φ.map_adams ℓ.val x).symm

private theorem envelopePrism_phi_algebraMap_A (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (a : A) :
    (U.envelopePrism N hc).phi ℓ (cE a) = cE (G.phi ℓ a) := by
  simp only [RingHom.comp_apply]
  rw [envelopePrism_phi_algebraMap_P, lambdaAlgebra_map_adams]

private theorem envelopePrism_phi_eq (hc : U.GlobalCompatible) (ℓ : Nat.Primes) (x : E) :
    (U.envelopePrism N hc).phi ℓ x = envelopeAdams N U hc ℓ x := by
  let Q := U.envelopePrism N hc
  let F := N.fractions L U.K
  let J := N.fractionIdeal L U.K
  let iF : F →ₐ[P] E := N.toEnvelope L U.K
  have : IsAddTorsionFree A := isAddTorsionFree_of_normalization N
  -- Step 1: agreement on iF z for all z : F
  have hF : ∀ z : F, Q.phi ℓ (iF z) = envelopeAdams N U hc ℓ (iF z) := by
    suffices hall : ∀ (w : Localization (N.allDenoms P)) (hw : w ∈ F),
        Q.phi ℓ (iF ⟨w, hw⟩) = envelopeAdams N U hc ℓ (iF ⟨w, hw⟩) from
      fun z => hall z.val z.property
    intro w hw
    have hgen : w ∈ Algebra.adjoin P
        (⋃ p : Nat.Primes, N.includeLocalization p '' (N.primeFractions L U.K p : Set _)) := hw
    refine Algebra.adjoin_induction
      (p := fun w hw => Q.phi ℓ (iF ⟨w, hw⟩) = envelopeAdams N U hc ℓ (iF ⟨w, hw⟩))
      (fun z hz => ?_)
      (fun y => ?_)
      (fun a b ha hb iha ihb => ?_)
      (fun a b ha hb iha ihb => ?_)
      hgen
    · obtain ⟨_, ⟨p, rfl⟩, t, ht, rfl⟩ := hz
      have hwF : N.includeLocalization p t ∈ F :=
        Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, t, ht, rfl⟩)
      let zF : F := ⟨N.includeLocalization p t, hwF⟩
      obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (N.primeDenoms P p) t
      let baseDen : Submonoid A :=
        Submonoid.powers (p.val : A) ⊔ Submonoid.closure (Set.range fun j => N.denom p j)
      have hs_base : N.primeDenoms P p ≤ baseDen.map (algebraMap A P).toMonoidHom := by
        refine sup_le ?_ ?_
        · rw [Submonoid.powers_le]
          exact ⟨(p.val : A), (le_sup_left : _ ≤ baseDen) (Submonoid.mem_powers _),
            map_natCast (algebraMap A P) p.val⟩
        · rw [Submonoid.closure_le]
          rintro _ ⟨j, rfl⟩
          exact ⟨N.denom p j, (le_sup_right : _ ≤ baseDen) (Submonoid.subset_closure ⟨j, rfl⟩), rfl⟩
      obtain ⟨a, ha, hsa⟩ := hs_base s.property
      have hsa' : algebraMap A P a = s.val := hsa
      have hclear : cE a * iF zF = ι y := by
        have hF_clear : algebraMap P F (algebraMap A P a) * zF = algebraMap P F y := by
          apply Subtype.ext
          change algebraMap P (Localization (N.allDenoms P)) (algebraMap A P a) *
              N.includeLocalization p t = algebraMap P _ y
          have h1 := congrArg (N.includeLocalization p) hys
          rw [map_mul, Normalization.includeLocalization,
            IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq (N.primeDenoms_le p),
            RingHom.id_apply, RingHom.id_apply, ← hsa', mul_comm] at h1
          exact h1
        have := congrArg iF hF_clear
        rw [map_mul, iF.commutes, iF.commutes] at this
        exact this
      have hphi_a_nzd : G.phi ℓ a ∈ nonZeroDivisors A := by
        have hle : baseDen ≤ (nonZeroDivisors A).comap (G.phi ℓ).toMonoidHom := by
          rw [sup_le_iff]
          constructor
          · rw [Submonoid.powers_le]
            show G.phi ℓ (p.val : A) ∈ nonZeroDivisors A
            rw [map_natCast]
            exact mem_nonZeroDivisors_natCast_of_isAddTorsionFree p.property.ne_zero
          · rw [Submonoid.closure_le]
            rintro _ ⟨j, rfl⟩
            show G.phi ℓ (N.denom p j) ∈ nonZeroDivisors A
            by_cases h : ℓ = p
            · subst h
              have hden : G.phi ℓ (N.denom ℓ j) = N.denom ℓ (j + 1) := by
                rw [Normalization.denom, Normalization.denom, Function.iterate_succ_apply']
              rw [hden]
              exact isRegular_iff_mem_nonZeroDivisors.mp
                ⟨N.denom_regular ℓ (j + 1), (N.denom_regular ℓ (j + 1)).right_of_commute (fun _ => mul_comm _ _)⟩
            · obtain ⟨u, hu⟩ := phi_denom_eq_unit_mul_denom N U hc ℓ p h j
              rw [hu]
              exact mul_mem (isUnit_iff_exists_inv.mpr ⟨u.inv, u.val_inv⟩ |>.mem_nonZeroDivisors)
                (isRegular_iff_mem_nonZeroDivisors.mp
                  ⟨N.denom_regular p j, (N.denom_regular p j).right_of_commute (fun _ => mul_comm _ _)⟩)
        exact hle ha
      have hcE_nzd : cE (G.phi ℓ a) ∈ nonZeroDivisors E :=
        (U.envelope_flat N).map_mem_nonZeroDivisors hphi_a_nzd
      have hLHS : cE (G.phi ℓ a) * Q.phi ℓ (iF zF) = ι (L.special.adamsRingHom ℓ.property.ne_zero y) := by
        rw [← envelopePrism_phi_algebraMap_A N U hc ℓ a, ← map_mul, hclear,
          envelopePrism_phi_algebraMap_P]
      have hRHS : cE (G.phi ℓ a) * envelopeAdams N U hc ℓ (iF zF) =
          ι (L.special.adamsRingHom ℓ.property.ne_zero y) := by
        rw [← envelopeAdams_algebraMap_A N U hc ℓ a, ← map_mul, hclear,
          envelopeAdams_algebraMap_P]
      have hsub : cE (G.phi ℓ a) * (Q.phi ℓ (iF zF) - envelopeAdams N U hc ℓ (iF zF)) = 0 := by
        rw [mul_sub, hLHS, hRHS, sub_self]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hcE_nzd) _ hsub)
    · have hmem : (⟨algebraMap P (Localization (N.allDenoms P)) y,
          Subalgebra.algebraMap_mem F y⟩ : F) = algebraMap P F y := Subtype.ext rfl
      rw [hmem, iF.commutes, envelopePrism_phi_algebraMap_P, envelopeAdams_algebraMap_P]
    · have hadd : (⟨a + b, add_mem ha hb⟩ : F) = ⟨a, ha⟩ + ⟨b, hb⟩ := Subtype.ext rfl
      rw [hadd, map_add, map_add, map_add, iha, ihb]
    · have hmul : (⟨a * b, mul_mem ha hb⟩ : F) = ⟨a, ha⟩ * ⟨b, hb⟩ := Subtype.ext rfl
      rw [hmul, map_mul, map_mul, map_mul, iha, ihb]
  -- Step 2: extend from F to E using I-adic Hausdorffness of E
  let C := AdicCompletion J F
  have hJ_fg : J.FG := (G.locallyPrincipal.fg.map _).map _
  have : IsAdicComplete J C := AdicCompletion.isAdicComplete hJ_fg
  let JC : Ideal C := J.map (algebraMap F C)
  have hC_comp : IsAdicComplete JC C :=
    (IsAdicComplete.map_algebraMap_iff (R := F) (S := C) (M := C) (I := J)).mpr inferInstance
  have hJmap : JC = G.I.map cE := by
    change ((G.I.map (algebraMap A P)).map (algebraMap P F)).map (algebraMap F C) = _
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
  have hQ_I_le : (G.I.map cE).map (Q.phi ℓ) ≤ G.I.map cE := by
    rw [Ideal.map_map]
    have hcomm : (Q.phi ℓ).comp cE = (cE).comp (G.phi ℓ) := by
      ext a; exact envelopePrism_phi_algebraMap_A N U hc ℓ a
    rw [hcomm, ← Ideal.map_map]
    exact Ideal.map_mono (N.adams_I ℓ.val ℓ.property.ne_zero)
  have hE_I_le : (G.I.map cE).map (envelopeAdams N U hc ℓ) ≤ G.I.map cE := by
    rw [Ideal.map_map]
    have hcomm : (envelopeAdams N U hc ℓ).comp cE = (cE).comp (G.phi ℓ) := by
      ext a; exact envelopeAdams_algebraMap_A N U hc ℓ a
    rw [hcomm, ← Ideal.map_map]
    exact Ideal.map_mono (N.adams_I ℓ.val ℓ.property.ne_zero)
  let diffC : C := Q.phi ℓ x - envelopeAdams N U hc ℓ x
  suffices h0 : diffC = 0 from sub_eq_zero.mp h0
  apply hC_comp.toIsHausdorff.haus'
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  cases n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ k =>
    let b : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    obtain ⟨e, he⟩ := U.completion_mod_I N b
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ x))
    have h1 := congrArg e hz
    rw [e.apply_symm_apply, he z] at h1
    have hdiff : iF z - x ∈ (J.map iF.toRingHom) ^ (k + 1) := Ideal.Quotient.eq.mp h1
    have hJmap' : J.map iF.toRingHom = G.I.map cE := hJmap
    rw [hJmap'] at hdiff
    have hdiff' : x - iF z ∈ (G.I.map cE) ^ (k + 1) := by
      have : x - iF z = -(iF z - x) := by ring
      rw [this]; exact neg_mem hdiff
    have hQ_pow : ((G.I.map cE) ^ (k + 1)).map (Q.phi ℓ) ≤ (G.I.map cE) ^ (k + 1) := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hQ_I_le (k + 1)
    have hE_pow : ((G.I.map cE) ^ (k + 1)).map (envelopeAdams N U hc ℓ) ≤ (G.I.map cE) ^ (k + 1) := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hE_I_le (k + 1)
    have hrewrite : Q.phi ℓ x - envelopeAdams N U hc ℓ x =
        Q.phi ℓ (x - iF z) - envelopeAdams N U hc ℓ (x - iF z) := by
      rw [map_sub, map_sub, hF z]; ring
    change Q.phi ℓ x - envelopeAdams N U hc ℓ x ∈ JC ^ (k + 1)
    rw [hJmap, hrewrite]
    exact sub_mem (hQ_pow (Ideal.mem_map_of_mem _ hdiff')) (hE_pow (Ideal.mem_map_of_mem _ hdiff'))

private theorem envelopePrism_canonicalDelta_primeFractions (hc : U.GlobalCompatible)
    (p : Nat.Primes) {t : Localization (N.primeDenoms P p)} (ht : t ∈ N.primeFractions L U.K p) :
    let Q := U.envelopePrism N hc
    let F := N.fractions L U.K
    have htF : N.includeLocalization p t ∈ F :=
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, t, ht, rfl⟩)
    have hδF : N.includeLocalization p ((N.localizedDelta L p).delta t) ∈ F :=
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, (N.localizedDelta L p).delta t,
        delta_mem_primeFractions N U p ht, rfl⟩)
    canonicalDelta Q.lambda p (N.toEnvelope L U.K ⟨N.includeLocalization p t, htF⟩) =
      N.toEnvelope L U.K ⟨N.includeLocalization p ((N.localizedDelta L p).delta t), hδF⟩ := by
  intro Q F htF hδF
  have : IsAddTorsionFree A := isAddTorsionFree_of_normalization N
  have : IsAddTorsionFree E := isAddTorsionFree_of_flat (U.envelope_flat N)
  apply (isRegular_natCast_of_isAddTorsionFree (R := E) p.property.ne_zero).left
  dsimp only
  have h1 : (p.val : E) * canonicalDelta Q.lambda p (N.toEnvelope L U.K ⟨N.includeLocalization p t, htF⟩) =
      Q.phi p (N.toEnvelope L U.K ⟨N.includeLocalization p t, htF⟩) -
        (N.toEnvelope L U.K ⟨N.includeLocalization p t, htF⟩) ^ p.val := by
    have h := adams_eq_pow_add_delta Q.lambda Q.special p
      (N.toEnvelope L U.K ⟨N.includeLocalization p t, htF⟩)
    rw [GlobalPrism.phi, Q.special.coe_adamsRingHom]
    linear_combination -h
  rw [h1, envelopePrism_phi_eq N U hc p, envelopeAdams_toEnvelope, ← map_pow, ← map_sub,
    ← map_natCast (N.toEnvelope L U.K), ← map_mul]
  congr 1
  apply Subtype.ext
  change locAdams N U hc p (N.includeLocalization p t) - (N.includeLocalization p t) ^ p.val =
    (p.val : Localization (N.allDenoms P)) *
      N.includeLocalization p ((N.localizedDelta L p).delta t)
  rw [← includeLocalization_primeLocAdams, primeLocAdams_self_eq_frobenius,
    @DeltaRing.frobenius_apply p.val (Localization (N.primeDenoms P p)) _ _ (N.localizedDelta L p),
    map_add, map_pow, map_mul, map_natCast, add_sub_cancel_left]

private theorem dvd_canonicalDelta_of_principal (N : Normalization G) (ℓ : Nat.Primes) {h : A}
    (hspan : G.I = Ideal.span {h}) : h ∣ canonicalDelta G.lambda ℓ h := by
  have hphi_mem : G.phi ℓ h ∈ G.I :=
    N.adams_I ℓ.val ℓ.property.ne_zero (Ideal.mem_map_of_mem _ (hspan ▸ Ideal.mem_span_singleton_self h))
  have hmk0 : Ideal.Quotient.mk G.I (G.phi ℓ h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hphi_mem
  rw [GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special ℓ h,
    map_add, map_pow, map_mul] at hmk0
  have hh0 : Ideal.Quotient.mk G.I h = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hspan ▸ Ideal.mem_span_singleton_self h)
  rw [hh0, zero_pow ℓ.property.ne_zero, zero_add] at hmk0
  have hδ0 : Ideal.Quotient.mk G.I (canonicalDelta G.lambda ℓ h) = 0 :=
    N.torsionFree.eq_of_nsmul_eq_nsmul_of_addCommute ℓ.property.ne_zero (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul, smul_zero, map_natCast] using hmk0)
  exact Ideal.mem_span_singleton.mp (hspan ▸ Ideal.Quotient.eq_zero_iff_mem.mp hδ0)

private theorem evaluation_sigma_ι (p : Nat.Primes) (x : U.formalFactor N p) :
    U.evaluation N ((Sigma.ι (U.formalFactor N) p).hom x) =
      (U.factorEval_exists N p).exists.choose x := by
  have hcomp : Sigma.ι (U.formalFactor N) p ≫
      Sigma.desc (f := U.formalFactor N) (fun q =>
        (CommAlgCat.ofHom ((U.factorEval_exists N q).exists.choose) :
          _ ⟶ CommAlgCat.of P (N.fractions L U.K))) =
      CommAlgCat.ofHom ((U.factorEval_exists N p).exists.choose) :=
    Sigma.ι_comp_desc _ p
  exact congrArg (fun m : U.formalFactor N p ⟶ CommAlgCat.of P (N.fractions L U.K) => m.hom x) hcomp

private theorem envelopeModEquiv_exists (n : ℕ) :
    let IU : Ideal (U.formalTensor N) :=
      (G.I.map (algebraMap A P)).map (algebraMap P (U.formalTensor N))
    let IE : Ideal E := G.I.map cE
    ∃ e : (U.formalTensor N ⧸ IU ^ (n + 1)) ≃+* (E ⧸ IE ^ (n + 1)),
      ∀ u : U.formalTensor N, e (Ideal.Quotient.mk (IU ^ (n + 1)) u) =
        Ideal.Quotient.mk (IE ^ (n + 1)) (N.toEnvelope L U.K (U.evaluation N u)) := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  obtain ⟨eEval, heEval⟩ := U.evaluation_mod_I N m
  obtain ⟨eComp, heComp⟩ := U.completion_mod_I N m
  let IU : Ideal (U.formalTensor N) :=
    (G.I.map (algebraMap A P)).map (algebraMap P (U.formalTensor N))
  have hpowU : IU ^ (n + 1) = IU ^ m.val := rfl
  let eEqU : (U.formalTensor N ⧸ IU ^ (n + 1)) ≃+* (U.formalTensor N ⧸ IU ^ m.val) :=
    (Ideal.quotientEquivAlgOfEq ℤ hpowU).toRingEquiv
  have hJmap : (N.fractionIdeal L U.K).map (N.toEnvelope L U.K).toRingHom = G.I.map cE := by
    change ((G.I.map (algebraMap A P)).map (algebraMap P (N.fractions L U.K))).map
      (N.toEnvelope L U.K).toRingHom = _
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
  have hpowE : ((N.fractionIdeal L U.K).map (N.toEnvelope L U.K).toRingHom) ^ m.val =
      (G.I.map cE) ^ (n + 1) := by rw [hJmap]; rfl
  let eEq : (E ⧸ ((N.fractionIdeal L U.K).map (N.toEnvelope L U.K).toRingHom) ^ m.val) ≃+*
      (E ⧸ (G.I.map cE) ^ (n + 1)) :=
    (Ideal.quotientEquivAlgOfEq ℤ hpowE).toRingEquiv
  refine ⟨((eEqU.trans eEval).trans eComp).trans eEq, fun u => ?_⟩
  have heEqU : eEqU (Ideal.Quotient.mk (IU ^ (n + 1)) u) = Ideal.Quotient.mk (IU ^ m.val) u :=
    Ideal.quotientEquivAlgOfEq_mk ℤ hpowU u
  change eEq (eComp (eEval (eEqU (Ideal.Quotient.mk (IU ^ (n + 1)) u)))) = _
  rw [heEqU, heEval u, heComp (U.evaluation N u)]
  exact Ideal.quotientEquivAlgOfEq_mk ℤ hpowE _

private theorem formalTensor_desc_to_target (f : P →+* B)
    (b_p : ∀ p : Nat.Primes,
      let _ : Algebra P B := f.toAlgebra
      U.formalFactor N p →ₐ[P] B) :
    let _ : Algebra P B := f.toAlgebra
    ∃ bU : U.formalTensor N →ₐ[P] B,
      ∀ p : Nat.Primes, ∀ x : U.formalFactor N p,
        bU ((Sigma.ι (U.formalFactor N) p).hom x) = b_p p x := by
  let _ : Algebra P B := f.toAlgebra
  let ev : MvPolynomial (Σ p : Nat.Primes, U.formalFactor N p) P →ₐ[P] B :=
    MvPolynomial.aeval fun ⟨p, x⟩ => b_p p x
  let I0 : Ideal (MvPolynomial (Σ p : Nat.Primes, U.formalFactor N p) P) :=
    RingHom.ker ev.toRingHom
  let Q0 := MvPolynomial (Σ p : Nat.Primes, U.formalFactor N p) P ⧸ I0
  let j : Q0 →ₐ[P] B := Ideal.Quotient.liftₐ I0 ev fun _ hx => hx
  have hj_inj : Function.Injective j := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    show ev (a - b) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  let bp' (p : Nat.Primes) : U.formalFactor N p →ₐ[P] Q0 :=
    { toFun := fun x => Ideal.Quotient.mk I0 (MvPolynomial.X ⟨p, x⟩)
      map_one' := hj_inj (by
        change ev (MvPolynomial.X ⟨p, 1⟩) = j 1
        rw [map_one, MvPolynomial.aeval_X]
        exact map_one (b_p p))
      map_mul' := fun x y => hj_inj (by
        change ev (MvPolynomial.X ⟨p, x * y⟩) =
          j (Ideal.Quotient.mk I0 (MvPolynomial.X ⟨p, x⟩) * Ideal.Quotient.mk I0 (MvPolynomial.X ⟨p, y⟩))
        rw [map_mul, MvPolynomial.aeval_X]
        change b_p p (x * y) = ev (MvPolynomial.X ⟨p, x⟩) * ev (MvPolynomial.X ⟨p, y⟩)
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact map_mul (b_p p) x y)
      map_zero' := hj_inj (by
        change ev (MvPolynomial.X ⟨p, 0⟩) = j 0
        rw [map_zero, MvPolynomial.aeval_X]
        exact map_zero (b_p p))
      map_add' := fun x y => hj_inj (by
        change ev (MvPolynomial.X ⟨p, x + y⟩) =
          j (Ideal.Quotient.mk I0 (MvPolynomial.X ⟨p, x⟩) + Ideal.Quotient.mk I0 (MvPolynomial.X ⟨p, y⟩))
        rw [map_add, MvPolynomial.aeval_X]
        change b_p p (x + y) = ev (MvPolynomial.X ⟨p, x⟩) + ev (MvPolynomial.X ⟨p, y⟩)
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact map_add (b_p p) x y)
      commutes' := fun r => hj_inj (by
        change ev (MvPolynomial.X ⟨p, algebraMap P _ r⟩) = j (algebraMap P Q0 r)
        rw [MvPolynomial.aeval_X, j.commutes]
        exact (b_p p).commutes r) }
  let descQ0 : U.formalTensor N ⟶ CommAlgCat.of P Q0 :=
    Sigma.desc (f := U.formalFactor N) fun p => CommAlgCat.ofHom (bp' p)
  refine ⟨j.comp descQ0.hom, fun p x => ?_⟩
  have hcomp : Sigma.ι (U.formalFactor N) p ≫ descQ0 = CommAlgCat.ofHom (bp' p) :=
    Sigma.ι_comp_desc _ p
  have h1 : descQ0.hom ((Sigma.ι (U.formalFactor N) p).hom x) = bp' p x :=
    congrArg (fun m : U.formalFactor N p ⟶ CommAlgCat.of P Q0 => m.hom x) hcomp
  change j (descQ0.hom ((Sigma.ι (U.formalFactor N) p).hom x)) = b_p p x
  rw [h1]
  change ev (MvPolynomial.X ⟨p, x⟩) = b_p p x
  exact MvPolynomial.aeval_X _ _

private theorem delta_map_subring {R S : Type*} [CommRing R] [CommRing S]
    {l : ℕ} [Fact l.Prime] [DeltaRing l R] [DeltaRing l S] (φ : R →+* S) :
    ∃ T : Subring R, ∀ x : R, x ∈ T ↔ φ (DeltaRing.delta l x) = DeltaRing.delta l (φ x) := by
  refine ⟨{
    carrier := {x | φ (DeltaRing.delta l x) = DeltaRing.delta l (φ x)}
    zero_mem' := by
      show φ (DeltaRing.delta l 0) = DeltaRing.delta l (φ 0)
      rw [DeltaRing.delta_zero, map_zero, DeltaRing.delta_zero]
    one_mem' := by
      show φ (DeltaRing.delta l 1) = DeltaRing.delta l (φ 1)
      rw [DeltaRing.delta_one, map_zero, map_one, DeltaRing.delta_one]
    add_mem' := fun {a b} ha hb => by
      change φ (DeltaRing.delta l a) = DeltaRing.delta l (φ a) at ha
      change φ (DeltaRing.delta l b) = DeltaRing.delta l (φ b) at hb
      show φ (DeltaRing.delta l (a + b)) = DeltaRing.delta l (φ (a + b))
      rw [DeltaRing.delta_add, map_add, map_add, DeltaRing.map_addCorrection, ha, hb,
        map_add, DeltaRing.delta_add]
    neg_mem' := fun {a} ha => by
      change φ (DeltaRing.delta l a) = DeltaRing.delta l (φ a) at ha
      show φ (DeltaRing.delta l (-a)) = DeltaRing.delta l (φ (-a))
      have h1 : DeltaRing.delta l (a + -a) = 0 := by rw [add_neg_cancel, DeltaRing.delta_zero]
      rw [DeltaRing.delta_add] at h1
      have h2 : DeltaRing.delta l (φ a + φ (-a)) = 0 := by
        rw [← map_add, add_neg_cancel, map_zero, DeltaRing.delta_zero]
      rw [DeltaRing.delta_add] at h2
      have h1' := congrArg φ h1
      rw [map_add, map_add, map_zero, ha, DeltaRing.map_addCorrection] at h1'
      linear_combination h1' - h2
    mul_mem' := fun {a b} ha hb => by
      change φ (DeltaRing.delta l a) = DeltaRing.delta l (φ a) at ha
      change φ (DeltaRing.delta l b) = DeltaRing.delta l (φ b) at hb
      show φ (DeltaRing.delta l (a * b)) = DeltaRing.delta l (φ (a * b))
      rw [DeltaRing.delta_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        map_pow, map_pow, map_natCast, ha, hb, map_mul, DeltaRing.delta_mul] },
    fun _ => Iff.rfl⟩

private theorem preLambdaHom_map_canonicalDelta {R S : Type*} [CommRing R] [CommRing S]
    {Λ₁ : PreLambdaStructure R} {Λ₂ : PreLambdaStructure S} (φ : PreLambdaHom Λ₁ Λ₂) (p : Nat.Primes)
    (x : R) : φ (canonicalDelta Λ₁ p x) = canonicalDelta Λ₂ p (φ x) :=
  φ.map_aeval_lambda x (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose

end GlobalRestrictionHelpers

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. Restriction along ι gives the natural
bijection (2.1.7). The left maps respect the base and every I-adic
precision, and the right maps carry K into N(B). The formula on maps
also specifies naturality under postcomposition in the target. -/
theorem global_restriction (hc : U.GlobalCompatible) (M : LambdaAlgebra G B)
    (hB : IsAdicComplete G.I B) (hd : ∀ p, IsLeftRegular (algebraMap A B (N.d p))) :
    let Q := U.envelopePrism N hc
    ∃ e : {g : PreLambdaHom Q.lambda M.lambda //
        g.toRingHom.comp cE = algebraMap A B ∧ ∀ b : ℕ,
          (G.I ^ b).map cE ≤ ((G.I ^ b).map (algebraMap A B)).comap g.toRingHom} ≃
      {f : PreLambdaHom L.lambda M.lambda //
        f.toRingHom.comp (algebraMap A P) = algebraMap A B ∧
        U.K ≤ M.divisibilityIdeal.comap f.toRingHom},
      ∀ g, (e g).val.toRingHom = g.val.toRingHom.comp ι := by
  let Q := U.envelopePrism N hc
  let F := N.fractions L U.K
  let J := N.fractionIdeal L U.K
  let iF : F →ₐ[P] E := N.toEnvelope L U.K
  let IB : Ideal B := G.I.map (algebraMap A B)
  have hIB_comp : IsAdicComplete IB B :=
    (IsAdicComplete.map_algebraMap_iff (R := A) (S := B) (M := B) (I := G.I)).mpr hB
  have hQ_lam : ∀ n x, Q.lambda.lambda n (ι x) = ι (L.lambda.lambda n x) :=
    (envelopePrism_spec N U hc).2.2.2
  have hJmap : J.map iF.toRingHom = G.I.map cE := by
    change ((G.I.map (algebraMap A P)).map (algebraMap P F)).map iF.toRingHom = _
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
  -- Forward map: restriction along ι
  let toFun : {g : PreLambdaHom Q.lambda M.lambda //
      g.toRingHom.comp cE = algebraMap A B ∧ ∀ b : ℕ,
        (G.I ^ b).map cE ≤ ((G.I ^ b).map (algebraMap A B)).comap g.toRingHom} →
    {f : PreLambdaHom L.lambda M.lambda //
      f.toRingHom.comp (algebraMap A P) = algebraMap A B ∧
      U.K ≤ M.divisibilityIdeal.comap f.toRingHom} := fun ⟨g, hgA, _⟩ =>
    let f : PreLambdaHom L.lambda M.lambda :=
      { toRingHom := g.toRingHom.comp ι
        map_lambda' := fun n x => by
          change g (ι (L.lambda.lambda n x)) = M.lambda.lambda n (g (ι x))
          rw [← hQ_lam n x, g.map_lambda] }
    ⟨f, by rw [RingHom.comp_assoc]; exact hgA, fun x hx => by
      simp only [Ideal.mem_comap, LambdaAlgebra.divisibilityIdeal, Ideal.mem_iInf]
      intro p
      have hfrac_mem : N.fraction L p x ∈ N.primeFractions L U.K p :=
        fraction_mem_primeFractions N U p hx
      have hzF : N.includeLocalization p (N.fraction L p x) ∈ F :=
        Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, N.fraction L p x, hfrac_mem, rfl⟩)
      let z : F := ⟨N.includeLocalization p (N.fraction L p x), hzF⟩
      have hmul_E : cE (N.d p) * iF z = ι (L.lambda.adams p.val x) := by
        have hmul_F : algebraMap P F (algebraMap A P (N.d p)) * z =
            algebraMap P F (L.lambda.adams p.val x) := by
          apply Subtype.ext
          change algebraMap P (Localization (N.allDenoms P)) (algebraMap A P (N.d p)) *
              N.includeLocalization p (N.fraction L p x) =
            algebraMap P _ (L.lambda.adams p.val x)
          have hspec : algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P (N.d p)) *
              N.fraction L p x = algebraMap P _ (L.lambda.adams p.val x) := by
            rw [Normalization.fraction, Localization.mk_eq_mk']
            exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P p)) _ _
          have h1 := congrArg (N.includeLocalization p) hspec
          rw [map_mul, Normalization.includeLocalization,
            IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq (N.primeDenoms_le p),
            RingHom.id_apply, RingHom.id_apply] at h1
          exact h1
        have := congrArg iF hmul_F
        rw [map_mul, iF.commutes, iF.commutes] at this
        exact this
      have hg_mul := congrArg g hmul_E
      rw [map_mul] at hg_mul
      have hgcE : g (cE (N.d p)) = algebraMap A B (N.d p) := RingHom.congr_fun hgA (N.d p)
      have hgad : g (ι (L.lambda.adams p.val x)) = M.lambda.adams p.val (f x) := by
        change f (L.lambda.adams p.val x) = M.lambda.adams p.val (f x)
        exact f.map_adams p.val x
      rw [hgcE, hgad] at hg_mul
      change M.special.adamsRingHom p.property.ne_zero (f x) ∈ (G.J p).map (algebraMap A B)
      rw [M.special.coe_adamsRingHom, ← hg_mul, ← N.generates p, Ideal.map_span, Set.image_singleton]
      exact Ideal.mem_span_singleton.mpr ⟨g (iF z), rfl⟩⟩
  -- Backward map: construct b : E →+* B and prove it is a PreLambdaHom
  have hinv : ∀ f : {f : PreLambdaHom L.lambda M.lambda //
      f.toRingHom.comp (algebraMap A P) = algebraMap A B ∧
      U.K ≤ M.divisibilityIdeal.comap f.toRingHom},
      ∃ g : {g : PreLambdaHom Q.lambda M.lambda //
        g.toRingHom.comp cE = algebraMap A B ∧ ∀ b : ℕ,
          (G.I ^ b).map cE ≤ ((G.I ^ b).map (algebraMap A B)).comap g.toRingHom},
        toFun g = f := by
    rintro ⟨f, hfA, hfK⟩
    let _ : Algebra P B := f.toRingHom.toAlgebra
    -- Step 1: primewise δ_p-maps b_p : U.formalFactor N p →ₐ[P] B
    let δB : ∀ p : Nat.Primes, DeltaRing p.val B :=
      fun p => (canonicalDelta_isDeltaRing M.lambda M.special p).choose
    have hδB (p : Nat.Primes) (y : B) : (δB p).delta y = canonicalDelta M.lambda p y :=
      congrFun (canonicalDelta_isDeltaRing M.lambda M.special p).choose_spec y
    let δQ : ∀ p : Nat.Primes, DeltaRing p.val E :=
      fun p => (canonicalDelta_isDeltaRing Q.lambda Q.special p).choose
    have hδQ (p : Nat.Primes) (y : E) : (δQ p).delta y = canonicalDelta Q.lambda p y :=
      congrFun (canonicalDelta_isDeltaRing Q.lambda Q.special p).choose_spec y
    have hsol_exists (p : Nat.Primes) (i : Fin U.equations.length) :
        ∃ y : B, algebraMap A B (N.d p) * y = f (L.lambda.adams p.val (U.equations.get i)) := by
      have hmemK : U.equations.get i ∈ U.K := by
        rw [AdamsPresentation.K, U.kernel]
        exact (le_sup_right : Ideal.span _ ≤ _) (Ideal.subset_span (List.get_mem U.equations i))
      have hdiv := hfK hmemK
      simp only [Ideal.mem_comap, LambdaAlgebra.divisibilityIdeal, Ideal.mem_iInf] at hdiv
      have hp := hdiv p
      rw [M.special.coe_adamsRingHom, ← N.generates p, Ideal.map_span, Set.image_singleton] at hp
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hp
      refine ⟨y, ?_⟩
      have had : f.toRingHom (L.lambda.adams p.val (U.equations.get i)) =
          M.lambda.adams p.val (f.toRingHom (U.equations.get i)) :=
        f.map_adams p.val (U.equations.get i)
      exact hy.symm.trans had.symm
    let sol (p : Nat.Primes) (i : Fin U.equations.length) : B := (hsol_exists p i).choose
    have hsol (p : Nat.Primes) (i : Fin U.equations.length) :
        algebraMap A B (N.d p) * sol p i = f (L.lambda.adams p.val (U.equations.get i)) :=
      (hsol_exists p i).choose_spec
    -- Build b_p via deltaStabilizationLiftEquiv
    have hbp_exists (p : Nat.Primes) :
        ∃ bp : U.formalFactor N p →ₐ[P] B,
          ∀ (i : Fin U.equations.length) (j : ℕ),
            bp (U.formalVariable N p i j) = (canonicalDelta M.lambda p)^[j] (sol p i) := by
      have : Fact p.val.Prime := ⟨p.property⟩
      let _ : DeltaRing p.val (MvPolynomial (Fin U.equations.length × ℕ) P) :=
        (U.freeDelta_exists p).exists.choose
      let _ : DeltaRing p.val B := δB p
      have hfreeC := (U.freeDelta_exists p).exists.choose_spec.1
      have hfreeX := (U.freeDelta_exists p).exists.choose_spec.2
      let φp : MvPolynomial (Fin U.equations.length × ℕ) P →+* B :=
        MvPolynomial.eval₂Hom f.toRingHom fun ⟨i, j⟩ => (canonicalDelta M.lambda p)^[j] (sol p i)
      have hφp_delta : DeltaRing.IsDeltaMap p.val φp := by
        obtain ⟨T, hT⟩ := delta_map_subring (l := p.val) φp
        refine ⟨fun w => ?_⟩
        rw [← hT]
        induction w using MvPolynomial.induction_on with
        | C r =>
          rw [hT, hfreeC r]
          show φp (MvPolynomial.C (canonicalDelta L.lambda p r)) = (δB p).delta (φp (MvPolynomial.C r))
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, hδB p]
          exact preLambdaHom_map_canonicalDelta f p r
        | add a b ha hb => exact T.add_mem ha hb
        | mul_X a v ha =>
          refine T.mul_mem ha ?_
          rcases v with ⟨i, j⟩
          rw [hT, hfreeX i j]
          show φp (MvPolynomial.X (i, j + 1)) = (δB p).delta (φp (MvPolynomial.X (i, j)))
          rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', hδB p]
          exact Function.iterate_succ_apply' (canonicalDelta M.lambda p) j (sol p i)
      let rel : Ideal (MvPolynomial (Fin U.equations.length × ℕ) P) :=
        Ideal.span (Set.range fun i : Fin U.equations.length =>
          MvPolynomial.C (algebraMap A P (N.d p)) * MvPolynomial.X (i, 0) -
            MvPolynomial.C (L.lambda.adams p.val (U.equations.get i)))
      have hrel : rel ≤ RingHom.ker φp := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul,
          MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
        change f (algebraMap A P (N.d p)) * sol p i -
          f (L.lambda.adams p.val (U.equations.get i)) = 0
        have hfa : f (algebraMap A P (N.d p)) = algebraMap A B (N.d p) :=
          RingHom.congr_fun hfA (N.d p)
        rw [hfa, hsol p i, sub_self]
      let liftR : (MvPolynomial (Fin U.equations.length × ℕ) P ⧸
          DeltaRing.deltaStabilization p.val rel) →+* B :=
        ((DeltaRing.deltaStabilizationLiftEquiv rel B).symm ⟨φp, hφp_delta, hrel⟩).val
      let bp : U.formalFactor N p →ₐ[P] B :=
        { liftR with
          commutes' := fun r => by
            change liftR (Ideal.Quotient.mk _ (MvPolynomial.C r)) = f r
            rw [DeltaRing.deltaStabilizationLiftEquiv_symm_apply_mk]
            exact MvPolynomial.eval₂Hom_C f.toRingHom _ r }
      refine ⟨bp, fun i j => ?_⟩
      change liftR (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))) = _
      rw [DeltaRing.deltaStabilizationLiftEquiv_symm_apply_mk]
      exact MvPolynomial.eval₂Hom_X' f.toRingHom _ (i, j)
    let bp (p : Nat.Primes) : U.formalFactor N p →ₐ[P] B := (hbp_exists p).choose
    have hbp (p : Nat.Primes) (i : Fin U.equations.length) (j : ℕ) :
        bp p (U.formalVariable N p i j) = (canonicalDelta M.lambda p)^[j] (sol p i) :=
      (hbp_exists p).choose_spec i j
    -- Step 2: descend to U.formalTensor N →ₐ[P] B across universes
    obtain ⟨bU, hbU⟩ := formalTensor_desc_to_target N U f.toRingHom bp
    -- Step 3: descend to b : E →ₐ[P] B via envelopeModEquiv_exists and liftAlgHomSucc
    let IU : Ideal (U.formalTensor N) :=
      (G.I.map (algebraMap A P)).map (algebraMap P (U.formalTensor N))
    let IE : Ideal E := G.I.map cE
    have hbU_I : IU ≤ IB.comap bU.toRingHom := by
      simp only [IU, Ideal.map_le_iff_le_comap]
      intro a ha
      change bU (algebraMap P (U.formalTensor N) (algebraMap A P a)) ∈ IB
      rw [bU.commutes]
      have hfa : f (algebraMap A P a) = algebraMap A B a := RingHom.congr_fun hfA a
      change f (algebraMap A P a) ∈ G.I.map (algebraMap A B)
      rw [hfa]
      exact Ideal.mem_map_of_mem _ ha
    let qU (n : ℕ) : U.formalTensor N ⧸ IU ^ (n + 1) →+* B ⧸ IB ^ (n + 1) :=
      Ideal.quotientMap (IB ^ (n + 1)) bU.toRingHom
        ((Ideal.pow_right_mono hbU_I (n + 1)).trans (Ideal.le_comap_pow bU.toRingHom (n + 1)))
    let bMod (n : ℕ) : E →ₐ[P] B ⧸ IB ^ (n + 1) :=
      let eMod := (envelopeModEquiv_exists N U n).choose
      let qE : E →+* B ⧸ IB ^ (n + 1) :=
        (qU n).comp (eMod.symm.toRingHom.comp (Ideal.Quotient.mk (IE ^ (n + 1))))
      { qE with
        commutes' := fun r => by
          have he := (envelopeModEquiv_exists N U n).choose_spec (algebraMap P (U.formalTensor N) r)
          rw [(U.evaluation N).commutes, iF.commutes] at he
          change qU n (eMod.symm (Ideal.Quotient.mk (IE ^ (n + 1)) (ι r))) =
            Ideal.Quotient.mk (IB ^ (n + 1)) (f r)
          rw [← he, eMod.symm_apply_apply, Ideal.quotientMap_mk]
          exact congrArg (Ideal.Quotient.mk (IB ^ (n + 1))) (bU.commutes r) }
    have hbMod_eval (n : ℕ) (u : U.formalTensor N) :
        bMod n (iF (U.evaluation N u)) = Ideal.Quotient.mk (IB ^ (n + 1)) (bU u) := by
      have he := (envelopeModEquiv_exists N U n).choose_spec u
      change qU n ((envelopeModEquiv_exists N U n).choose.symm
            (Ideal.Quotient.mk (IE ^ (n + 1)) (iF (U.evaluation N u)))) = _
      rw [← he, (envelopeModEquiv_exists N U n).choose.symm_apply_apply, Ideal.quotientMap_mk]
      rfl
    have hbMod_compat : ∀ {m n : ℕ} (h : m ≤ n),
        (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right (I := IB) (Nat.succ_le_succ h))).comp
          (bMod n) = bMod m := by
      intro m n hmn
      ext x
      let eModN := (envelopeModEquiv_exists N U n).choose
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
        (eModN.symm (Ideal.Quotient.mk (IE ^ (n + 1)) x))
      have hx_eq : Ideal.Quotient.mk (IE ^ (n + 1)) x =
          Ideal.Quotient.mk (IE ^ (n + 1)) (iF (U.evaluation N u)) := by
        have h1 := congrArg eModN hu
        rw [eModN.apply_symm_apply, (envelopeModEquiv_exists N U n).choose_spec u] at h1
        exact h1.symm
      have hx_eq_m : Ideal.Quotient.mk (IE ^ (m + 1)) x =
          Ideal.Quotient.mk (IE ^ (m + 1)) (iF (U.evaluation N u)) := by
        have hfac := congrArg (Ideal.Quotient.factor
          (Ideal.pow_le_pow_right (I := IE) (Nat.succ_le_succ hmn))) hx_eq
        simpa only [Ideal.Quotient.factor_mk] using hfac
      have hn : bMod n x = bMod n (iF (U.evaluation N u)) := by
        change qU n (eModN.symm (Ideal.Quotient.mk (IE ^ (n + 1)) x)) =
          qU n (eModN.symm (Ideal.Quotient.mk (IE ^ (n + 1)) (iF (U.evaluation N u))))
        rw [hx_eq]
      have hm : bMod m x = bMod m (iF (U.evaluation N u)) := by
        change qU m ((envelopeModEquiv_exists N U m).choose.symm
            (Ideal.Quotient.mk (IE ^ (m + 1)) x)) =
          qU m ((envelopeModEquiv_exists N U m).choose.symm
            (Ideal.Quotient.mk (IE ^ (m + 1)) (iF (U.evaluation N u))))
        rw [hx_eq_m]
      simp only [AlgHom.comp_apply, hn, hm, hbMod_eval]
      exact Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (I := IB) (Nat.succ_le_succ hmn)) (bU u)
    let b : E →ₐ[P] B := IsAdicComplete.liftAlgHomSucc IB bMod hbMod_compat
    have hb_mk (n : ℕ) (x : E) : Ideal.Quotient.mk (IB ^ (n + 1)) (b x) = bMod n x :=
      IsAdicComplete.mk_liftAlgHomSucc IB bMod hbMod_compat n x
    have hb_eval (u : U.formalTensor N) : b (iF (U.evaluation N u)) = bU u := by
      suffices h0 : b (iF (U.evaluation N u)) - bU u = 0 from sub_eq_zero.mp h0
      apply hIB_comp.toIsHausdorff.haus'
      intro n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      cases n with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ k =>
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hb_mk k, hbMod_eval k u, sub_self]
    have hb_P (r : P) : b (ι r) = f r := b.commutes r
    have hb_A (a : A) : b (cE a) = algebraMap A B a := by
      simp only [RingHom.comp_apply]
      rw [hb_P]
      exact RingHom.congr_fun hfA a
    have hb_I (k : ℕ) : (G.I ^ k).map cE ≤ ((G.I ^ k).map (algebraMap A B)).comap b.toRingHom := by
      cases k with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.map_top, Ideal.comap_top]
      | succ n =>
        rw [Ideal.map_pow, Ideal.map_pow]
        intro x hx
        change b x ∈ IB ^ (n + 1)
        rw [← Ideal.Quotient.eq_zero_iff_mem, hb_mk n x]
        have hx0 : Ideal.Quotient.mk (IE ^ (n + 1)) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hx
        change qU n ((envelopeModEquiv_exists N U n).choose.symm
          (Ideal.Quotient.mk (IE ^ (n + 1)) x)) = 0
        rw [hx0, map_zero, map_zero]
    -- Step 4a: b commutes with δ_p on iF (inc_p t) for all t ∈ N.primeFractions L U.K p
    have hb_delta_self (p : Nat.Primes) {t : Localization (N.primeDenoms P p)}
        (ht : t ∈ N.primeFractions L U.K p) :
        have htF : N.includeLocalization p t ∈ F :=
          Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, t, ht, rfl⟩)
        b (canonicalDelta Q.lambda p (iF ⟨N.includeLocalization p t, htF⟩)) =
          canonicalDelta M.lambda p (b (iF ⟨N.includeLocalization p t, htF⟩)) := by
      have : Fact p.val.Prime := ⟨p.property⟩
      let _ : DeltaRing p.val E := δQ p
      let _ : DeltaRing p.val B := δB p
      obtain ⟨T, hT⟩ := delta_map_subring (l := p.val) b.toRingHom
      have ht_gen : t ∈ Algebra.adjoin P
          {z | ∃ x ∈ U.equations, ∃ j : ℕ, ((N.localizedDelta L p).delta)^[j] (N.fraction L p x) = z} := by
        rwa [← U.primeFractions_equations N p]
      have hgen_sub : ∀ w (hw : w ∈ N.primeFractions L U.K p),
          iF ⟨N.includeLocalization p w,
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w, hw, rfl⟩)⟩ ∈ T := by
        intro w hw
        have hw' : w ∈ Algebra.adjoin P
            {z | ∃ x ∈ U.equations, ∃ j : ℕ, ((N.localizedDelta L p).delta)^[j] (N.fraction L p x) = z} := by
          rwa [← U.primeFractions_equations N p]
        refine Algebra.adjoin_induction
          (p := fun w hw' =>
            have hw : w ∈ N.primeFractions L U.K p := (U.primeFractions_equations N p).symm ▸ hw'
            iF ⟨N.includeLocalization p w,
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w, hw, rfl⟩)⟩ ∈ T)
          (fun z hz => ?_)
          (fun r => ?_)
          (fun x y hx hy ihx ihy => ?_)
          (fun x y hx hy ihx ihy => ?_)
          hw'
        · obtain ⟨x, hx_mem, j, rfl⟩ := hz
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx_mem
          subst hi
          let fp := (U.factorEval_exists N p).exists.choose
          have hfp_spec := (U.factorEval_exists N p).exists.choose_spec
          have hvar_eq (k : ℕ) :
              (fp (U.formalVariable N p i k)).val =
                N.includeLocalization p (((N.localizedDelta L p).delta)^[k]
                  (N.fraction L p (U.equations.get i))) := hfp_spec i k
          have heval_var (k : ℕ) :
              U.evaluation N ((CategoryTheory.Limits.Sigma.ι (U.formalFactor N) p).hom
                (U.formalVariable N p i k)) = fp (U.formalVariable N p i k) :=
            evaluation_sigma_ι N U p (U.formalVariable N p i k)
          have hb_var (k : ℕ) :
              b (iF (fp (U.formalVariable N p i k))) = (canonicalDelta M.lambda p)^[k] (sol p i) := by
            rw [← heval_var k]
            let u : U.formalTensor N :=
              (CategoryTheory.Limits.Sigma.ι (U.formalFactor N) p).hom (U.formalVariable N p i k)
            change b (iF (U.evaluation N u)) = _
            rw [hb_eval u]
            change bU ((CategoryTheory.Limits.Sigma.ι (U.formalFactor N) p).hom
              (U.formalVariable N p i k)) = _
            rw [hbU p, hbp p i k]
          have hw_mem : ((N.localizedDelta L p).delta)^[j] (N.fraction L p (U.equations.get i)) ∈
              N.primeFractions L U.K p := (U.primeFractions_equations N p).symm ▸
            Algebra.subset_adjoin ⟨U.equations.get i, List.get_mem _ i, j, rfl⟩
          have hwF : N.includeLocalization p (((N.localizedDelta L p).delta)^[j]
              (N.fraction L p (U.equations.get i))) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hw_mem, rfl⟩)
          have hsub_j : (⟨N.includeLocalization p (((N.localizedDelta L p).delta)^[j]
              (N.fraction L p (U.equations.get i))), hwF⟩ : F) = fp (U.formalVariable N p i j) :=
            Subtype.ext (hvar_eq j).symm
          have hsub_j1 : (⟨N.includeLocalization p ((N.localizedDelta L p).delta
              (((N.localizedDelta L p).delta)^[j] (N.fraction L p (U.equations.get i)))),
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, delta_mem_primeFractions N U p hw_mem, rfl⟩)⟩ : F) =
              fp (U.formalVariable N p i (j + 1)) := by
            apply Subtype.ext
            rw [hvar_eq (j + 1), Function.iterate_succ_apply']
          rw [hT, hδQ p, hδB p]
          change b (canonicalDelta Q.lambda p (iF ⟨N.includeLocalization p _, hwF⟩)) =
            canonicalDelta M.lambda p (b (iF ⟨N.includeLocalization p _, hwF⟩))
          rw [envelopePrism_canonicalDelta_primeFractions N U hc p hw_mem, hsub_j1, hsub_j,
            hb_var (j + 1), hb_var j, Function.iterate_succ_apply']
        · rw [hT, hδQ p, hδB p]
          have h1 : (⟨N.includeLocalization p (algebraMap P _ r),
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, algebraMap P _ r,
                Subalgebra.algebraMap_mem _ r, rfl⟩)⟩ : F) = algebraMap P F r := by
            apply Subtype.ext
            change N.includeLocalization p (algebraMap P _ r) = algebraMap P _ r
            rw [Normalization.includeLocalization, IsLocalization.map_eq (N.primeDenoms_le p),
              RingHom.id_apply]
          rw [h1, iF.commutes]
          change b (canonicalDelta Q.lambda p (ι r)) = canonicalDelta M.lambda p (b (ι r))
          let φLQ : PreLambdaHom L.lambda Q.lambda := ⟨ι, fun n y => (hQ_lam n y).symm⟩
          have hcd : canonicalDelta Q.lambda p (ι r) = ι (canonicalDelta L.lambda p r) :=
            (φLQ.map_aeval_lambda r (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose).symm
          rw [hcd, hb_P, hb_P]
          exact f.map_aeval_lambda r (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose
        · let hxF : N.includeLocalization p x ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x, (U.primeFractions_equations N p).symm ▸ hx, rfl⟩)
          let hyF : N.includeLocalization p y ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, y, (U.primeFractions_equations N p).symm ▸ hy, rfl⟩)
          let hxyF : N.includeLocalization p (x + y) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x + y,
              (U.primeFractions_equations N p).symm ▸ add_mem hx hy, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p x, hxF⟩
          let yE : E := iF ⟨N.includeLocalization p y, hyF⟩
          let xyE : E := iF ⟨N.includeLocalization p (x + y), hxyF⟩
          have hadd : xyE = xE + yE :=
            (congrArg iF (Subtype.ext (map_add (N.includeLocalization p) x y))).trans (map_add iF _ _)
          change xyE ∈ T
          rw [hadd]
          exact T.add_mem ihx ihy
        · let hxF : N.includeLocalization p x ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x, (U.primeFractions_equations N p).symm ▸ hx, rfl⟩)
          let hyF : N.includeLocalization p y ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, y, (U.primeFractions_equations N p).symm ▸ hy, rfl⟩)
          let hxyF : N.includeLocalization p (x * y) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x * y,
              (U.primeFractions_equations N p).symm ▸ mul_mem hx hy, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p x, hxF⟩
          let yE : E := iF ⟨N.includeLocalization p y, hyF⟩
          let xyE : E := iF ⟨N.includeLocalization p (x * y), hxyF⟩
          have hmul : xyE = xE * yE :=
            (congrArg iF (Subtype.ext (map_mul (N.includeLocalization p) x y))).trans (map_mul iF _ _)
          change xyE ∈ T
          rw [hmul]
          exact T.mul_mem ihx ihy
      have hmem := (hT _).mp (hgen_sub t ht)
      rw [hδQ p, hδB p] at hmem
      exact hmem
    -- Step 4b: b commutes with Q.phi ℓ on iF (inc_p t) for all ℓ, p, t ∈ primeFractions p
    have hb_phi_primeFractions (ℓ p : Nat.Primes) {t : Localization (N.primeDenoms P p)}
        (ht : t ∈ N.primeFractions L U.K p) :
        have htF : N.includeLocalization p t ∈ F :=
          Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, t, ht, rfl⟩)
        b (Q.phi ℓ (iF ⟨N.includeLocalization p t, htF⟩)) =
          M.lambda.adams ℓ.val (b (iF ⟨N.includeLocalization p t, htF⟩)) := by
      intro htF
      by_cases hℓp : ℓ = p
      · subst hℓp
        rw [GlobalPrism.phi, Q.special.coe_adamsRingHom, adams_eq_pow_add_delta Q.lambda Q.special ℓ,
          adams_eq_pow_add_delta M.lambda M.special ℓ, map_add, map_pow, map_mul, map_natCast,
          hb_delta_self ℓ ht]
      · have ht' : t ∈ Algebra.adjoin P
            {z | ∃ x ∈ U.equations, ∃ j : ℕ, ((N.localizedDelta L p).delta)^[j] (N.fraction L p x) = z} := by
          rwa [← U.primeFractions_equations N p]
        refine Algebra.adjoin_induction
          (p := fun w hw' =>
            b (Q.phi ℓ (iF ⟨N.includeLocalization p w,
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w,
                (U.primeFractions_equations N p).symm ▸ hw', rfl⟩)⟩)) =
              M.lambda.adams ℓ.val (b (iF ⟨N.includeLocalization p w,
                Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w,
                  (U.primeFractions_equations N p).symm ▸ hw', rfl⟩)⟩)))
          (fun z hz => ?_)
          (fun r => ?_)
          (fun x y hx hy ihx ihy => ?_)
          (fun x y hx hy ihx ihy => ?_)
          ht'
        · obtain ⟨x, hx_mem, j, rfl⟩ := hz
          have hxK : x ∈ U.K := by
            rw [AdamsPresentation.K, U.kernel]
            exact (le_sup_right : Ideal.span _ ≤ _) (Ideal.subset_span hx_mem)
          induction j with
          | zero =>
            have hw : N.fraction L p x ∈ N.primeFractions L U.K p :=
              fraction_mem_primeFractions N U p hxK
            have hwF : N.includeLocalization p (N.fraction L p x) ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hw, rfl⟩)
            let zE : E := iF ⟨N.includeLocalization p (N.fraction L p x), hwF⟩
            have hmul_E : cE (N.d p) * zE = ι (L.lambda.adams p.val x) := by
              have hmul_F : algebraMap P F (algebraMap A P (N.d p)) *
                  ⟨N.includeLocalization p (N.fraction L p x), hwF⟩ =
                  algebraMap P F (L.lambda.adams p.val x) := by
                apply Subtype.ext
                change algebraMap P (Localization (N.allDenoms P)) (algebraMap A P (N.d p)) *
                    N.includeLocalization p (N.fraction L p x) =
                  algebraMap P _ (L.lambda.adams p.val x)
                have hspec : algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P (N.d p)) *
                    N.fraction L p x = algebraMap P _ (L.lambda.adams p.val x) := by
                  rw [Normalization.fraction, Localization.mk_eq_mk']
                  exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P p)) _ _
                have h1 := congrArg (N.includeLocalization p) hspec
                rw [map_mul, Normalization.includeLocalization,
                  IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq (N.primeDenoms_le p),
                  RingHom.id_apply, RingHom.id_apply] at h1
                exact h1
              have := congrArg iF hmul_F
              rw [map_mul, iF.commutes, iF.commutes] at this
              exact this
            obtain ⟨u, hu⟩ := phi_d_eq_unit_mul_d N U hc ℓ p hℓp
            have hLHS : algebraMap A B (G.phi ℓ (N.d p)) * b (Q.phi ℓ zE) =
                f (L.lambda.adams ℓ.val (L.lambda.adams p.val x)) := by
              rw [← hb_A, ← envelopePrism_phi_algebraMap_A N U hc ℓ, ← map_mul, ← map_mul, hmul_E,
                envelopePrism_phi_algebraMap_P, hb_P, L.special.coe_adamsRingHom]
            have hRHS : algebraMap A B (G.phi ℓ (N.d p)) * M.lambda.adams ℓ.val (b zE) =
                f (L.lambda.adams ℓ.val (L.lambda.adams p.val x)) := by
              have hMA : algebraMap A B (G.phi ℓ (N.d p)) =
                  M.lambda.adams ℓ.val (algebraMap A B (N.d p)) := by
                let φAM : PreLambdaHom G.lambda M.lambda :=
                  ⟨algebraMap A B, fun n a => (M.map_lambda n a).symm⟩
                rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
                exact φAM.map_adams ℓ.val (N.d p)
              have hmul_M : M.lambda.adams ℓ.val (algebraMap A B (N.d p)) *
                  M.lambda.adams ℓ.val (b zE) =
                  M.lambda.adams ℓ.val (algebraMap A B (N.d p) * b zE) := by
                have h1 := congrFun (M.special.coe_adamsRingHom ℓ.property.ne_zero)
                  (algebraMap A B (N.d p))
                have h2 := congrFun (M.special.coe_adamsRingHom ℓ.property.ne_zero) (b zE)
                have h3 := congrFun (M.special.coe_adamsRingHom ℓ.property.ne_zero)
                  (algebraMap A B (N.d p) * b zE)
                rw [← h1, ← h2, ← h3, ← map_mul]
              have hmul_b : algebraMap A B (N.d p) * b zE = f (L.lambda.adams p.val x) := by
                rw [← hb_A, ← map_mul, hmul_E, hb_P]
              rw [hMA, hmul_M, hmul_b]
              exact (f.map_adams ℓ.val (L.lambda.adams p.val x)).symm
            have heq : algebraMap A B (G.phi ℓ (N.d p)) * b (Q.phi ℓ zE) =
                algebraMap A B (G.phi ℓ (N.d p)) * M.lambda.adams ℓ.val (b zE) :=
              hLHS.trans hRHS.symm
            rw [hu, map_mul, mul_assoc, mul_assoc] at heq
            exact hd p ((u.isUnit.map (algebraMap A B)).mul_left_cancel heq)
          | succ k ihk =>
            let w := ((N.localizedDelta L p).delta)^[k] (N.fraction L p x)
            have hw : w ∈ N.primeFractions L U.K p := (U.primeFractions_equations N p).symm ▸
              Algebra.subset_adjoin ⟨x, hx_mem, k, rfl⟩
            have hwF : N.includeLocalization p w ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w, hw, rfl⟩)
            have hδw : (N.localizedDelta L p).delta w ∈ N.primeFractions L U.K p :=
              delta_mem_primeFractions N U p hw
            have hδwF : N.includeLocalization p ((N.localizedDelta L p).delta w) ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hδw, rfl⟩)
            have hphi_w_mem : primeLocAdams N U hc ℓ p w ∈ N.primeFractions L U.K p :=
              primeLocAdams_mem_primeFractions N U hc ℓ p hw
            have hphi_wF : N.includeLocalization p (primeLocAdams N U hc ℓ p w) ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hphi_w_mem, rfl⟩)
            have hphi_eq_E : Q.phi ℓ (iF ⟨N.includeLocalization p w, hwF⟩) =
                iF ⟨N.includeLocalization p (primeLocAdams N U hc ℓ p w), hphi_wF⟩ := by
              rw [envelopePrism_phi_eq N U hc ℓ, envelopeAdams_toEnvelope]
              congr 1
              apply Subtype.ext
              exact (includeLocalization_primeLocAdams N U hc ℓ p w).symm
            have hw1F : N.includeLocalization p (((N.localizedDelta L p).delta)^[k + 1]
                (N.fraction L p x)) ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _,
                (U.primeFractions_equations N p).symm ▸
                  Algebra.subset_adjoin ⟨x, hx_mem, k + 1, rfl⟩, rfl⟩)
            let w1E : E := iF ⟨N.includeLocalization p (((N.localizedDelta L p).delta)^[k + 1]
              (N.fraction L p x)), hw1F⟩
            have hstep : w1E = canonicalDelta Q.lambda p (iF ⟨N.includeLocalization p w, hwF⟩) := by
              rw [envelopePrism_canonicalDelta_primeFractions N U hc p hw]
              exact congrArg iF (Subtype.ext (congrArg (N.includeLocalization p)
                (Function.iterate_succ_apply' (N.localizedDelta L p).delta k (N.fraction L p x))))
            change b (Q.phi ℓ w1E) = M.lambda.adams ℓ.val (b w1E)
            rw [hstep]
            calc b (Q.phi ℓ (canonicalDelta Q.lambda p (iF ⟨N.includeLocalization p w, hwF⟩)))
                = b (canonicalDelta Q.lambda p (Q.phi ℓ (iF ⟨N.includeLocalization p w, hwF⟩))) := by
                  rw [GlobalPrism.phi, Q.special.coe_adamsRingHom,
                    adams_canonicalDelta Q.lambda Q.special ℓ.property.ne_zero p]
              _ = canonicalDelta M.lambda p (b (Q.phi ℓ (iF ⟨N.includeLocalization p w, hwF⟩))) := by
                  rw [hphi_eq_E]
                  exact hb_delta_self p hphi_w_mem
              _ = canonicalDelta M.lambda p (M.lambda.adams ℓ.val (b (iF ⟨N.includeLocalization p w, hwF⟩))) := by
                  rw [ihk]
              _ = M.lambda.adams ℓ.val (canonicalDelta M.lambda p (b (iF ⟨N.includeLocalization p w, hwF⟩))) :=
                  (adams_canonicalDelta M.lambda M.special ℓ.property.ne_zero p _).symm
              _ = M.lambda.adams ℓ.val (b (canonicalDelta Q.lambda p (iF ⟨N.includeLocalization p w, hwF⟩))) := by
                  rw [hb_delta_self p hw]
        · let hrF : N.includeLocalization p (algebraMap P _ r) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, algebraMap P _ r,
              (U.primeFractions_equations N p).symm ▸ Subalgebra.algebraMap_mem _ r, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p (algebraMap P _ r), hrF⟩
          have hxE : xE = ι r := by
            have hsub : (⟨N.includeLocalization p (algebraMap P _ r), hrF⟩ : F) = algebraMap P F r := by
              apply Subtype.ext
              change N.includeLocalization p (algebraMap P _ r) = algebraMap P _ r
              rw [Normalization.includeLocalization, IsLocalization.map_eq (N.primeDenoms_le p),
                RingHom.id_apply]
            exact (congrArg iF hsub).trans (iF.commutes r)
          change b (Q.phi ℓ xE) = M.lambda.adams ℓ.val (b xE)
          rw [hxE, envelopePrism_phi_algebraMap_P, hb_P, hb_P,
            L.special.coe_adamsRingHom, f.map_adams ℓ.val]
        · let hxF : N.includeLocalization p x ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x, (U.primeFractions_equations N p).symm ▸ hx, rfl⟩)
          let hyF : N.includeLocalization p y ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, y, (U.primeFractions_equations N p).symm ▸ hy, rfl⟩)
          let hxyF : N.includeLocalization p (x + y) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x + y,
              (U.primeFractions_equations N p).symm ▸ add_mem hx hy, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p x, hxF⟩
          let yE : E := iF ⟨N.includeLocalization p y, hyF⟩
          let xyE : E := iF ⟨N.includeLocalization p (x + y), hxyF⟩
          have hadd : xyE = xE + yE :=
            (congrArg iF (Subtype.ext (map_add (N.includeLocalization p) x y))).trans (map_add iF _ _)
          change b (Q.phi ℓ xyE) = M.lambda.adams ℓ.val (b xyE)
          have hihx : b (Q.phi ℓ xE) = M.lambda.adams ℓ.val (b xE) := ihx
          have hihy : b (Q.phi ℓ yE) = M.lambda.adams ℓ.val (b yE) := ihy
          rw [hadd, map_add, map_add, map_add, map_add, hihx, hihy]
        · let hxF : N.includeLocalization p x ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x, (U.primeFractions_equations N p).symm ▸ hx, rfl⟩)
          let hyF : N.includeLocalization p y ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, y, (U.primeFractions_equations N p).symm ▸ hy, rfl⟩)
          let hxyF : N.includeLocalization p (x * y) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x * y,
              (U.primeFractions_equations N p).symm ▸ mul_mem hx hy, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p x, hxF⟩
          let yE : E := iF ⟨N.includeLocalization p y, hyF⟩
          let xyE : E := iF ⟨N.includeLocalization p (x * y), hxyF⟩
          have hmul : xyE = xE * yE :=
            (congrArg iF (Subtype.ext (map_mul (N.includeLocalization p) x y))).trans (map_mul iF _ _)
          change b (Q.phi ℓ xyE) = M.lambda.adams ℓ.val (b xyE)
          have hihx : b (Q.phi ℓ xE) = M.lambda.adams ℓ.val (b xE) := ihx
          have hihy : b (Q.phi ℓ yE) = M.lambda.adams ℓ.val (b yE) := ihy
          have hmul_M : M.lambda.adams ℓ.val (b xE * b yE) =
              M.lambda.adams ℓ.val (b xE) * M.lambda.adams ℓ.val (b yE) := by
            have h1 := congrFun (M.special.coe_adamsRingHom ℓ.property.ne_zero) (b xE)
            have h2 := congrFun (M.special.coe_adamsRingHom ℓ.property.ne_zero) (b yE)
            have h3 := congrFun (M.special.coe_adamsRingHom ℓ.property.ne_zero) (b xE * b yE)
            rw [← h1, ← h2, ← h3, map_mul]
          rw [hmul, map_mul, map_mul, map_mul, hmul_M, hihx, hihy]
    -- Step 4c: b commutes with δ_ℓ on iF z for ALL primes ℓ and ALL z : F
    have hb_delta_F (ℓ : Nat.Primes) (z : F) :
        b (canonicalDelta Q.lambda ℓ (iF z)) = canonicalDelta M.lambda ℓ (b (iF z)) := by
      have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
      let _ : DeltaRing ℓ.val E := δQ ℓ
      let _ : DeltaRing ℓ.val B := δB ℓ
      obtain ⟨T, hT⟩ := delta_map_subring (l := ℓ.val) b.toRingHom
      suffices hall : ∀ (w : Localization (N.allDenoms P)) (hw : w ∈ F), iF ⟨w, hw⟩ ∈ T by
        have hmem := (hT _).mp (hall z.val z.property)
        rw [hδQ ℓ, hδB ℓ] at hmem
        exact hmem
      intro w hw
      have hgen : w ∈ Algebra.adjoin P
          (⋃ p : Nat.Primes, N.includeLocalization p '' (N.primeFractions L U.K p : Set _)) := hw
      refine Algebra.adjoin_induction
        (p := fun w hw => iF ⟨w, hw⟩ ∈ T)
        (fun z hz => ?_)
        (fun r => ?_)
        (fun x y hx hy ihx ihy => ?_)
        (fun x y hx hy ihx ihy => ?_)
        hgen
      · obtain ⟨_, ⟨p, rfl⟩, t, ht, rfl⟩ := hz
        have hwF : N.includeLocalization p t ∈ F :=
          Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, t, ht, rfl⟩)
        rw [hT, hδQ ℓ, hδB ℓ]
        by_cases hℓp : ℓ = p
        · subst hℓp; exact hb_delta_self ℓ ht
        · let zE : E := iF ⟨N.includeLocalization p t, hwF⟩
          let Δ : B := b (canonicalDelta Q.lambda ℓ zE) - canonicalDelta M.lambda ℓ (b zE)
          suffices hΔ : Δ = 0 from sub_eq_zero.mp hΔ
          have hℓΔ : (ℓ.val : B) * Δ = 0 := by
            have hE := congrArg b (adams_eq_pow_add_delta Q.lambda Q.special ℓ zE)
            rw [map_add, map_pow, map_mul, map_natCast] at hE
            have hM := adams_eq_pow_add_delta M.lambda M.special ℓ (b zE)
            have hphi := hb_phi_primeFractions ℓ p ht
            rw [GlobalPrism.phi, Q.special.coe_adamsRingHom] at hphi
            linear_combination hE.symm - hM.symm + hphi
          -- Clear denominator in primeDenoms P p
          obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (N.primeDenoms P p) t
          let baseDen : Submonoid A :=
            Submonoid.powers (p.val : A) ⊔ Submonoid.closure (Set.range fun j => N.denom p j)
          have hs_base : N.primeDenoms P p ≤ baseDen.map (algebraMap A P).toMonoidHom := by
            refine sup_le ?_ ?_
            · rw [Submonoid.powers_le]
              exact ⟨(p.val : A), (le_sup_left : _ ≤ baseDen) (Submonoid.mem_powers _),
                map_natCast (algebraMap A P) p.val⟩
            · rw [Submonoid.closure_le]
              rintro _ ⟨j, rfl⟩
              exact ⟨N.denom p j, (le_sup_right : _ ≤ baseDen) (Submonoid.subset_closure ⟨j, rfl⟩), rfl⟩
          obtain ⟨a, ha, hsa⟩ := hs_base s.property
          have hsa' : algebraMap A P a = s.val := hsa
          have ha_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {(ℓ.val : A)} ⊔ G.I) a) := by
            let qmap := Ideal.Quotient.mk (Ideal.span {(ℓ.val : A)} ⊔ G.I)
            let f1 : A ⧸ (Ideal.span {(ℓ.val : A)} ⊔ G.I) ^ (1 : ℕ+).val →+*
                A ⧸ (Ideal.span {(ℓ.val : A)} ⊔ G.I) :=
              Ideal.Quotient.factor (le_of_eq (by simp only [PNat.val_ofNat, pow_one]))
            have hle_u : baseDen ≤ (IsUnit.submonoid _).comap qmap.toMonoidHom := by
              rw [sup_le_iff]
              constructor
              · rw [Submonoid.powers_le]
                show IsUnit (qmap (p.val : A))
                have h1 := (N.prime_unit_mod ℓ p hℓp 1).map f1
                simpa only [map_natCast] using h1
              · rw [Submonoid.closure_le]
                rintro _ ⟨j, rfl⟩
                show IsUnit (qmap (N.denom p j))
                have h1 := (N.denom_unit_mod ℓ p hℓp j 1).map f1
                simpa only [f1, Ideal.Quotient.factor_mk] using h1
            exact hle_u ha
          obtain ⟨_, ⟨u, v, huv⟩⟩ := exists_coprime_prime_of_mod_sup_I N ℓ ha_unit
          have hclear : cE a * zE = ι y := by
            have hF_clear : algebraMap P F (algebraMap A P a) * ⟨N.includeLocalization p t, hwF⟩ =
                algebraMap P F y := by
              apply Subtype.ext
              change algebraMap P (Localization (N.allDenoms P)) (algebraMap A P a) *
                  N.includeLocalization p t = algebraMap P _ y
              have h1 := congrArg (N.includeLocalization p) hys
              rw [map_mul, Normalization.includeLocalization,
                IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq (N.primeDenoms_le p),
                RingHom.id_apply, RingHom.id_apply, ← hsa', mul_comm] at h1
              exact h1
            have := congrArg iF hF_clear
            rw [map_mul, iF.commutes, iF.commutes] at this
            exact this
          have hδ_mul_E : canonicalDelta Q.lambda ℓ (cE a * zE) =
              Q.phi ℓ (cE a) * canonicalDelta Q.lambda ℓ zE +
                zE ^ ℓ.val * canonicalDelta Q.lambda ℓ (cE a) := by
            have hm := (δQ ℓ).delta_mul (cE a) zE
            rw [hδQ ℓ, hδQ ℓ, hδQ ℓ] at hm
            have hp := adams_eq_pow_add_delta Q.lambda Q.special ℓ (cE a)
            rw [GlobalPrism.phi, Q.special.coe_adamsRingHom]
            linear_combination hm - hp * canonicalDelta Q.lambda ℓ zE
          have hδ_mul_B : canonicalDelta M.lambda ℓ (algebraMap A B a * b zE) =
              algebraMap A B (G.phi ℓ a) * canonicalDelta M.lambda ℓ (b zE) +
                (b zE) ^ ℓ.val * canonicalDelta M.lambda ℓ (algebraMap A B a) := by
            have hm := (δB ℓ).delta_mul (algebraMap A B a) (b zE)
            rw [hδB ℓ, hδB ℓ, hδB ℓ] at hm
            have hp := adams_eq_pow_add_delta M.lambda M.special ℓ (algebraMap A B a)
            have hMA : algebraMap A B (G.phi ℓ a) =
                M.lambda.adams ℓ.val (algebraMap A B a) := by
              let φAM : PreLambdaHom G.lambda M.lambda :=
                ⟨algebraMap A B, fun n r => (M.map_lambda n r).symm⟩
              rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
              exact φAM.map_adams ℓ.val a
            rw [hMA]
            linear_combination hm - hp * canonicalDelta M.lambda ℓ (b zE)
          have hδ_y : b (canonicalDelta Q.lambda ℓ (ι y)) = canonicalDelta M.lambda ℓ (b (ι y)) := by
            let φLQ : PreLambdaHom L.lambda Q.lambda := ⟨ι, fun n r => (hQ_lam n r).symm⟩
            have hcd : canonicalDelta Q.lambda ℓ (ι y) = ι (canonicalDelta L.lambda ℓ y) :=
              (φLQ.map_aeval_lambda y (natCast_dvd_lambdaAdamsPoly_sub_X_pow ℓ.property).choose).symm
            rw [hcd, hb_P, hb_P]
            exact f.map_aeval_lambda y (natCast_dvd_lambdaAdamsPoly_sub_X_pow ℓ.property).choose
          have hδ_a : b (canonicalDelta Q.lambda ℓ (cE a)) =
              canonicalDelta M.lambda ℓ (algebraMap A B a) := by
            let φAQ : PreLambdaHom G.lambda Q.lambda :=
              ⟨cE, fun n r => by
                change ι (algebraMap A P (G.lambda.lambda n r)) =
                  Q.lambda.lambda n (ι (algebraMap A P r))
                rw [hQ_lam, L.map_lambda]⟩
            let φAM : PreLambdaHom G.lambda M.lambda :=
              ⟨algebraMap A B, fun n r => (M.map_lambda n r).symm⟩
            have h1 := preLambdaHom_map_canonicalDelta φAQ ℓ a
            have h2 := preLambdaHom_map_canonicalDelta φAM ℓ a
            change b (canonicalDelta Q.lambda ℓ (φAQ a)) = canonicalDelta M.lambda ℓ (φAM a)
            rw [← h1, ← h2]
            exact hb_A _
          have hphiΔ : algebraMap A B (G.phi ℓ a) * Δ = 0 := by
            have h1 := congrArg b hδ_mul_E
            rw [hclear, hδ_y, ← hclear, map_mul, hb_A, hδ_mul_B, map_add, map_mul, map_mul,
              map_pow, envelopePrism_phi_algebraMap_A N U hc ℓ a, hb_A, hδ_a] at h1
            linear_combination -h1
          have hcop : algebraMap A B u * algebraMap A B (G.phi ℓ a) +
              (ℓ.val : B) * algebraMap A B v = 1 := by
            have h := congrArg (algebraMap A B) huv
            simpa only [map_add, map_mul, map_natCast, map_one] using h
          calc Δ = 1 * Δ := (one_mul Δ).symm
            _ = (algebraMap A B u * algebraMap A B (G.phi ℓ a) +
                  (ℓ.val : B) * algebraMap A B v) * Δ := by rw [hcop]
            _ = algebraMap A B u * (algebraMap A B (G.phi ℓ a) * Δ) +
                  algebraMap A B v * ((ℓ.val : B) * Δ) := by ring
            _ = 0 := by rw [hphiΔ, hℓΔ, mul_zero, mul_zero, add_zero]
      · rw [hT, hδQ ℓ, hδB ℓ]
        have h1 : (⟨algebraMap P (Localization (N.allDenoms P)) r,
            Subalgebra.algebraMap_mem F r⟩ : F) = algebraMap P F r := Subtype.ext rfl
        rw [h1, iF.commutes]
        change b (canonicalDelta Q.lambda ℓ (ι r)) = canonicalDelta M.lambda ℓ (b (ι r))
        let φLQ : PreLambdaHom L.lambda Q.lambda := ⟨ι, fun n y => (hQ_lam n y).symm⟩
        have hcd : canonicalDelta Q.lambda ℓ (ι r) = ι (canonicalDelta L.lambda ℓ r) :=
          (φLQ.map_aeval_lambda r (natCast_dvd_lambdaAdamsPoly_sub_X_pow ℓ.property).choose).symm
        rw [hcd, hb_P, hb_P]
        exact f.map_aeval_lambda r (natCast_dvd_lambdaAdamsPoly_sub_X_pow ℓ.property).choose
      · have hadd : iF ⟨x + y, add_mem hx hy⟩ = iF ⟨x, hx⟩ + iF ⟨y, hy⟩ := by
          rw [← map_add]; congr 1
        rw [hadd]
        exact T.add_mem ihx ihy
      · have hmul : iF ⟨x * y, mul_mem hx hy⟩ = iF ⟨x, hx⟩ * iF ⟨y, hy⟩ := by
          rw [← map_mul]; congr 1
        rw [hmul]
        exact T.mul_mem ihx ihy
    -- Step 4d: extend δ_ℓ compatibility from F to E using delta_continuous_pow + Hausdorffness of B
    have hb_delta_E (ℓ : Nat.Primes) (x : E) :
        b (canonicalDelta Q.lambda ℓ x) = canonicalDelta M.lambda ℓ (b x) := by
      rcases N.principal with hbot | ⟨h, _, hspan⟩
      · have hJbot : J = ⊥ := by simp only [J, Normalization.fractionIdeal, hbot, Ideal.map_bot]
        obtain ⟨e, he⟩ := U.completion_mod_I N 1
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ x))
        have hxz : iF z = x := by
          have h1 := congrArg e hz
          rw [e.apply_symm_apply, he z] at h1
          have hJmap1 : (J.map iF.toRingHom) ^ (1 : ℕ+).val = ⊥ := by
            rw [hJbot, Ideal.map_bot, PNat.val_ofNat, pow_one]
          have hsub := Ideal.Quotient.eq.mp h1
          rw [hJmap1] at hsub
          exact sub_eq_zero.mp hsub
        rw [← hxz]
        exact hb_delta_F ℓ z
      · have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
        obtain ⟨c, hc_dvd⟩ := dvd_canonicalDelta_of_principal N ℓ hspan
        have hδ_cE : cE h ∣ (δQ ℓ).delta (cE h) := by
          rw [hδQ ℓ]
          let φAQ : PreLambdaHom G.lambda Q.lambda :=
            ⟨cE, fun n r => by
              change ι (algebraMap A P (G.lambda.lambda n r)) =
                Q.lambda.lambda n (ι (algebraMap A P r))
              rw [hQ_lam, L.map_lambda]⟩
          have h1 := preLambdaHom_map_canonicalDelta φAQ ℓ h
          change cE h ∣ canonicalDelta Q.lambda ℓ (φAQ h)
          rw [← h1]
          exact ⟨cE c, by
            change φAQ (canonicalDelta G.lambda ℓ h) = cE h * cE c
            rw [hc_dvd, ← map_mul]; rfl⟩
        have hδ_B : algebraMap A B h ∣ (δB ℓ).delta (algebraMap A B h) := by
          rw [hδB ℓ]
          let φAM : PreLambdaHom G.lambda M.lambda :=
            ⟨algebraMap A B, fun n r => (M.map_lambda n r).symm⟩
          have h1 := preLambdaHom_map_canonicalDelta φAM ℓ h
          change algebraMap A B h ∣ canonicalDelta M.lambda ℓ (φAM h)
          rw [← h1]
          exact ⟨algebraMap A B c, by
            change φAM (canonicalDelta G.lambda ℓ h) = algebraMap A B h * algebraMap A B c
            rw [hc_dvd, ← map_mul]; rfl⟩
        have hcontE := (delta_continuous_pow (δQ ℓ) hδ_cE).2
        have hcontB := (delta_continuous_pow (δB ℓ) hδ_B).2
        suffices h0 : b (canonicalDelta Q.lambda ℓ x) - canonicalDelta M.lambda ℓ (b x) = 0 from
          sub_eq_zero.mp h0
        apply hIB_comp.toIsHausdorff.haus'
        intro n
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
        cases n with
        | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ k =>
          let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
          obtain ⟨e, he⟩ := U.completion_mod_I N m
          obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ x))
          have h1 := congrArg e hz
          rw [e.apply_symm_apply, he z] at h1
          have hdiff : iF z - x ∈ (J.map iF.toRingHom) ^ (k + 1) := Ideal.Quotient.eq.mp h1
          rw [hJmap, hspan, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at hdiff
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hdiff
          have hx_eq : x = iF z + (cE h) ^ (k + 1) * (-w) := by linear_combination -hw
          have hE_dvd : (cE h) ^ (k + 1) ∣
              canonicalDelta Q.lambda ℓ x - canonicalDelta Q.lambda ℓ (iF z) := by
            have hd1 := hcontE (k + 1) (Nat.succ_pos k) (iF z) (-w)
            rw [hδQ ℓ, hδQ ℓ, ← hx_eq] at hd1
            exact hd1
          have hbx_eq : b x = b (iF z) + (algebraMap A B h) ^ (k + 1) * b (-w) := by
            have h2 := congrArg b hx_eq
            rw [map_add, map_mul, map_pow, hb_A] at h2
            exact h2
          have hB_dvd : (algebraMap A B h) ^ (k + 1) ∣
              canonicalDelta M.lambda ℓ (b x) - canonicalDelta M.lambda ℓ (b (iF z)) := by
            have hd2 := hcontB (k + 1) (Nat.succ_pos k) (b (iF z)) (b (-w))
            rw [hδB ℓ, hδB ℓ, ← hbx_eq] at hd2
            exact hd2
          have hE_dvd_B : (algebraMap A B h) ^ (k + 1) ∣
              b (canonicalDelta Q.lambda ℓ x) - b (canonicalDelta Q.lambda ℓ (iF z)) := by
            obtain ⟨q, hq⟩ := hE_dvd
            refine ⟨b q, ?_⟩
            have h2 := congrArg b hq
            rw [map_sub, map_mul, map_pow, hb_A] at h2
            exact h2
          have htot : (algebraMap A B h) ^ (k + 1) ∣
              b (canonicalDelta Q.lambda ℓ x) - canonicalDelta M.lambda ℓ (b x) := by
            have hsplit : b (canonicalDelta Q.lambda ℓ x) - canonicalDelta M.lambda ℓ (b x) =
                (b (canonicalDelta Q.lambda ℓ x) - b (canonicalDelta Q.lambda ℓ (iF z))) -
                  (canonicalDelta M.lambda ℓ (b x) - canonicalDelta M.lambda ℓ (b (iF z))) := by
              rw [hb_delta_F ℓ z]; ring
            rw [hsplit]
            exact dvd_sub hE_dvd_B hB_dvd
          have hIB_span : IB ^ (k + 1) = Ideal.span {(algebraMap A B h) ^ (k + 1)} := by
            simp only [IB, hspan, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
          rw [hIB_span]
          exact Ideal.mem_span_singleton.mpr htot
    -- Step 5: promote b to PreLambdaHom via Borger's criterion!
    let g : PreLambdaHom Q.lambda M.lambda :=
      { toRingHom := b.toRingHom
        map_lambda' := preLambdaHom_of_map_canonicalDelta Q.lambda Q.special M.lambda M.special
          b.toRingHom hb_delta_E }
    refine ⟨⟨g, ?_, hb_I⟩, ?_⟩
    · ext a; exact hb_A a
    · apply Subtype.ext
      apply PreLambdaHom.ext
      intro r
      exact hb_P r
  -- Uniqueness (injectivity of toFun)
  have hinj : Function.Injective toFun := by
    rintro ⟨g₁, hg₁A, hg₁I⟩ ⟨g₂, hg₂A, hg₂I⟩ heq
    have hf_eq : ∀ r : P, g₁ (ι r) = g₂ (ι r) := fun r => by
      have := congrArg (fun t => t.val r) heq
      exact this
    have hF_eq : ∀ z : F, g₁ (iF z) = g₂ (iF z) := by
      suffices hall : ∀ (w : Localization (N.allDenoms P)) (hw : w ∈ F),
          g₁ (iF ⟨w, hw⟩) = g₂ (iF ⟨w, hw⟩) from fun z => hall z.val z.property
      intro w hw
      have hgen : w ∈ Algebra.adjoin P
          (⋃ p : Nat.Primes, N.includeLocalization p '' (N.primeFractions L U.K p : Set _)) := hw
      refine Algebra.adjoin_induction
        (p := fun w hw => g₁ (iF ⟨w, hw⟩) = g₂ (iF ⟨w, hw⟩))
        (fun z hz => ?_)
        (fun r => ?_)
        (fun x y hx hy ihx ihy => ?_)
        (fun x y hx hy ihx ihy => ?_)
        hgen
      · obtain ⟨_, ⟨p, rfl⟩, t, ht, rfl⟩ := hz
        have ht' : t ∈ Algebra.adjoin P
            {z | ∃ x ∈ U.equations, ∃ j : ℕ, ((N.localizedDelta L p).delta)^[j] (N.fraction L p x) = z} := by
          rwa [← U.primeFractions_equations N p]
        refine Algebra.adjoin_induction
          (p := fun w hw' =>
            g₁ (iF ⟨N.includeLocalization p w,
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w,
                (U.primeFractions_equations N p).symm ▸ hw', rfl⟩)⟩) =
              g₂ (iF ⟨N.includeLocalization p w,
                Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w,
                  (U.primeFractions_equations N p).symm ▸ hw', rfl⟩)⟩))
          (fun z hz => ?_)
          (fun r => ?_)
          (fun x y hx hy ihx ihy => ?_)
          (fun x y hx hy ihx ihy => ?_)
          ht'
        · obtain ⟨x, hx_mem, j, rfl⟩ := hz
          have hxK : x ∈ U.K := by
            rw [AdamsPresentation.K, U.kernel]
            exact (le_sup_right : Ideal.span _ ≤ _) (Ideal.subset_span hx_mem)
          induction j with
          | zero =>
            have hw : N.fraction L p x ∈ N.primeFractions L U.K p :=
              fraction_mem_primeFractions N U p hxK
            have hwF : N.includeLocalization p (N.fraction L p x) ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hw, rfl⟩)
            let zE : E := iF ⟨N.includeLocalization p (N.fraction L p x), hwF⟩
            have hmul_E : cE (N.d p) * zE = ι (L.lambda.adams p.val x) := by
              have hmul_F : algebraMap P F (algebraMap A P (N.d p)) *
                  ⟨N.includeLocalization p (N.fraction L p x), hwF⟩ =
                  algebraMap P F (L.lambda.adams p.val x) := by
                apply Subtype.ext
                change algebraMap P (Localization (N.allDenoms P)) (algebraMap A P (N.d p)) *
                    N.includeLocalization p (N.fraction L p x) =
                  algebraMap P _ (L.lambda.adams p.val x)
                have hspec : algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P (N.d p)) *
                    N.fraction L p x = algebraMap P _ (L.lambda.adams p.val x) := by
                  rw [Normalization.fraction, Localization.mk_eq_mk']
                  exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P p)) _ _
                have h1 := congrArg (N.includeLocalization p) hspec
                rw [map_mul, Normalization.includeLocalization,
                  IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq (N.primeDenoms_le p),
                  RingHom.id_apply, RingHom.id_apply] at h1
                exact h1
              have := congrArg iF hmul_F
              rw [map_mul, iF.commutes, iF.commutes] at this
              exact this
            apply hd p
            have hg₁d : g₁ (cE (N.d p)) = algebraMap A B (N.d p) := RingHom.congr_fun hg₁A (N.d p)
            have hg₂d : g₂ (cE (N.d p)) = algebraMap A B (N.d p) := RingHom.congr_fun hg₂A (N.d p)
            change algebraMap A B (N.d p) * g₁ zE = algebraMap A B (N.d p) * g₂ zE
            calc algebraMap A B (N.d p) * g₁ zE
                = g₁ (cE (N.d p)) * g₁ zE := by rw [hg₁d]
              _ = g₁ (cE (N.d p) * zE) := (map_mul g₁ _ _).symm
              _ = g₁ (ι (L.lambda.adams p.val x)) := by rw [hmul_E]
              _ = g₂ (ι (L.lambda.adams p.val x)) := hf_eq _
              _ = g₂ (cE (N.d p) * zE) := by rw [hmul_E]
              _ = g₂ (cE (N.d p)) * g₂ zE := map_mul g₂ _ _
              _ = algebraMap A B (N.d p) * g₂ zE := by rw [hg₂d]
          | succ k ihk =>
            let w := ((N.localizedDelta L p).delta)^[k] (N.fraction L p x)
            have hw : w ∈ N.primeFractions L U.K p := (U.primeFractions_equations N p).symm ▸
              Algebra.subset_adjoin ⟨x, hx_mem, k, rfl⟩
            have hwF : N.includeLocalization p w ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, w, hw, rfl⟩)
            have hw1F : N.includeLocalization p (((N.localizedDelta L p).delta)^[k + 1]
                (N.fraction L p x)) ∈ F :=
              Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _,
                (U.primeFractions_equations N p).symm ▸
                  Algebra.subset_adjoin ⟨x, hx_mem, k + 1, rfl⟩, rfl⟩)
            let w1E : E := iF ⟨N.includeLocalization p (((N.localizedDelta L p).delta)^[k + 1]
              (N.fraction L p x)), hw1F⟩
            have hstep : w1E = canonicalDelta Q.lambda p (iF ⟨N.includeLocalization p w, hwF⟩) := by
              rw [envelopePrism_canonicalDelta_primeFractions N U hc p hw]
              exact congrArg iF (Subtype.ext (congrArg (N.includeLocalization p)
                (Function.iterate_succ_apply' (N.localizedDelta L p).delta k (N.fraction L p x))))
            change g₁ w1E = g₂ w1E
            rw [hstep, preLambdaHom_map_canonicalDelta g₁ p,
              preLambdaHom_map_canonicalDelta g₂ p, ihk]
        · let hrF : N.includeLocalization p (algebraMap P _ r) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, algebraMap P _ r,
              (U.primeFractions_equations N p).symm ▸ Subalgebra.algebraMap_mem _ r, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p (algebraMap P _ r), hrF⟩
          have hxE : xE = ι r := by
            have hsub : (⟨N.includeLocalization p (algebraMap P _ r), hrF⟩ : F) = algebraMap P F r := by
              apply Subtype.ext
              change N.includeLocalization p (algebraMap P _ r) = algebraMap P _ r
              rw [Normalization.includeLocalization, IsLocalization.map_eq (N.primeDenoms_le p),
                RingHom.id_apply]
            exact (congrArg iF hsub).trans (iF.commutes r)
          change g₁ xE = g₂ xE
          rw [hxE, hf_eq]
        · let hxF : N.includeLocalization p x ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x, (U.primeFractions_equations N p).symm ▸ hx, rfl⟩)
          let hyF : N.includeLocalization p y ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, y, (U.primeFractions_equations N p).symm ▸ hy, rfl⟩)
          let hxyF : N.includeLocalization p (x + y) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x + y,
              (U.primeFractions_equations N p).symm ▸ add_mem hx hy, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p x, hxF⟩
          let yE : E := iF ⟨N.includeLocalization p y, hyF⟩
          let xyE : E := iF ⟨N.includeLocalization p (x + y), hxyF⟩
          have hadd : xyE = xE + yE :=
            (congrArg iF (Subtype.ext (map_add (N.includeLocalization p) x y))).trans (map_add iF _ _)
          change g₁ xyE = g₂ xyE
          have hihx : g₁ xE = g₂ xE := ihx
          have hihy : g₁ yE = g₂ yE := ihy
          rw [hadd, map_add, map_add, hihx, hihy]
        · let hxF : N.includeLocalization p x ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x, (U.primeFractions_equations N p).symm ▸ hx, rfl⟩)
          let hyF : N.includeLocalization p y ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, y, (U.primeFractions_equations N p).symm ▸ hy, rfl⟩)
          let hxyF : N.includeLocalization p (x * y) ∈ F :=
            Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x * y,
              (U.primeFractions_equations N p).symm ▸ mul_mem hx hy, rfl⟩)
          let xE : E := iF ⟨N.includeLocalization p x, hxF⟩
          let yE : E := iF ⟨N.includeLocalization p y, hyF⟩
          let xyE : E := iF ⟨N.includeLocalization p (x * y), hxyF⟩
          have hmul : xyE = xE * yE :=
            (congrArg iF (Subtype.ext (map_mul (N.includeLocalization p) x y))).trans (map_mul iF _ _)
          change g₁ xyE = g₂ xyE
          have hihx : g₁ xE = g₂ xE := ihx
          have hihy : g₁ yE = g₂ yE := ihy
          rw [hmul, map_mul, map_mul, hihx, hihy]
      · have h1 : (⟨algebraMap P (Localization (N.allDenoms P)) r,
            Subalgebra.algebraMap_mem F r⟩ : F) = algebraMap P F r := Subtype.ext rfl
        rw [h1, iF.commutes, hf_eq]
      · have hadd : iF ⟨x + y, add_mem hx hy⟩ = iF ⟨x, hx⟩ + iF ⟨y, hy⟩ := by
          rw [← map_add]; congr 1
        rw [hadd, map_add, map_add, ihx, ihy]
      · have hmul : iF ⟨x * y, mul_mem hx hy⟩ = iF ⟨x, hx⟩ * iF ⟨y, hy⟩ := by
          rw [← map_mul]; congr 1
        rw [hmul, map_mul, map_mul, ihx, ihy]
    apply Subtype.ext
    apply PreLambdaHom.ext
    intro x
    suffices h0 : g₁ x - g₂ x = 0 from sub_eq_zero.mp h0
    apply hIB_comp.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    cases n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k =>
      let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      obtain ⟨e, he⟩ := U.completion_mod_I N m
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ x))
      have h1 := congrArg e hz
      rw [e.apply_symm_apply, he z] at h1
      have hdiff : iF z - x ∈ (J.map iF.toRingHom) ^ (k + 1) := Ideal.Quotient.eq.mp h1
      rw [hJmap, ← Ideal.map_pow] at hdiff
      have h1_mem : g₁ (iF z - x) ∈ (G.I ^ (k + 1)).map (algebraMap A B) := hg₁I (k + 1) hdiff
      have h2_mem : g₂ (iF z - x) ∈ (G.I ^ (k + 1)).map (algebraMap A B) := hg₂I (k + 1) hdiff
      rw [Ideal.map_pow] at h1_mem h2_mem
      have hrewrite : g₁ x - g₂ x = g₂ (iF z - x) - g₁ (iF z - x) := by
        rw [map_sub, map_sub, hF_eq z]; ring
      rw [hrewrite]
      exact sub_mem h2_mem h1_mem
  have hbij : Function.Bijective toFun := ⟨hinj, fun f => hinv f⟩
  exact ⟨Equiv.ofBijective toFun hbij, fun _ => rfl⟩

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. Divisibility is equivalent to factoring the
residue Frobenius maps through the ordinary quotient R. On coefficients the
factorization uses the map from A/I of (1.1.2). -/
theorem divisibility_iff_factors (M : LambdaAlgebra G B) (f : PreLambdaHom L.lambda M.lambda)
    (hf : f.toRingHom.comp (algebraMap A P) = algebraMap A B) :
    U.K ≤ M.divisibilityIdeal.comap f.toRingHom ↔ ∀ p : Nat.Primes,
      let JB := (G.J p).map (algebraMap A B)
      let base := Ideal.quotientMap JB (algebraMap A B) Ideal.le_comap_map
      ∃ g : R →+* B ⧸ JB,
        g.comp U.ε.toRingHom = (Ideal.Quotient.mk JB).comp
          ((M.special.adamsRingHom p.property.ne_zero).comp f.toRingHom) ∧
        ∀ a : A, g (algebraMap A R a) =
          base (G.residuePhi p (Ideal.Quotient.mk G.I a)) := by
  constructor
  · intro h p
    let JB := (G.J p).map (algebraMap A B)
    let base := Ideal.quotientMap JB (algebraMap A B) Ideal.le_comap_map
    let ψ : P →+* B ⧸ JB := (Ideal.Quotient.mk JB).comp
      ((M.special.adamsRingHom p.property.ne_zero).comp f.toRingHom)
    have hker : RingHom.ker U.ε.toRingHom ≤ RingHom.ker ψ := by
      intro x hx
      have hmem : x ∈ M.divisibilityIdeal.comap f.toRingHom := h hx
      simp only [Ideal.mem_comap, LambdaAlgebra.divisibilityIdeal, Ideal.mem_iInf] at hmem
      have hp := hmem p
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hp
    let e := RingHom.quotientKerEquivOfSurjective U.onto
    have hsymm (x : P) : e.symm.toRingHom (U.ε.toRingHom x) =
        Ideal.Quotient.mk (RingHom.ker U.ε.toRingHom) x := by
      apply e.injective
      change e (e.symm (U.ε.toRingHom x)) = e (Ideal.Quotient.mk (RingHom.ker U.ε.toRingHom) x)
      rw [e.apply_symm_apply]
      rfl
    refine ⟨(Ideal.Quotient.lift (RingHom.ker U.ε.toRingHom) ψ
      fun x hx => RingHom.mem_ker.mp (hker hx)).comp e.symm.toRingHom, ?_, ?_⟩
    · ext x
      simp only [RingHom.comp_apply]
      rw [hsymm x, Ideal.Quotient.lift_mk]
      rfl
    · intro a
      have ha : algebraMap A R a = U.ε.toRingHom (algebraMap A P a) := (U.ε.commutes a).symm
      rw [ha]
      simp only [RingHom.comp_apply]
      rw [hsymm (algebraMap A P a), Ideal.Quotient.lift_mk]
      simp only [ψ, RingHom.comp_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
        G.residuePhi_mk, Ideal.quotientMap_mk]
      have hfa : f (algebraMap A P a) = algebraMap A B a := RingHom.congr_fun hf a
      change Ideal.Quotient.mk JB (M.lambda.adams p.val (f (algebraMap A P a))) = _
      rw [hfa]
      let φAB : PreLambdaHom G.lambda M.lambda := ⟨algebraMap A B, fun n a => (M.map_lambda n a).symm⟩
      exact congrArg (Ideal.Quotient.mk JB) (φAB.map_adams p.val a).symm
  · intro h x hx
    simp only [Ideal.mem_comap, LambdaAlgebra.divisibilityIdeal, Ideal.mem_iInf]
    intro p
    obtain ⟨g, hg, _⟩ := h p
    have h0 : g (U.ε.toRingHom x) = 0 := by
      have hx' : U.ε.toRingHom x = 0 := hx
      rw [hx', map_zero]
    have hcomp := RingHom.congr_fun hg x
    simp only [RingHom.comp_apply] at hcomp
    rw [h0] at hcomp
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcomp.symm

end AdamsPresentation

section CyclotomicHelpers

open scoped nonZeroDivisors TensorProduct

private theorem preLambdaHom_of_map_adams_prime {R S : Type*} [CommRing R] [CommRing S]
    [IsAddTorsionFree S]
    (ΛR : PreLambdaStructure R) (hR : ΛR.IsSpecial)
    (ΛS : PreLambdaStructure S) (hS : ΛS.IsSpecial)
    (f : R →+* S)
    (hf : ∀ (p : Nat.Primes) (x : R), f (ΛR.adams p.val x) = ΛS.adams p.val (f x)) :
    ∀ (n : ℕ) (x : R), f (ΛR.lambda n x) = ΛS.lambda n (f x) := by
  refine preLambdaHom_of_map_canonicalDelta ΛR hR ΛS hS f fun p x => ?_
  apply eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero (AddCommute.all _ _)
  have h1 := congrArg f (adams_eq_pow_add_delta ΛR hR p x)
  rw [map_add, map_pow, map_mul, map_natCast, hf p x] at h1
  have h2 := adams_eq_pow_add_delta ΛS hS p (f x)
  have h3 : (p.val : S) * f (canonicalDelta ΛR p x) = (p.val : S) * canonicalDelta ΛS p (f x) :=
    add_left_cancel (h1.symm.trans h2)
  simpa only [nsmul_eq_mul] using h3

private theorem powerSeries_isAdicComplete_span_X :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℤ)}) (PowerSeries ℤ) := by
  let I : Ideal (PowerSeries ℤ) := Ideal.span {PowerSeries.X}
  have hmem (n : ℕ) (f : PowerSeries ℤ) :
      f ∈ (I ^ n • (⊤ : Submodule (PowerSeries ℤ) (PowerSeries ℤ))) ↔
        ∀ k < n, PowerSeries.coeff k f = 0 := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff]
  have : IsHausdorff I (PowerSeries ℤ) := ⟨fun f hf => by
    ext k
    have h1 : f ∈ I ^ (k + 1) • (⊤ : Submodule (PowerSeries ℤ) (PowerSeries ℤ)) :=
      SModEq.zero.mp (hf (k + 1))
    rw [(hmem (k + 1) f).mp h1 k (Nat.lt_succ_self k), map_zero]⟩
  have : IsPrecomplete I (PowerSeries ℤ) := ⟨fun f hf => by
    refine ⟨PowerSeries.mk fun k => PowerSeries.coeff k (f (k + 1)), fun n => ?_⟩
    change (Submodule.Quotient.mk (f n) : PowerSeries ℤ ⧸ _) = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, hmem n]
    intro k hk
    rw [map_sub, PowerSeries.coeff_mk]
    have hsub' : (Submodule.Quotient.mk (f (k + 1)) : PowerSeries ℤ ⧸ _) =
        Submodule.Quotient.mk (f n) := hf hk
    rw [Submodule.Quotient.eq] at hsub'
    have hcoeff := (hmem (k + 1) _).mp hsub' k (Nat.lt_succ_self k)
    rw [map_sub] at hcoeff
    exact sub_eq_zero.mpr (sub_eq_zero.mp hcoeff).symm⟩
  exact IsAdicComplete.mk

private theorem isAddTorsionFree_powerSeries_int : IsAddTorsionFree (PowerSeries ℤ) := by
  refine ⟨fun {n} hn {a b} _ hab => ?_⟩
  ext k
  have hk := congrArg (PowerSeries.coeff k) hab
  simp only [map_nsmul] at hk
  exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hk

private theorem isAddTorsionFree_mvPoly_powerSeries_int :
    IsAddTorsionFree (MvPolynomial (Fin 1) (PowerSeries ℤ)) := by
  have : IsAddTorsionFree (PowerSeries ℤ) := isAddTorsionFree_powerSeries_int
  refine ⟨fun {n} hn {a b} _ hab => ?_⟩
  apply MvPolynomial.ext
  intro d
  have hd := congrArg (fun p : MvPolynomial (Fin 1) (PowerSeries ℤ) => p.coeff d) hab
  rw [nsmul_eq_mul, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul] at hd
  exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    (by simpa only [nsmul_eq_mul] using hd)

private theorem qInteger_pow_eq_mul_cyclotomic (p ℓ : Nat.Primes) (hne : ℓ ≠ p) :
    QCrys.qInteger (Polynomial.X ^ ℓ.val : Polynomial ℤ) p.val =
      QCrys.qInteger Polynomial.X p.val * Polynomial.cyclotomic (p.val * ℓ.val) ℤ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
  have hpos : 0 < p.val * ℓ.val := Nat.mul_pos p.property.pos ℓ.property.pos
  have hp2 : 2 ≤ p.val := p.property.two_le
  have hℓ2 : 2 ≤ ℓ.val := ℓ.property.two_le
  have hdivs : Nat.divisors (p.val * ℓ.val) = {1, p.val, ℓ.val, p.val * ℓ.val} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, hpos.ne', and_true,
      ne_eq, not_false_eq_true]
    constructor
    · intro hd
      obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
      rcases (Nat.dvd_prime p.property).mp hu with rfl | rfl <;>
        rcases (Nat.dvd_prime ℓ.property).mp hv with rfl | rfl <;>
        simp only [one_mul, mul_one, true_or, or_true]
    · rintro (rfl | rfl | rfl | rfl)
      · exact one_dvd _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · exact dvd_refl _
  have h1not : (1 : ℕ) ∉ ({p.val, ℓ.val, p.val * ℓ.val} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> nlinarith
  have hpnot : p.val ∉ ({ℓ.val, p.val * ℓ.val} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hne (Subtype.ext h.symm)
    · nlinarith
  have hℓnot : ℓ.val ∉ ({p.val * ℓ.val} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    intro h
    nlinarith
  have hqX (r : Nat.Primes) :
      QCrys.qInteger (Polynomial.X : Polynomial ℤ) r.val = Polynomial.cyclotomic r.val ℤ := by
    have : Fact r.val.Prime := ⟨r.property⟩
    rw [QCrys.qInteger_eq_sum, Polynomial.cyclotomic_prime ℤ r.val]
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hpos ℤ
  rw [hdivs, Finset.prod_insert h1not, Finset.prod_insert hpnot, Finset.prod_insert hℓnot,
    Finset.prod_singleton, Polynomial.cyclotomic_one, ← hqX p, ← hqX ℓ] at hprod
  have h1eq : (Polynomial.X ^ ℓ.val - 1 : Polynomial ℤ) *
      QCrys.qInteger (Polynomial.X ^ ℓ.val) p.val = Polynomial.X ^ (p.val * ℓ.val) - 1 := by
    rw [mul_comm, QCrys.qInteger_mul_sub_one, ← pow_mul, mul_comm]
  have h2eq : (Polynomial.X - 1 : Polynomial ℤ) * QCrys.qInteger Polynomial.X ℓ.val =
      Polynomial.X ^ ℓ.val - 1 := by
    rw [mul_comm, QCrys.qInteger_mul_sub_one]
  have hmul : (Polynomial.X ^ ℓ.val - 1 : Polynomial ℤ) *
      QCrys.qInteger (Polynomial.X ^ ℓ.val) p.val =
      (Polynomial.X ^ ℓ.val - 1) *
        (QCrys.qInteger Polynomial.X p.val * Polynomial.cyclotomic (p.val * ℓ.val) ℤ) := by
    linear_combination h1eq - hprod +
      h2eq * (QCrys.qInteger Polynomial.X p.val * Polynomial.cyclotomic (p.val * ℓ.val) ℤ)
  have hne0 : (Polynomial.X ^ ℓ.val - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      zero_pow ℓ.property.ne_zero, zero_sub, Polynomial.eval_zero] at hev
    omega
  exact mul_left_cancel₀ hne0 hmul

private theorem not_isPrimePow_mul_distinct_primes (p ℓ : Nat.Primes) (hne : ℓ ≠ p) :
    ¬ IsPrimePow (p.val * ℓ.val) := by
  rintro ⟨r, k, hr, _, heq⟩
  have hrp : r.Prime := Nat.prime_iff.mpr hr
  have hp_dvd : p.val ∣ r ^ k := heq ▸ dvd_mul_right p.val ℓ.val
  have hℓ_dvd : ℓ.val ∣ r ^ k := heq ▸ dvd_mul_left ℓ.val p.val
  have hp_eq : p.val = r :=
    (Nat.prime_dvd_prime_iff_eq p.property hrp).mp (p.property.dvd_of_dvd_pow hp_dvd)
  have hℓ_eq : ℓ.val = r :=
    (Nat.prime_dvd_prime_iff_eq ℓ.property hrp).mp (ℓ.property.dvd_of_dvd_pow hℓ_dvd)
  exact hne (Subtype.ext (hℓ_eq.trans hp_eq.symm))

private theorem fiberMvPolyOneRingEquiv_exists {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime] :
    ∃ e : I.Fiber (MvPolynomial (Fin 1) R) ≃+* Polynomial I.ResidueField,
      e (Algebra.TensorProduct.includeRight (R := R) (A := I.ResidueField)
        (B := MvPolynomial (Fin 1) R) (MvPolynomial.X (0 : Fin 1))) = Polynomial.X := by
  let κ := I.ResidueField
  let f1 : κ →ₐ[R] Polynomial κ := IsScalarTower.toAlgHom R κ (Polynomial κ)
  let f2 : MvPolynomial (Fin 1) R →ₐ[R] Polynomial κ :=
    MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial κ))
  let fwd : I.Fiber (MvPolynomial (Fin 1) R) →ₐ[R] Polynomial κ :=
    Algebra.TensorProduct.lift f1 f2 (fun _ _ => Commute.all _ _)
  let incL : κ →+* I.Fiber (MvPolynomial (Fin 1) R) :=
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := κ)
      (B := MvPolynomial (Fin 1) R)).toRingHom
  let bwd : Polynomial κ →+* I.Fiber (MvPolynomial (Fin 1) R) :=
    Polynomial.eval₂RingHom incL
      (Algebra.TensorProduct.includeRight (R := R) (A := κ) (B := MvPolynomial (Fin 1) R)
        (MvPolynomial.X (0 : Fin 1)))
  have hleft : ∀ x : I.Fiber (MvPolynomial (Fin 1) R), bwd (fwd x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c p =>
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      have hc : bwd (f1 c) = incL c := by
        change Polynomial.eval₂ incL _ (Polynomial.C c) = incL c
        exact Polynomial.eval₂_C incL _
      have hp : bwd (f2 p) = Algebra.TensorProduct.includeRight p := by
        induction p using MvPolynomial.induction_on with
        | C r =>
          have h1 : f2 (MvPolynomial.C r) = Polynomial.C (algebraMap R κ r) :=
            MvPolynomial.aeval_C _ r
          rw [h1]
          change Polynomial.eval₂ incL _ (Polynomial.C (algebraMap R κ r)) =
            Algebra.TensorProduct.includeRight (MvPolynomial.C r)
          rw [Polynomial.eval₂_C]
          change (algebraMap R κ r) ⊗ₜ[R] (1 : MvPolynomial (Fin 1) R) =
            (1 : κ) ⊗ₜ[R] (algebraMap R (MvPolynomial (Fin 1) R) r)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [Fin.eq_zero i, map_mul, map_mul, map_mul, ha]
          congr 1
          change Polynomial.eval₂ incL _ (f2 (MvPolynomial.X 0)) = _
          rw [MvPolynomial.aeval_X]
          exact Polynomial.eval₂_X incL _
      rw [hc, hp]
      change (c ⊗ₜ[R] (1 : MvPolynomial (Fin 1) R)) * ((1 : κ) ⊗ₜ[R] p) = c ⊗ₜ[R] p
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hright : ∀ y : Polynomial κ, fwd (bwd y) = y := by
    have hcomp : fwd.toRingHom.comp bwd = RingHom.id (Polynomial κ) := by
      apply Polynomial.ringHom_ext
      · intro c
        change fwd (Polynomial.eval₂ incL _ (Polynomial.C c)) = Polynomial.C c
        rw [Polynomial.eval₂_C]
        change fwd (c ⊗ₜ[R] (1 : MvPolynomial (Fin 1) R)) = Polynomial.C c
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl
      · change fwd (Polynomial.eval₂ incL _ Polynomial.X) = Polynomial.X
        rw [Polynomial.eval₂_X]
        change fwd ((1 : κ) ⊗ₜ[R] MvPolynomial.X (0 : Fin 1)) = Polynomial.X
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        exact MvPolynomial.aeval_X _ _
    exact fun y => RingHom.congr_fun hcomp y
  refine ⟨{ fwd.toRingHom with invFun := bwd, left_inv := hleft, right_inv := hright }, ?_⟩
  change fwd ((1 : κ) ⊗ₜ[R] MvPolynomial.X (0 : Fin 1)) = Polynomial.X
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact MvPolynomial.aeval_X _ _

end CyclotomicHelpers

section Cyclotomic
local notation "C" => PowerSeries ℤ
local notation "h" => (PowerSeries.X : C)
local notation "q" => (1 + h)
local notation "P₁" => MvPolynomial (Fin 1) C
local notation "T" => (MvPolynomial.X 0 : P₁)

/-- Paper: Complete Example II.3.6.5.2, p. 200. The cyclotomic line realizes the normalization,
fibre regularity, (2.1.5), and a complete target with regular denominators.
The equation has a point on the closed fibre at two. Its formal variable
has nonzero evaluation, its actual fraction is nonconstant, and evaluation
at T = 0 gives an admissible map to the base. -/
theorem cyclotomicPresentation_witness :
    ∃ (G : GlobalPrism C) (N : Normalization G) (L : LambdaAlgebra G P₁)
      (U : AdamsPresentation L (C ⧸ G.I)) (M : LambdaAlgebra G C),
      G.I = Ideal.span {h} ∧ G.IsICrystalline ∧
      (∀ p, N.d p = QCrys.qInteger q p.val ∧
        ∀ a : C, G.phi p a = PowerSeries.subst (q ^ p.val - 1) a) ∧
      U.equations = [T] ∧ U.ε.toRingHom = MvPolynomial.eval₂Hom (Ideal.Quotient.mk G.I) (fun _ => 0) ∧
      (∀ n : ℕ, n ≠ 0 → L.lambda.adams n T = T ^ n) ∧ U.GlobalCompatible ∧
      (∀ a : C, N.fraction L ⟨2, Nat.prime_two⟩ T ≠
        algebraMap P₁ _ (MvPolynomial.C a)) ∧
      (∃ a : PrimeSpectrum C, (2 : C) ∈ a.asIdeal ∧ G.I ≤ a.asIdeal ∧
        ∃ z : PrimeSpectrum (a.asIdeal.Fiber P₁),
          Algebra.TensorProduct.includeRight (R := C) (A := a.asIdeal.ResidueField) T ∈ z.asIdeal) ∧
      (let p : Nat.Primes := ⟨2, Nat.prime_two⟩
       ∃ i : Fin U.equations.length, U.equations.get i = T ∧
         (U.factorEval_exists N p).exists.choose (U.formalVariable N p i 0) ≠ 0) ∧
      M.lambda = G.lambda ∧ (∀ p, IsLeftRegular (N.d p)) ∧
      ∃ f : PreLambdaHom L.lambda M.lambda, f.toRingHom = MvPolynomial.eval₂Hom
        (RingHom.id C) (fun _ => 0) ∧ U.K ≤ M.divisibilityIdeal.comap f.toRingHom := by
  have : IsAddTorsionFree C := isAddTorsionFree_powerSeries_int
  have : IsAddTorsionFree P₁ := isAddTorsionFree_mvPoly_powerSeries_int
  -- 1. Base global prism G from Sec1
  obtain ⟨G, hGI, hh_reg, htf, hG_bdd, hG_crys, hGp⟩ := cyclotomicGlobalPrism_exists
  -- 2. Normalization N on G
  have hG_comp : IsAdicComplete G.I C := hGI ▸ powerSeries_isAdicComplete_span_X
  have hG_adams_I : ∀ (n : ℕ) (hn : n ≠ 0), G.I.map (G.special.adamsRingHom hn) ≤ G.I := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change G.special.adamsRingHom hn a ∈ G.I
      rw [G.special.coe_adamsRingHom]
      rcases n with _ | _ | k
      · exact absurd rfl hn
      · rw [Nat.zero_add, G.lambda.adams_one]; exact ha
      · let p : Nat.Primes := ⟨(k + 2).minFac, Nat.minFac_prime (by omega)⟩
        have hpdvd : p.val ∣ k + 2 := Nat.minFac_dvd (k + 2)
        let m : ℕ := (k + 2) / p.val
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) p.property.pos
        have hpm : p.val * m = k + 2 := Nat.mul_div_cancel' hpdvd
        have hm_lt : m < k + 2 := Nat.div_lt_self (by omega) p.property.one_lt
        have hm_mem : G.lambda.adams m a ∈ G.I := by
          have h1 := ih m hm_lt hm_pos.ne' (Ideal.mem_map_of_mem _ ha)
          rwa [G.special.coe_adamsRingHom] at h1
        rw [← hpm, ← G.special.adams_adams p.val m a]
        have hphi_mem : G.phi p (G.lambda.adams m a) ∈ G.I * G.J p := by
          rw [← (hGp p).2.2.1]
          exact Ideal.mem_map_of_mem _ hm_mem
        have hle : G.I * G.J p ≤ G.I := Ideal.mul_le_left
        have hphi_eq : G.phi p (G.lambda.adams m a) = G.lambda.adams p.val (G.lambda.adams m a) := by
          rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
        rw [← hphi_eq]
        exact hle hphi_mem
  have hN_res (p : Nat.Primes) :
      Ideal.Quotient.mk G.I (QCrys.qInteger q p.val) = (p.val : C ⧸ G.I) := by
    have hmk_h : Ideal.Quotient.mk G.I h = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hGI ▸ Ideal.mem_span_singleton_self h)
    have hmk_q : Ideal.Quotient.mk G.I q = 1 := by
      rw [map_add, map_one, hmk_h, add_zero]
    rw [QCrys.map_qInteger, hmk_q, QCrys.qInteger_one_left]
  let N : Normalization G :=
    { bounded := hG_bdd
      noetherian := inferInstance
      complete := hG_comp
      principal := Or.inr ⟨h, hh_reg, hGI⟩
      torsionFree := htf
      adams_I := hG_adams_I
      d := fun p => QCrys.qInteger q p.val
      generates := fun p => (hGp p).1.symm
      residue := hN_res }
  -- 3. LambdaAlgebra L on P₁ = C[T] via Wilkerson's criterion
  let ψ : Nat.Primes → (P₁ →+* P₁) :=
    fun p => MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.phi p)) (fun _ => T ^ p.val)
  have hψ_comm : ∀ p ℓ : Nat.Primes, ∀ x : P₁, ψ p (ψ ℓ x) = ψ ℓ (ψ p x) := by
    intro p ℓ
    have hring : (ψ p).comp (ψ ℓ) = (ψ ℓ).comp (ψ p) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C]
        congr 1
        simp only [GlobalPrism.phi, G.special.coe_adamsRingHom, G.special.adams_adams, mul_comm]
      · intro i
        rw [Fin.eq_zero i]
        simp only [RingHom.comp_apply, ψ, map_pow, MvPolynomial.eval₂Hom_X', ← pow_mul, mul_comm]
    exact fun x => RingHom.congr_fun hring x
  have hψ_frob : ∀ p : Nat.Primes, ∀ x : P₁, ∃ y : P₁, ψ p x - x ^ p.val = (p.val : P₁) * y := by
    intro p x
    let S := frobeniusLiftSubring p.property (ψ p)
    suffices hx : x ∈ S from hx
    refine MvPolynomial.induction_on x (fun a => ?_) (fun a b ha hb => S.add_mem ha hb)
      (fun a i ha => ?_)
    · show ∃ y : P₁, ψ p (MvPolynomial.C a) - (MvPolynomial.C a) ^ p.val = (p.val : P₁) * y
      refine ⟨MvPolynomial.C (canonicalDelta G.lambda p a), ?_⟩
      simp only [ψ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← map_pow, ← map_sub]
      have hd := adams_eq_pow_add_delta G.lambda G.special p a
      have hsub : G.phi p a - a ^ p.val = (p.val : C) * canonicalDelta G.lambda p a := by
        rw [GlobalPrism.phi, G.special.coe_adamsRingHom, hd]; ring
      rw [hsub, map_mul, map_natCast]
    · refine S.mul_mem ha ?_
      rw [Fin.eq_zero i]
      show ∃ y : P₁, ψ p T - T ^ p.val = (p.val : P₁) * y
      refine ⟨0, ?_⟩
      simp only [ψ, MvPolynomial.eval₂Hom_X', sub_self, mul_zero]
  obtain ⟨Λ, hΛ_spec, hΛ_adams⟩ := wilkerson_lambdaStructure ψ hψ_comm hψ_frob
  have hΛ_map_lambda : ∀ (n : ℕ) (a : C),
      Λ.lambda n (algebraMap C P₁ a) = algebraMap C P₁ (G.lambda.lambda n a) := by
    intro n a
    refine (preLambdaHom_of_map_adams_prime G.lambda G.special Λ hΛ_spec (algebraMap C P₁)
      (fun p r => ?_) n a).symm
    rw [hΛ_adams p]
    change MvPolynomial.C (G.lambda.adams p.val r) = ψ p (MvPolynomial.C r)
    simp only [ψ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, GlobalPrism.phi,
      G.special.coe_adamsRingHom]
  let L : LambdaAlgebra G P₁ := ⟨Λ, hΛ_spec, hΛ_map_lambda⟩
  have hL_adams_T : ∀ (n : ℕ), n ≠ 0 → L.lambda.adams n T = T ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases n with _ | _ | k
      · exact absurd rfl hn
      · rw [Nat.zero_add, L.lambda.adams_one, pow_one]; rfl
      · let p : Nat.Primes := ⟨(k + 2).minFac, Nat.minFac_prime (by omega)⟩
        have hpdvd : p.val ∣ k + 2 := Nat.minFac_dvd (k + 2)
        let m : ℕ := (k + 2) / p.val
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) p.property.pos
        have hpm : p.val * m = k + 2 := Nat.mul_div_cancel' hpdvd
        have hm_lt : m < k + 2 := Nat.div_lt_self (by omega) p.property.one_lt
        rw [← hpm, ← L.special.adams_adams p.val m T,
          ih m hm_lt hm_pos.ne', hΛ_adams p]
        simp only [ψ, map_pow, MvPolynomial.eval₂Hom_X', ← pow_mul]
  -- 4. AdamsPresentation U on P₁ → C ⧸ G.I
  let ε : P₁ →ₐ[C] (C ⧸ G.I) := MvPolynomial.aeval (fun _ => (0 : C ⧸ G.I))
  have hε_ringHom : ε.toRingHom = MvPolynomial.eval₂Hom (Ideal.Quotient.mk G.I) (fun _ => 0) := rfl
  have hε_onto : Function.Surjective ε := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨MvPolynomial.C a, ?_⟩
    exact MvPolynomial.aeval_C _ a
  have hε_cc : ε.toRingHom = (Ideal.Quotient.mk G.I).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ε (MvPolynomial.C a) = Ideal.Quotient.mk G.I (MvPolynomial.constantCoeff (MvPolynomial.C a))
      rw [MvPolynomial.aeval_C, MvPolynomial.constantCoeff_C]; rfl
    · intro i
      change ε (MvPolynomial.X i) = Ideal.Quotient.mk G.I (MvPolynomial.constantCoeff (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X, map_zero]
  have hε_ker : RingHom.ker ε.toRingHom =
      G.I.map (algebraMap C P₁) ⊔ Ideal.span {x : P₁ | x ∈ ([T] : List P₁)} := by
    apply le_antisymm
    · intro f hf
      have hcc_mem : MvPolynomial.constantCoeff f ∈ G.I := by
        rw [RingHom.mem_ker, hε_cc, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hf
        exact hf
      have h1 : MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ G.I.map (algebraMap C P₁) :=
        Ideal.mem_map_of_mem _ hcc_mem
      have h2 : f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
          Ideal.span {x : P₁ | x ∈ ([T] : List P₁)} := by
        have hset : ({x : P₁ | x ∈ ([T] : List P₁)} : Set P₁) = {T} := by
          ext x; simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff]
        rw [hset]
        refine MvPolynomial.induction_on (motive := fun f : P₁ =>
            f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ Ideal.span {T})
          f (fun a => ?_) (fun a b ha hb => ?_) (fun a i _ => ?_)
        · rw [MvPolynomial.constantCoeff_C, sub_self]
          exact zero_mem _
        · rw [map_add, map_add]
          have hrew : a + b - (MvPolynomial.C (MvPolynomial.constantCoeff a) +
              MvPolynomial.C (MvPolynomial.constantCoeff b)) =
              (a - MvPolynomial.C (MvPolynomial.constantCoeff a)) +
              (b - MvPolynomial.C (MvPolynomial.constantCoeff b)) := by ring
          rw [hrew]
          exact add_mem ha hb
        · rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero, Fin.eq_zero i]
          exact Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self T)
      have hsplit : f = MvPolynomial.C (MvPolynomial.constantCoeff f) +
          (f - MvPolynomial.C (MvPolynomial.constantCoeff f)) := by ring
      rw [hsplit]
      exact Submodule.add_mem_sup h1 h2
    · refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change ε (MvPolynomial.C a) = 0
        rw [MvPolynomial.aeval_C]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      · rw [Ideal.span_le]
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_singleton] at hx
        subst hx
        change ε T = 0
        exact MvPolynomial.aeval_X _ 0
  have hP₁_flat : Module.Flat C P₁ := Module.Flat.of_free
  have hP₁_ft : Algebra.FiniteType C P₁ := by
    refine ⟨⟨{T}, eq_top_iff.mpr fun f _ => ?_⟩⟩
    refine MvPolynomial.induction_on f (fun a => Subalgebra.algebraMap_mem _ a)
      (fun a b ha hb => add_mem ha hb) (fun a i ha => ?_)
    rw [Fin.eq_zero i]
    exact mul_mem ha (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self T)))
  have hU_reg : FibreRegular P₁ G [T] := by
    intro p a _ _ fibre inc z hz
    let S := Localization.AtPrime z.asIdeal
    let tLoc : S := algebraMap fibre S (inc T)
    have hzT : inc T ∈ z.asIdeal := hz T (List.mem_singleton_self T)
    obtain ⟨e, heX⟩ := fiberMvPolyOneRingEquiv_exists a.asIdeal
    have : IsDomain fibre := Function.Injective.isDomain e.toRingHom e.injective
    have hle_nzd : z.asIdeal.primeCompl ≤ nonZeroDivisors fibre :=
      fun x hx => mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ z.asIdeal.zero_mem))
    have : IsDomain S := IsLocalization.isDomain_localization hle_nzd
    have hinj_S : Function.Injective (algebraMap fibre S) := IsLocalization.injective S hle_nzd
    have hincT_ne : inc T ≠ 0 := by
      intro h0
      have hX : (Polynomial.X : Polynomial a.asIdeal.ResidueField) = 0 := by
        rw [← heX]
        exact (congrArg e h0).trans (map_zero e)
      exact Polynomial.X_ne_zero hX
    have htLoc_ne : tLoc ≠ 0 := fun h0 => hincT_ne (hinj_S (h0.trans (map_zero _).symm))
    have htLoc_reg : IsSMulRegular S tLoc := fun x y hxy => mul_left_cancel₀ htLoc_ne hxy
    have htLoc_not_unit : ¬ IsUnit tLoc := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff S z.asIdeal]
      exact fun hmem => hmem hzT
    refine ⟨⟨fun i hi => ?_⟩, ?_⟩
    · have hi0 : i = 0 := by
        simp only [List.length_map, List.length_singleton] at hi
        omega
      subst hi0
      show IsSMulRegular (S ⧸ (Ideal.ofList ([] : List S) • (⊤ : Submodule S S))) tLoc
      have hbot : (Ideal.ofList ([] : List S) • (⊤ : Submodule S S)) = ⊥ := by
        rw [smul_eq_mul, Ideal.mul_top, Ideal.ofList_nil]
      let eqBot : (S ⧸ (Ideal.ofList ([] : List S) • (⊤ : Submodule S S))) ≃ₗ[S] S :=
        Submodule.quotEquivOfEqBot _ hbot
      intro x y hxy
      apply eqBot.injective
      apply htLoc_reg
      have h1 := congrArg eqBot hxy
      rwa [map_smul, map_smul] at h1
    · intro htop
      rw [List.map_singleton] at htop
      have hspan : Ideal.ofList [tLoc] • (⊤ : Submodule S S) = Ideal.span {tLoc} := by
        rw [smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
      rw [hspan] at htop
      exact htLoc_not_unit (Ideal.span_singleton_eq_top.mp htop.symm)
  let U : AdamsPresentation L (C ⧸ G.I) :=
    { flat := hP₁_flat
      finiteType := hP₁_ft
      ε := ε
      onto := hε_onto
      equations := [T]
      kernel := hε_ker
      regular := hU_reg }
  -- 5. GlobalCompatible
  have hU_gc : U.GlobalCompatible := by
    refine ⟨fun ℓ => ?_, fun ℓ p hne => ?_⟩
    · rw [Ideal.map_le_iff_le_comap, AdamsPresentation.K, U.kernel]
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        simp only [Ideal.mem_comap]
        rw [L.special.coe_adamsRingHom, hΛ_adams ℓ]
        change ψ ℓ (MvPolynomial.C a) ∈ G.I.map (algebraMap C P₁) ⊔ Ideal.span {x : P₁ | x ∈ U.equations}
        simp only [ψ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        have hphi_mem : G.phi ℓ a ∈ G.I := by
          have h1 : G.phi ℓ a ∈ G.I * G.J ℓ := by
            rw [← (hGp ℓ).2.2.1]; exact Ideal.mem_map_of_mem _ ha
          exact Ideal.mul_le_left h1
        exact (le_sup_left : G.I.map (algebraMap C P₁) ≤ _) (Ideal.mem_map_of_mem _ hphi_mem)
      · rw [Ideal.span_le]
        intro x hx
        change x ∈ ([T] : List P₁) at hx
        rw [List.mem_singleton] at hx
        subst hx
        change L.special.adamsRingHom ℓ.property.ne_zero T ∈
          G.I.map (algebraMap C P₁) ⊔ Ideal.span {x : P₁ | x ∈ U.equations}
        rw [L.special.coe_adamsRingHom, hL_adams_T ℓ.val ℓ.property.ne_zero]
        have hT_mem : T ∈ Ideal.span {x : P₁ | x ∈ U.equations} :=
          Ideal.subset_span (List.mem_singleton_self T)
        have hpow : T ^ ℓ.val = T ^ (ℓ.val - 1) * T := by
          rw [← pow_succ, Nat.sub_add_cancel ℓ.property.pos]
        rw [hpow]
        exact (le_sup_right : Ideal.span _ ≤ _) (Ideal.mul_mem_left _ _ hT_mem)
    · have hphi_q : G.phi ℓ q = q ^ ℓ.val := by
        have hcc : PowerSeries.constantCoeff (q ^ ℓ.val - 1) = 0 := by
          rw [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
            sub_self]
        have hsub : PowerSeries.HasSubst (q ^ ℓ.val - 1) :=
          PowerSeries.HasSubst.of_constantCoeff_zero' hcc
        rw [map_add, map_one, (hGp ℓ).2.1 h, PowerSeries.subst_X hsub]
        ring
      have hphi_qInt : G.phi ℓ (QCrys.qInteger q p.val) = QCrys.qInteger (q ^ ℓ.val) p.val := by
        rw [QCrys.map_qInteger, hphi_q]
      let n : ℕ := p.val * ℓ.val
      have hmul_C : QCrys.qInteger (q ^ ℓ.val) p.val =
          QCrys.qInteger q p.val * Polynomial.aeval q (Polynomial.cyclotomic n ℤ) := by
        have h1 := congrArg (Polynomial.aeval q) (qInteger_pow_eq_mul_cyclotomic p ℓ hne)
        simpa only [QCrys.map_qInteger, map_mul, map_pow, Polynomial.aeval_X] using h1
      have hu : IsUnit (Polynomial.aeval q (Polynomial.cyclotomic n ℤ)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        have hev : PowerSeries.constantCoeff (Polynomial.aeval q (Polynomial.cyclotomic n ℤ)) =
            Polynomial.eval 1 (Polynomial.cyclotomic n ℤ) := by
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
          have hcomp : PowerSeries.constantCoeff.comp (algebraMap ℤ C) = RingHom.id ℤ := by
            ext; rfl
          have hcq : PowerSeries.constantCoeff q = 1 := by
            rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
          rw [hcomp, hcq]
          rfl
        have hne1 : n ≠ 1 := by
          dsimp only [n]
          have := p.property.two_le; have := ℓ.property.two_le; nlinarith
        rw [hev, Polynomial.eval_one_cyclotomic_of_not_isPrimePow hne1
          (not_isPrimePow_mul_distinct_primes p ℓ hne)]
        exact isUnit_one
      rw [(hGp p).1, Ideal.map_span, Set.image_singleton, hphi_qInt, hmul_C,
        Ideal.span_singleton_mul_right_unit hu]
  -- 6. Regularity of primeDenoms & allDenoms in P₁
  have hC_reg (c : C) (hc : IsLeftRegular c) : IsLeftRegular (MvPolynomial.C c : P₁) := by
    intro x y hxy
    apply MvPolynomial.ext
    intro d
    have hd := congrArg (fun p : P₁ => p.coeff d) hxy
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hd
    exact hc hd
  have hprimeDenoms_nzd (p : Nat.Primes) : N.primeDenoms P₁ p ≤ nonZeroDivisors P₁ := by
    refine sup_le ?_ ?_
    · rw [Submonoid.powers_le]
      exact mem_nonZeroDivisors_natCast_of_isAddTorsionFree p.property.ne_zero
    · rw [Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      change MvPolynomial.C (N.denom p j) ∈ nonZeroDivisors P₁
      rw [mem_nonZeroDivisors_iff_left]
      intro x hx
      exact hC_reg (N.denom p j) (N.denom_regular p j) (by dsimp only; rw [hx, mul_zero])
  have hallDenoms_nzd : N.allDenoms P₁ ≤ nonZeroDivisors P₁ := by
    rw [Normalization.allDenoms, Submonoid.map_le_iff_le_comap, Normalization.denoms]
    refine sup_le ?_ ?_
    · rw [Submonoid.map_le_iff_le_comap]
      intro z hz
      change algebraMap C P₁ (z : C) ∈ nonZeroDivisors P₁
      rw [map_intCast, mem_nonZeroDivisors_iff_left]
      have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
      intro x hx
      have habs : (z.natAbs : P₁) * x = (z.natAbs : P₁) * 0 := by
        rw [mul_zero]
        rcases Int.natAbs_eq z with hz_eq | hz_eq
        · rwa [hz_eq, Int.cast_natCast] at hx
        · rw [hz_eq, Int.cast_neg, Int.cast_natCast, neg_mul, neg_eq_zero] at hx
          exact hx
      exact eq_of_nsmul_eq_nsmul_of_addCommute (Int.natAbs_ne_zero.mpr hz0) (AddCommute.all _ _)
        (by simpa only [nsmul_eq_mul] using habs)
    · rw [Submonoid.closure_le]
      rintro _ ⟨⟨p, j⟩, rfl⟩
      change MvPolynomial.C (N.denom p j) ∈ nonZeroDivisors P₁
      rw [mem_nonZeroDivisors_iff_left]
      intro x hx
      exact hC_reg (N.denom p j) (N.denom_regular p j) (by dsimp only; rw [hx, mul_zero])
  -- 7. Non-constancy of N.fraction L 2 T
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hfrac_nonconst : ∀ a : C, N.fraction L p2 T ≠ algebraMap P₁ _ (MvPolynomial.C a) := by
    intro a heq
    have hspec : algebraMap P₁ (Localization (N.primeDenoms P₁ p2)) (algebraMap C P₁ (N.d p2)) *
        N.fraction L p2 T = algebraMap P₁ _ (L.lambda.adams p2.val T) := by
      rw [Normalization.fraction, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P₁ p2)) _ _
    rw [heq, ← map_mul] at hspec
    have hP1_eq : algebraMap C P₁ (N.d p2) * MvPolynomial.C a = L.lambda.adams p2.val T :=
      IsLocalization.injective (Localization (N.primeDenoms P₁ p2)) (hprimeDenoms_nzd p2) hspec
    rw [hL_adams_T 2 (by omega)] at hP1_eq
    have hcoeff := congrArg (fun p : P₁ => p.coeff (Finsupp.single (0 : Fin 1) 2)) hP1_eq
    have hLHS : (algebraMap C P₁ (N.d p2) * MvPolynomial.C a).coeff (Finsupp.single (0 : Fin 1) 2) = 0 := by
      rw [MvPolynomial.algebraMap_eq, ← map_mul, MvPolynomial.coeff_C,
        ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr (by decide)))]
    have hRHS : (T ^ 2).coeff (Finsupp.single (0 : Fin 1) 2) = 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun hne => absurd rfl hne]
    rw [hLHS, hRHS] at hcoeff
    exact zero_ne_one hcoeff
  -- 8. Closed fibre point (a, z) above (2, h)
  have hpoint : ∃ a : PrimeSpectrum C, (2 : C) ∈ a.asIdeal ∧ G.I ≤ a.asIdeal ∧
      ∃ z : PrimeSpectrum (a.asIdeal.Fiber P₁),
        Algebra.TensorProduct.includeRight (R := C) (A := a.asIdeal.ResidueField) T ∈ z.asIdeal := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let ev2 : C →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp PowerSeries.constantCoeff
    let a : PrimeSpectrum C := ⟨RingHom.ker ev2, RingHom.ker_isPrime ev2⟩
    have : a.asIdeal.IsPrime := a.isPrime
    have ha2 : (2 : C) ∈ a.asIdeal := by
      show (Int.castRingHom (ZMod 2)) (PowerSeries.constantCoeff (2 : C)) = 0
      rw [map_ofNat, map_ofNat]
      exact ZMod.natCast_self 2
    have haI : G.I ≤ a.asIdeal := by
      rw [hGI, Ideal.span_le]
      rintro _ rfl
      show ev2 h = 0
      simp only [ev2, RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]
    obtain ⟨e, heX⟩ := fiberMvPolyOneRingEquiv_exists a.asIdeal
    let ev0 : a.asIdeal.Fiber P₁ →+* a.asIdeal.ResidueField :=
      (Polynomial.evalRingHom 0).comp e.toRingHom
    let z : PrimeSpectrum (a.asIdeal.Fiber P₁) := ⟨RingHom.ker ev0, RingHom.ker_isPrime ev0⟩
    refine ⟨a, ha2, haI, z, ?_⟩
    show ev0 (Algebra.TensorProduct.includeRight T) = 0
    simp only [ev0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      heX, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  -- 9. Nonvanishing of formal variable evaluation at p = 2
  have hvar_ne : ∃ i : Fin U.equations.length, U.equations.get i = T ∧
      (U.factorEval_exists N p2).exists.choose (U.formalVariable N p2 i 0) ≠ 0 := by
    refine ⟨⟨0, by simp only [U, List.length_singleton]; exact Nat.zero_lt_one⟩, rfl, ?_⟩
    intro h0
    have hval := (U.factorEval_exists N p2).exists.choose_spec
      ⟨0, by simp only [U, List.length_singleton]; exact Nat.zero_lt_one⟩ 0
    rw [h0] at hval
    change (0 : Localization (N.allDenoms P₁)) =
      N.includeLocalization p2 (N.fraction L p2 T) at hval
    have hspec : algebraMap P₁ (Localization (N.primeDenoms P₁ p2)) (algebraMap C P₁ (N.d p2)) *
        N.fraction L p2 T = algebraMap P₁ _ (L.lambda.adams p2.val T) := by
      rw [Normalization.fraction, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P₁ p2)) _ _
    have hinc_alg (r : P₁) :
        N.includeLocalization p2 (algebraMap P₁ (Localization (N.primeDenoms P₁ p2)) r) =
          algebraMap P₁ (Localization (N.allDenoms P₁)) r := by
      rw [Normalization.includeLocalization, IsLocalization.map_eq (N.primeDenoms_le p2),
        RingHom.id_apply]
    have hinc := congrArg (N.includeLocalization p2) hspec
    rw [map_mul, hinc_alg, hinc_alg, ← hval, mul_zero] at hinc
    have hT2 : L.lambda.adams p2.val T = 0 :=
      IsLocalization.injective (Localization (N.allDenoms P₁)) hallDenoms_nzd
        (hinc.symm.trans (map_zero _).symm)
    rw [hL_adams_T 2 (by omega)] at hT2
    have hcoeff := congrArg (fun p : P₁ => p.coeff (Finsupp.single (0 : Fin 1) 2)) hT2
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr fun hne => absurd rfl hne, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  -- 10. Base target M and evaluation map f : P₁ → C at T = 0
  let M : LambdaAlgebra G C := ⟨G.lambda, G.special, fun _ _ => rfl⟩
  let f0 : P₁ →+* C := MvPolynomial.eval₂Hom (RingHom.id C) (fun _ => 0)
  have hf0_lam : ∀ (n : ℕ) (x : P₁), f0 (L.lambda.lambda n x) = M.lambda.lambda n (f0 x) := by
    refine preLambdaHom_of_map_adams_prime L.lambda L.special M.lambda M.special f0 fun p x => ?_
    have hring : f0.comp (L.special.adamsRingHom p.property.ne_zero) =
        (M.special.adamsRingHom p.property.ne_zero).comp f0 := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change f0 (L.special.adamsRingHom p.property.ne_zero (MvPolynomial.C a)) =
          M.special.adamsRingHom p.property.ne_zero (f0 (MvPolynomial.C a))
        rw [L.special.coe_adamsRingHom, M.special.coe_adamsRingHom, hΛ_adams p]
        simp only [ψ, f0, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.id_apply,
          GlobalPrism.phi, G.special.coe_adamsRingHom]
        rfl
      · intro i
        rw [Fin.eq_zero i]
        change f0 (L.special.adamsRingHom p.property.ne_zero T) =
          M.special.adamsRingHom p.property.ne_zero (f0 T)
        rw [L.special.coe_adamsRingHom, hL_adams_T p.val p.property.ne_zero]
        simp only [f0, map_pow, MvPolynomial.eval₂Hom_X', zero_pow p.property.ne_zero, map_zero]
    have hEq := RingHom.congr_fun hring x
    simpa only [RingHom.comp_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom] using hEq
  let f : PreLambdaHom L.lambda M.lambda := ⟨f0, hf0_lam⟩
  have hfK : U.K ≤ M.divisibilityIdeal.comap f.toRingHom := by
    rw [AdamsPresentation.K, U.kernel]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, LambdaAlgebra.divisibilityIdeal, Ideal.mem_iInf]
      intro p
      change G.phi p (f0 (MvPolynomial.C a)) ∈ (G.J p).map (RingHom.id C)
      simp only [f0, MvPolynomial.eval₂Hom_C, RingHom.id_apply, Ideal.map_id]
      have h1 : G.phi p a ∈ G.I * G.J p := by
        rw [← (hGp p).2.2.1]; exact Ideal.mem_map_of_mem _ ha
      exact Ideal.mul_le_right h1
    · rw [Ideal.span_le]
      intro x hx
      change x ∈ ([T] : List P₁) at hx
      rw [List.mem_singleton] at hx
      subst hx
      change f0 T ∈ M.divisibilityIdeal
      simp only [f0, MvPolynomial.eval₂Hom_X']
      exact zero_mem _
  -- Assemble all 13 conjuncts
  exact ⟨G, N, L, U, M, hGI, hG_crys, fun p => ⟨rfl, (hGp p).2.1⟩, rfl, hε_ringHom,
    hL_adams_T, hU_gc, hfrac_nonconst, hpoint, hvar_ne, rfl, fun p => N.denom_regular p 0,
    f, rfl, hfK⟩
end Cyclotomic

section

/-- A multiplicative system of endomorphisms on a torsion-free ring lifting Frobenius
at the primes is realized by a special λ-structure, including at composite indices.
This form of the criterion also gives the Adams stability needed for normalization. -/
theorem specialLambda_of_frobenius_lifts {R : Type*} [CommRing R] [IsAddTorsionFree R]
    (ψ : ℕ → R →+* R) (hone : ∀ x, ψ 1 x = x)
    (hmul : ∀ n m x, ψ n (ψ m x) = ψ (n * m) x)
    (hfrob : ∀ p : Nat.Primes, ∀ x, (p.val : R) ∣ ψ p.val x - x ^ p.val) :
    ∃ Λ : PreLambdaStructure R, Λ.IsSpecial ∧ ∀ n, n ≠ 0 → ∀ x, Λ.adams n x = ψ n x := by
  obtain ⟨Λ, hs, hp⟩ := wilkerson_lambdaStructure (fun p => ψ p.val)
    (fun p q x => by rw [hmul, hmul, Nat.mul_comm]) hfrob
  refine ⟨Λ, hs, fun n hn => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      intro x
      rw [Λ.adams_one, hone]
      rfl
    let p : Nat.Primes := ⟨n.minFac, Nat.minFac_prime h⟩
    have hd : p.val ∣ n := Nat.minFac_dvd _
    have hl : n / p.val < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) p.property.one_lt
    have he : p.val * (n / p.val) = n := Nat.mul_div_cancel' hd
    have h0 : n / p.val ≠ 0 := (mul_ne_zero_iff.mp (he.symm ▸ hn : p.val * (n / p.val) ≠ 0)).2
    intro x
    calc
      Λ.adams n x = Λ.adams p.val (Λ.adams (n / p.val) x) := by rw [hs.adams_adams, he]
      _ = ψ n x := by rw [hp p, ih _ hl h0, hmul, he]

end

end Masullo.ADIV
