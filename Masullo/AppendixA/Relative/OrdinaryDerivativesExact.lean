module

public import Masullo.AppendixA.Relative.GaussManin

/-! The base Jackson operator under inverse Taylor on a rationalized relative graph. -/

public section

noncomputable section

namespace Masullo.ADI.Scholze

open Masullo.ADII (h)
open Masullo.ADII.Scholze (ZFrame)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise

local notation "S" => Polynomial ℤ
local notation "E(" p ", " m ", " P ")" => envelopeHPrec p (RelPres.idealAt p P) m
local notation "L(" p ", " m ", " P ")" => Localization.Away (((p : ℕ) : E(p, m, P)))

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}

section

private theorem sw331_97_localized (p : Nat.Primes) (m : ℕ) (P : RelPres F) :
    IsLocalizedModule (Submonoid.powers ((p : ℕ) : S))
      ((Algebra.linearMap E(p, m, P) L(p, m, P)).restrictScalars S) := by
  have : IsLocalizedModule (Submonoid.powers (algebraMap S E(p, m, P) ((p : ℕ) : S)))
      (Algebra.linearMap E(p, m, P) L(p, m, P)) := by
    rw [map_natCast]
    infer_instance
  exact IsLocalizedModule.restrictScalars_powers _ _

end

/-- Paper: Complete Lemma A.7.3.10, p. 580. The graph Jackson operator after inverting `p`. -/
def graphJacksonAway (p : Nat.Primes) (m : ℕ) (P : RelPres F) (t : Fin (d + P.n)) :
    L(p, m, P) →ₗ[S] L(p, m, P) := by
  let f := (Algebra.linearMap E(p, m, P) L(p, m, P)).restrictScalars S
  letI := sw331_97_localized p m P
  exact IsLocalizedModule.map (Submonoid.powers ((p : ℕ) : S)) f f
    (jacksonHPrec p (P.idealAt p) m t)

/-- Paper: Complete Lemma A.7.3.10, p. 580. On integral graph coefficients the localized
Jackson operator acts by the original Jackson operator. -/
theorem graphJacksonAway_apply (p : Nat.Primes) (m : ℕ) (P : RelPres F)
    (t : Fin (d + P.n)) (b : E(p, m, P)) :
    graphJacksonAway p m P t (algebraMap E(p, m, P) L(p, m, P) b) =
      algebraMap E(p, m, P) L(p, m, P) (jacksonHPrec p (P.idealAt p) m t b) := by
  let f := (Algebra.linearMap E(p, m, P) L(p, m, P)).restrictScalars S
  have := sw331_97_localized p m P
  exact IsLocalizedModule.map_apply (Submonoid.powers ((p : ℕ) : S)) f f
    (jacksonHPrec p (P.idealAt p) m t) b

/-- Paper: Complete Lemma A.7.3.10, p. 580, display (A.7.3.6). The ordinary derivation on
the localized graph, recovered from its Jackson operator and linear over the deformation scalars. -/
def graphOrdinaryDerivative (p : Nat.Primes) (m : ℕ) (P : RelPres F) (t : Fin (d + P.n)) :
    Derivation S L(p, m, P) L(p, m, P) := by
  let D := (exists_graphDerivative p m P).choose t
  refine
    { toFun := D
      map_add' := map_add D
      map_smul' := fun s b ↦ ?_
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  let poly : MvPolynomial (Fin (d + P.n)) S →+* L(p, m, P) :=
    (algebraMap E(p, m, P) L(p, m, P)).comp
      ((rectSystem p (envelopeAlg p (P.idealAt p)) m).of.comp
        ((algebraMap (MvPolynomial (Fin (d + P.n)) (Sp p)) (envelopeAlg p (P.idealAt p))).comp
          (toSp p _).toRingHom))
  have hconst : D (poly (MvPolynomial.C s)) = poly (MvPolynomial.pderiv t (MvPolynomial.C s)) :=
    (exists_graphDerivative p m P).choose_spec.2.1 t (MvPolynomial.C s)
  have hpoly : poly (MvPolynomial.C s) = algebraMap S L(p, m, P) s := by
    change algebraMap E(p, m, P) L(p, m, P) ((rectSystem p (envelopeAlg p (P.idealAt p)) m).of
        (algebraMap (MvPolynomial (Fin (d + P.n)) (Sp p)) (envelopeAlg p (P.idealAt p))
          (toSp p _ (MvPolynomial.C s)))) = _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin (d + P.n)) (Sp p)) (envelopeAlg p (P.idealAt p))]
    rfl
  rw [MvPolynomial.pderiv_C, map_zero, hpoly] at hconst
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz, hconst, smul_zero,
    add_zero, smul_eq_mul]

/-- Paper: Complete Lemma A.7.3.10, p. 580. The derivative is the one recovered by
the logarithmic formula (A.7.3.6). -/
theorem graphOrdinaryDerivative_apply (p : Nat.Primes) (m : ℕ) (P : RelPres F)
    (t : Fin (d + P.n)) (b : L(p, m, P)) :
    graphOrdinaryDerivative p m P t b = (exists_graphDerivative p m P).choose t b := by rfl

/-- Paper: Complete Lemma A.7.3.10, p. 580. Inverse Taylor on the coefficient of `dw_J`
is the product of the inverse Taylor operators of the fibre coordinates in `J`. -/
def relativeGraphInverseTaylor (p : Nat.Primes) (m : ℕ) (P : RelPres F) {r : ℕ}
    (J : Fin r ↪o Fin P.n) : L(p, m, P) →ₗ[S] L(p, m, P) :=
  (List.ofFn fun k ↦
    let j := Fin.natAdd d (J k)
    taylorInv L(p, m, P) (algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) j))
      (graphOrdinaryDerivative p m P j).toLinearMap m).prod

/-- Paper: Complete Lemma A.7.3.10, p. 580. The coefficient formula for the relative
inverse Taylor operator. -/
theorem relativeGraphInverseTaylor_def (p : Nat.Primes) (m : ℕ) (P : RelPres F) {r : ℕ}
    (J : Fin r ↪o Fin P.n) :
    relativeGraphInverseTaylor p m P J =
      (List.ofFn fun k ↦
        let j := Fin.natAdd d (J k)
        taylorInv L(p, m, P) (algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) j))
          (graphOrdinaryDerivative p m P j).toLinearMap m).prod := by rfl

/-- Paper: Complete Lemma A.7.3.10, p. 580, display (A.7.3.7). Every factorial in
the finite Taylor formulas is invertible on the graph after inverting `p`. -/
theorem graphTaylor_factorial_isUnit (p : Nat.Primes) (m : ℕ) (P : RelPres F) (k : ℕ) :
    IsUnit (((k + 1).factorial : ℕ) : L(p, m, P)) := by
  suffices ∀ n : ℕ, n ≠ 0 → IsUnit (n : L(p, m, P)) from
    this _ (Nat.factorial_ne_zero _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdiv : (p : ℕ) ∣ n
    · obtain ⟨a, rfl⟩ := hdiv
      have ha : a ≠ 0 := fun hzero ↦ hn (by rw [hzero, mul_zero])
      have hlt : a < (p : ℕ) * a := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ha) p.property.one_lt
      have hp : IsUnit (algebraMap E(p, m, P) L(p, m, P) ((p : ℕ) : E(p, m, P))) :=
        IsLocalization.Away.algebraMap_isUnit _
      rw [map_natCast] at hp
      rw [Nat.cast_mul]
      exact hp.mul (ih a hlt ha)
    · have hdivZ : ¬ ((p : ℕ) : ℤ) ∣ (n : ℤ) := fun h ↦ hdiv (Int.ofNat_dvd.mp h)
      have hu := isUnit_intCast_Sp p (n : ℤ) hdivZ
      let toGraph : Sp p →+* L(p, m, P) :=
        (algebraMap E(p, m, P) L(p, m, P)).comp
          ((rectSystem p (envelopeAlg p (P.idealAt p)) m).of.comp
            (algebraMap (Sp p) (envelopeAlg p (P.idealAt p))))
      simpa only [map_intCast, Int.cast_natCast, map_natCast] using hu.map toGraph

section

open Polynomial


private theorem ode338_unique {W : Type*} [Ring W] (H T : W) (hH : ∀ w, Commute H w) (m : ℕ)
    (hm : H ^ m = 0) (c : ℕ → W) (hc0 : c 0 = 1) (X Y : W)
    (hXY : ∑ a ∈ Finset.range m, c a * H ^ a * (X * (T * X) ^ a) =
      ∑ a ∈ Finset.range m, c a * H ^ a * (Y * (T * Y) ^ a)) : X = Y := by
  have key : ∀ n, ∃ Z, X - Y = H ^ n * Z := by
    intro n
    induction n with
    | zero => exact ⟨X - Y, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨Z, hZ⟩ := ih
      have hstep : ∀ a, ∃ U, X * (T * X) ^ a - Y * (T * Y) ^ a = H ^ n * U := by
        intro a
        induction a with
        | zero => exact ⟨Z, by rw [pow_zero, pow_zero, mul_one, mul_one, hZ]⟩
        | succ a ih =>
          obtain ⟨U, hU⟩ := ih
          refine ⟨U * (T * X) + Y * (T * Y) ^ a * T * Z, ?_⟩
          have h1 := ((hH (Y * (T * Y) ^ a * T)).pow_left n).eq
          have h2 : H ^ n * (Y * (T * Y) ^ a * T * Z) = Y * (T * Y) ^ a * T * (X - Y) := by
            rw [← mul_assoc, h1, mul_assoc _ (H ^ n), ← hZ]
          rw [mul_add, ← mul_assoc, ← hU, h2, pow_succ, pow_succ]
          noncomm_ring
      choose U hU using hstep
      rcases m with _ | m
      · exact ⟨0, by rw [← one_mul (X - Y), ← pow_zero H, hm, zero_mul, mul_zero]⟩
      · refine ⟨-∑ a ∈ Finset.range m, c (a + 1) * H ^ a * U (a + 1), ?_⟩
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_range_succ'] at hXY
        simp only [← mul_sub, hU, hc0, pow_zero, one_mul, mul_one] at hXY
        rw [eq_neg_of_add_eq_zero_right hXY, mul_neg, Finset.mul_sum]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ ?_)
        have h2 := ((hH (c (a + 1) * H ^ a)).pow_left (n + 1)).eq
        rw [← mul_assoc, ← mul_assoc (H ^ (n + 1)), h2, mul_assoc (c _) (H ^ (a + 1)), ← pow_add,
          mul_assoc (c _) (H ^ a), ← pow_add, Nat.add_right_comm a 1 n, Nat.add_assoc a n 1]
  obtain ⟨Z, hZ⟩ := key m
  rw [hm, zero_mul] at hZ
  exact sub_eq_zero.mp hZ

private def ode338_q (k : ℕ) : ℚ[X] := ∏ i ∈ Finset.range k, (Polynomial.X - C ((i : ℚ) + 1))

private def ode338_G (m : ℕ) : ℚ[X][X] :=
  ∑ k ∈ Finset.range m, C (C (((k + 1).factorial : ℚ)⁻¹) * ode338_q k) * Polynomial.X ^ k

private theorem ode338_q_eval (n k : ℕ) : (n : ℚ) * (((k + 1).factorial : ℚ)⁻¹ * (ode338_q k).eval (n : ℚ)) =
    (n.choose (k + 1) : ℚ) := by
  have h1 : (n : ℚ) * (ode338_q k).eval (n : ℚ) = (n.descFactorial (k + 1) : ℚ) := by
    induction k with
    | zero => simp [ode338_q]
    | succ k ih =>
      rw [ode338_q, Finset.prod_range_succ, ← ode338_q, eval_mul, ← mul_assoc, ih, Nat.descFactorial_succ n (k + 1)]
      simp only [eval_sub, eval_X, eval_C]
      rcases le_or_gt (k + 1) n with h | h
      · push_cast [Nat.cast_sub h]; ring
      · rw [Nat.descFactorial_of_lt h]; simp
  rw [mul_left_comm, h1, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

private theorem ode338_geom (n : ℕ) : ∑ j ∈ Finset.range n, (1 + Polynomial.X : ℚ[X]) ^ j =
    ∑ k ∈ Finset.range n, C (n.choose (k + 1) : ℚ) * Polynomial.X ^ k := by
  have h1 := mul_geom_sum (1 + Polynomial.X : ℚ[X]) n
  rw [add_sub_cancel_left] at h1
  refine mul_left_cancel₀ (X_ne_zero (R := ℚ)) (h1.trans ?_)
  rw [add_comm (1 : ℚ[X]), add_pow, Finset.sum_range_succ', Finset.mul_sum]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [C_eq_natCast, pow_succ]; ring

private theorem ode338_coeffS (f : ℕ → ℚ) (m i : ℕ) :
    (∑ k ∈ Finset.range m, C (f k) * Polynomial.X ^ k).coeff i = if i < m then f i else 0 := by
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

private theorem ode338_geom_dvd (n m : ℕ) : (Polynomial.X : ℚ[X]) ^ m ∣
    (∑ k ∈ Finset.range m, C (n.choose (k + 1) : ℚ) * Polynomial.X ^ k) -
      ∑ j ∈ Finset.range n, (1 + Polynomial.X : ℚ[X]) ^ j := by
  rw [ode338_geom, X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub, ode338_coeffS, ode338_coeffS, ite_eq_left hi]
  split_ifs with h
  · exact sub_self _
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

private theorem ode338_main_poly (m : ℕ) : (Polynomial.X : ℚ[X][X]) ^ m ∣
    ∑ a ∈ Finset.range m, C (C ((-1 : ℚ) ^ a / (a + 1))) * Polynomial.X ^ a * (ode338_G m * (C Polynomial.X * ode338_G m) ^ a) -
      ∑ a ∈ Finset.range m, C (C ((-1 : ℚ) ^ a / (a + 1))) * Polynomial.X ^ a := by
  set Q := ∑ a ∈ Finset.range m, C (C ((-1 : ℚ) ^ a / (a + 1))) * Polynomial.X ^ a *
    (ode338_G m * (C Polynomial.X * ode338_G m) ^ a) - ∑ a ∈ Finset.range m, C (C ((-1 : ℚ) ^ a / (a + 1))) * Polynomial.X ^ a with hQ
  rw [X_pow_dvd_iff]
  intro i hi
  refine (mul_eq_zero.mp (?_ : Polynomial.X * Q.coeff i = 0)).resolve_left X_ne_zero
  have hinf : Set.Infinite (Set.range ((↑) : ℕ → ℚ)) := Set.infinite_range_of_injective Nat.cast_injective
  refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono ?_)
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, IsRoot.def, eval_mul, eval_X]
  set g : ℚ[X] := ∑ k ∈ Finset.range m, C (((k + 1).factorial : ℚ)⁻¹ * (ode338_q k).eval (n : ℚ)) * Polynomial.X ^ k with hg
  have hmap : Q.map (evalRingHom (n : ℚ)) =
      ∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a * (g * (C (n : ℚ) * g) ^ a) -
        ∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a := by
    have hG : (ode338_G m).map (evalRingHom (n : ℚ)) = g := by
      simp only [ode338_G, hg, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
        coe_evalRingHom, eval_mul, eval_C]
    simp only [hQ, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, hG, coe_evalRingHom, eval_C, eval_X]
  have hcoef : eval (n : ℚ) (Q.coeff i) = (Q.map (evalRingHom (n : ℚ))).coeff i := by
    rw [coeff_map, coe_evalRingHom]
  set B : ℚ[X] := ∑ j ∈ Finset.range n, (1 + Polynomial.X : ℚ[X]) ^ j with hB
  have hng : C (n : ℚ) * g = ∑ k ∈ Finset.range m, C (n.choose (k + 1) : ℚ) * Polynomial.X ^ k := by
    rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← C_mul, ode338_q_eval]
  have hd1 : (Polynomial.X : ℚ[X]) ^ m ∣ C (n : ℚ) * g - B := hng ▸ ode338_geom_dvd n m
  have hd2 : (Polynomial.X : ℚ[X]) ^ m ∣
      ∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a * (C (n : ℚ) * g) ^ (a + 1) -
      ∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a * B ^ (a + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ ↦ ?_
    rw [← mul_sub]
    exact (hd1.trans (sub_dvd_pow_sub_pow _ _ _)).mul_left _
  have hd3 := (X_pow_dvd_iff.mp hd2) i hi
  rw [coeff_sub, sub_eq_zero] at hd3
  have hlog : (∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a * B ^ (a + 1)).coeff i =
      (n : ℚ) * ((-1) ^ i / (i + 1)) := by
    have h1 := congrArg (fun P : ℚ[X] ↦ P.coeff (i + 1))
      (Masullo.ADI.Scholze.graph_derivative_monomial m n)
    simp only [PowerSeries.coeff_trunc, Nat.add_lt_add_iff_right, hi, ite_true,
      PowerSeries.coeff_succ_X_mul] at h1
    have h2 : (∑ a ∈ Finset.range m, PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) * PowerSeries.X ^ a *
        (∑ j ∈ Finset.range n, (1 + PowerSeries.X : PowerSeries ℚ) ^ j) ^ (a + 1)) =
        ((∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a * B ^ (a + 1) : ℚ[X]) :
          PowerSeries ℚ) := by
      simp only [hB, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_mul, map_pow, map_add,
        map_one]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [h2, Polynomial.coeff_coe] at h1
    rw [h1, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero i)]
    push_cast
    ring
  rw [hcoef, hmap, ← coeff_C_mul, mul_sub, coeff_sub]
  have h4 : C (n : ℚ) * ∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a * (g * (C (n : ℚ) * g) ^ a) =
      ∑ a ∈ Finset.range m, C ((-1 : ℚ) ^ a / (a + 1)) * Polynomial.X ^ a * (C (n : ℚ) * g) ^ (a + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [h4, hd3, hlog, coeff_C_mul, ode338_coeffS, ite_eq_left hi, sub_self]

private theorem ode338_weyl {W : Type*} [Ring W] [Algebra ℚ W] (H T D : W) (hH : ∀ w, Commute H w) (m : ℕ)
    (hm : H ^ m = 0) (hDT : D * T = T * D + 1) :
    let N := ∑ k ∈ Finset.range m, algebraMap ℚ W (((k + 1).factorial : ℚ)⁻¹) * H ^ k * (T ^ k * D ^ (k + 1))
    ∑ a ∈ Finset.range m, algebraMap ℚ W ((-1 : ℚ) ^ a / (a + 1)) * H ^ a * (N * (T * N) ^ a) =
      (∑ a ∈ Finset.range m, algebraMap ℚ W ((-1 : ℚ) ^ a / (a + 1)) * H ^ a) * D := by
  intro N
  let ev : ℚ[X][X] →+* W := eval₂RingHom' (aeval (D * T)).toRingHom H fun a ↦ (hH _).symm
  have evX : ev Polynomial.X = H := eval₂_X _ _
  have evC : ∀ a, ev (C a) = aeval (D * T) a := fun a ↦ eval₂_C _ _
  have hDk : ∀ k : ℕ, T * D * D ^ k = D ^ k * (T * D - (k : W)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : T * D * D = D * (T * D - 1) := by
        rw [mul_sub, ← mul_assoc D T D, hDT, add_mul, one_mul, mul_one, add_sub_cancel_right]
      rw [pow_succ', ← mul_assoc, h1, mul_assoc, sub_mul, ih, mul_assoc, one_mul, ← mul_sub_one,
        Nat.cast_succ, sub_sub]
  have hq : ∀ k : ℕ, aeval (D * T) (ode338_q k) = T ^ k * D ^ k := by
    intro k
    induction k with
    | zero => simp [ode338_q]
    | succ k ih =>
      rw [ode338_q, Finset.prod_range_succ, ← ode338_q, map_mul, ih, map_sub, aeval_X, aeval_C, hDT, map_add,
        map_natCast, map_one, add_sub_add_right_eq_sub, mul_assoc, ← hDk, pow_succ, pow_succ']
      simp only [mul_assoc]
  have hN : N = ev (ode338_G m) * D := by
    simp only [N, ode338_G, map_sum, map_mul, map_pow, evX, evC, hq, aeval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_assoc _ (T ^ k * D ^ k), ← ((hH (T ^ k * D ^ k)).pow_left k).eq]
    simp only [mul_assoc]
  have hP : ∀ a, N * (T * N) ^ a = ev (ode338_G m * (C Polynomial.X * ode338_G m) ^ a) * D := by
    intro a
    have h1 : D * (T * N) ^ a = (D * T * ev (ode338_G m)) ^ a * D := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [pow_succ, ← mul_assoc, ih, pow_succ, hN]
        simp only [mul_assoc]
    rw [map_mul, map_pow, map_mul, evC, aeval_X, mul_assoc, ← h1, ← mul_assoc, ← hN]
  obtain ⟨R, hR⟩ := ode338_main_poly m
  have h2 := congrArg ev hR
  rw [map_mul, map_pow, evX, hm, zero_mul, map_sub, sub_eq_zero] at h2
  simp only [map_sum, map_mul ev (C _ * _), map_mul ev (C _), map_pow ev Polynomial.X, evX, evC, aeval_C] at h2
  rw [← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hP, mul_assoc _ (ev _) D]

private theorem ode338_exists_rat {A : Type*} [CommRing A] (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) :
    Nonempty (ℚ →+* A) := by
  refine ⟨IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom A) fun y ↦ ?_⟩
  have h1 := hu y.val.natAbs (Int.natAbs_ne_zero.mpr (nonZeroDivisors.ne_zero y.property))
  rw [eq_intCast]
  rcases Int.natAbs_eq y.val with h2 | h2
  · rw [h2, Int.cast_natCast]; exact h1
  · rw [h2, Int.cast_neg, Int.cast_natCast]; exact h1.neg

private theorem ode338_rat_inverse {A : Type*} [CommRing A] (φ : ℚ →+* A) (n : ℕ) (hn : n ≠ 0) :
    φ ((n : ℚ)⁻¹) = Ring.inverse (n : A) := by
  have h1 : φ ((n : ℚ)⁻¹) * (n : A) = 1 := by
    rw [← map_natCast φ, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one]
  have h2 : IsUnit (n : A) := IsUnit.of_mul_eq_one_right _ h1
  rw [← mul_one (φ _), ← Ring.mul_inverse_cancel _ h2, ← mul_assoc, h1, one_mul]

private theorem ode338_rat_central {W : Type*} [Ring W] (f : ℚ →+* W) (q : ℚ) (w : W) : f q * w = w * f q := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : f (q.den : ℚ) * f q = (q.num : W) := by
    rw [← map_mul, Rat.den_mul_eq_num, map_intCast]
  have h2 : f ((q.den : ℚ)⁻¹) * f (q.den : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have h3 : f (q.den : ℚ) * (f q * w) = f (q.den : ℚ) * (w * f q) := by
    rw [← mul_assoc, h1, ← mul_assoc, map_natCast, (Nat.cast_commute q.den w).eq, mul_assoc,
      ← map_natCast f, h1, (Int.cast_commute q.num w).eq]
  rw [← one_mul (f q * w), ← h2, mul_assoc, h3, ← mul_assoc, h2, one_mul]


private theorem ode338_jackson_eq {A : Type*} [CommRing A] [Algebra S A] (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
    (m : ℕ) (hm : algebraMap S A h ^ m = 0) (x : A) (D : Derivation S A A) (hDx : D x = 1)
    (N : A →ₗ[S] A)
    (hlog : ∀ b, (∑ j ∈ Finset.range m, Ring.inverse ((j + 1 : ℕ) : A) *
        (-(algebraMap S A h)) ^ j) * D b =
      ∑ a ∈ Finset.range m, Ring.inverse ((a + 1 : ℕ) : A) * (-(algebraMap S A h)) ^ a *
        (N * (LinearMap.mulLeft S x * N) ^ a) b) (b : A) :
    N b = ∑ k ∈ Finset.range m, (algebraMap S A h ^ k * x ^ k *
      Ring.inverse (((k + 1).factorial : ℕ) : A)) * (D.toLinearMap ^ (k + 1)) b := by
  obtain ⟨φ⟩ := ode338_exists_rat hu
  let f : ℚ →+* Module.End S A := (Algebra.lmul S A).toRingHom.comp φ
  let _ : Algebra ℚ (Module.End S A) := f.toAlgebra' (ode338_rat_central f)
  let H : Module.End S A := algebraMap S (Module.End S A) h
  let T : Module.End S A := LinearMap.mulLeft S x
  let E : Module.End S A := D.toLinearMap
  have hfa : ∀ (r : ℚ) (a : A), algebraMap ℚ (Module.End S A) r a = φ r * a := fun _ _ ↦ rfl
  have hHa : ∀ (k : ℕ) (a : A), (H ^ k) a = algebraMap S A h ^ k * a := fun k a ↦ by
    rw [← map_pow, Module.algebraMap_end_apply, Algebra.smul_def, map_pow]
  have hTa : ∀ (k : ℕ) (a : A), (T ^ k) a = x ^ k * a := fun k a ↦ by
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
  have hH : ∀ w, Commute H w := fun w ↦ Algebra.commutes h w
  have hHm : H ^ m = 0 := LinearMap.ext fun a ↦ by rw [hHa, hm, zero_mul, LinearMap.zero_apply]
  have hET : E * T = T * E + 1 := LinearMap.ext fun a ↦ by
    change D (x * a) = x * D a + a
    rw [D.leibniz, hDx, smul_eq_mul, smul_eq_mul, mul_one]
  have hc : ∀ (a : ℕ) (w : Module.End S A) (b : A),
      (algebraMap ℚ (Module.End S A) ((-1 : ℚ) ^ a / (a + 1)) * H ^ a * w) b =
        Ring.inverse ((a + 1 : ℕ) : A) * (-(algebraMap S A h)) ^ a * w b := by
    intro a w b
    rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, hfa, hHa, div_eq_mul_inv, map_mul,
      ← Nat.cast_succ, ode338_rat_inverse φ _ (Nat.succ_ne_zero a), map_pow, map_neg, map_one,
      neg_pow (algebraMap S A h)]
    ring
  have h1 := ode338_weyl H T E hH m hHm hET
  have h2 : ∑ a ∈ Finset.range m, algebraMap ℚ (Module.End S A) ((-1 : ℚ) ^ a / (a + 1)) * H ^ a *
      (N * (T * N) ^ a) = (∑ a ∈ Finset.range m,
        algebraMap ℚ (Module.End S A) ((-1 : ℚ) ^ a / (a + 1)) * H ^ a) * E := by
    refine LinearMap.ext fun b ↦ ?_
    rw [Finset.sum_mul, LinearMap.sum_apply, LinearMap.sum_apply]
    simp only [hc]
    rw [← Finset.sum_mul]
    exact (hlog b).symm
  have h3 := ode338_unique H T hH m hHm (fun a ↦ algebraMap ℚ (Module.End S A) ((-1 : ℚ) ^ a / (a + 1)))
    (by simp only [pow_zero, Nat.cast_zero, zero_add, div_one, map_one]) _ _ (h2.trans h1.symm)
  rw [h3, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hfa, hHa, hTa,
    ode338_rat_inverse φ _ (Nat.factorial_ne_zero _)]
  ring

private theorem ode338_taylor_def {A : Type} [CommRing A] [Algebra S A] (x : A) (D : A →ₗ[S] A)
    (m : ℕ) : taylor A x D m = ∑ a ∈ Finset.range m,
      (Ring.inverse (((a + 1).factorial : ℕ) : A) * algebraMap S A h ^ a * x ^ a) • D ^ a := by rfl

private theorem ode338_taylor_inv {A : Type} [CommRing A] [Algebra S A] (x : A) (D : A →ₗ[S] A)
    (m : ℕ) (hm : algebraMap S A h ^ m = 0) : taylorInv A x D m * taylor A x D m = 1 := by
  have hN : (1 - taylor A x D m) ^ m = 0 := by
    rcases m with _ | n
    · have : Subsingleton A := subsingleton_of_zero_eq_one (by rw [← hm, pow_zero])
      exact Subsingleton.elim _ _
    · let c : ℕ → A := fun a ↦ Ring.inverse (((a + 1 + 1).factorial : ℕ) : A) *
        algebraMap S A h ^ a * x ^ (a + 1)
      have hU : 1 - taylor A x D (n + 1) = h • -∑ a ∈ Finset.range n, c a • D ^ (a + 1) := by
        have h0 : (Ring.inverse (((0 + 1).factorial : ℕ) : A) * algebraMap S A h ^ 0 * x ^ 0) •
            D ^ 0 = (1 : A →ₗ[S] A) := by
          simp only [zero_add, Nat.factorial_one, Nat.cast_one, Ring.inverse_one, pow_zero, mul_one,
            one_smul]
        rw [ode338_taylor_def, Finset.sum_range_succ', smul_neg, Finset.smul_sum, h0, sub_add_cancel_right]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [← smul_assoc]
        congr 1
        rw [Algebra.smul_def, pow_succ (algebraMap S A h) a]
        ring
      rw [hU, _root_.smul_pow]
      refine LinearMap.ext fun z ↦ ?_
      rw [LinearMap.smul_apply, Algebra.smul_def, map_pow, hm, zero_mul, LinearMap.zero_apply]
  rw [taylorInv]
  nth_rewrite 2 [← sub_sub_cancel 1 (taylor A x D m)]
  rw [geom_sum_mul_neg, hN, sub_zero]

private theorem ode338_coeff_const {A : Type*} [CommRing A] [Algebra S A] (D : Derivation S A A)
    (x : A) (hx : D x = 0) (n a : ℕ) :
    D (Ring.inverse (n : A) * algebraMap S A h ^ a * x ^ a) = 0 := by
  have hi : D (Ring.inverse (n : A)) = 0 := by
    by_cases hn : IsUnit (n : A)
    · rw [D.leibniz_of_mul_eq_one (Ring.inverse_mul_cancel _ hn), D.map_natCast, smul_zero]
    · rw [Ring.inverse_non_unit _ hn, map_zero]
  rw [D.leibniz, D.leibniz, D.leibniz_pow, D.leibniz_pow, hx, D.map_algebraMap, hi]
  simp only [smul_zero, add_zero]

private theorem ode338_smul_commute {A : Type*} [CommRing A] [Algebra S A] (D E : Derivation S A A)
    (hDE : Commute D.toLinearMap E.toLinearMap) (c c' : A) (hc : D c' = 0) (hc' : E c = 0)
    (a b : ℕ) : Commute (c • D.toLinearMap ^ a) (c' • E.toLinearMap ^ b) := by
  have hs : ∀ (c : A) (F : A →ₗ[S] A), c • F = LinearMap.mulLeft S c * F := fun _ _ ↦ rfl
  have hm : ∀ (D : Derivation S A A) (c : A), D c = 0 →
      Commute D.toLinearMap (LinearMap.mulLeft S c) := fun D c hc ↦ LinearMap.ext fun z ↦ by
    change D (c * z) = c * D z
    rw [D.leibniz, hc, smul_zero, add_zero, smul_eq_mul]
  have h3 : Commute (LinearMap.mulLeft S c) (LinearMap.mulLeft S c') :=
    LinearMap.ext fun z ↦ mul_left_comm c c' z
  rw [hs, hs]
  exact (h3.mul_right ((hm E c hc').symm.pow_right b)).mul_left
    (((hm D c' hc).pow_left a).mul_right (hDE.pow_pow a b))

private theorem ode338_list_prod {W : Type*} [Monoid W] {r : ℕ} (u v : Fin r → W)
    (huv : ∀ k, u k * v k = 1) : (List.ofFn u).prod * (List.ofFn v).reverse.prod = 1 := by
  induction r with
  | zero => rw [List.ofFn_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil, mul_one]
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.prod_cons, List.prod_append,
      List.prod_singleton, mul_assoc, ← mul_assoc _ _ (v 0), ih _ _ fun k ↦ huv k.succ, one_mul,
      huv 0]

end

section

private theorem ode338_h_pow (p : Nat.Primes) (m : ℕ) (P : RelPres F) :
    algebraMap S L(p, m, P) h ^ m = 0 := by
  have h0 : algebraMap S E(p, m, P) h ^ m = 0 := by
    refine Subtype.ext (funext fun a ↦ ?_)
    change Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) a m)
      ((algebraMap S (envelopeAlg p (P.idealAt p)) h) ^ m) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [IsScalarTower.algebraMap_apply S E(p, m, P) L(p, m, P), ← map_pow, h0, map_zero]

private theorem ode338_natCast_isUnit (p : Nat.Primes) (m : ℕ) (P : RelPres F) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : L(p, m, P)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 := graphTaylor_factorial_isUnit p m P k
  rw [Nat.factorial_succ, Nat.cast_mul] at h1
  exact isUnit_of_mul_isUnit_left h1

private theorem ode338_deriv_X (p : Nat.Primes) (m : ℕ) (P : RelPres F) (t j : Fin (d + P.n)) :
    graphOrdinaryDerivative p m P t
      (algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) j)) = if j = t then 1 else 0 := by
  have hX : envX p m (P.idealAt p) j = (rectSystem p (envelopeAlg p (P.idealAt p)) m).of
      (algebraMap (MvPolynomial (Fin (d + P.n)) (Sp p)) (envelopeAlg p (P.idealAt p))
        (toSp p _ (MvPolynomial.X j))) := by
    rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
    rfl
  rw [graphOrdinaryDerivative_apply, hX]
  refine ((exists_graphDerivative p m P).choose_spec.2.1 t (MvPolynomial.X j)).trans ?_
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs
  · rw [map_one, map_one, map_one]
    exact map_one (algebraMap E(p, m, P) L(p, m, P))
  · rw [map_zero, map_zero, map_zero]
    exact map_zero (algebraMap E(p, m, P) L(p, m, P))

private theorem ode338_deriv_commute (p : Nat.Primes) (m : ℕ) (P : RelPres F)
    (t j : Fin (d + P.n)) : Commute (graphOrdinaryDerivative p m P t).toLinearMap
      (graphOrdinaryDerivative p m P j).toLinearMap :=
  LinearMap.ext fun z ↦ (exists_graphDerivative p m P).choose_spec.1 t j z

private theorem ode338_graph_log (p : Nat.Primes) (m : ℕ) (P : RelPres F) (t : Fin (d + P.n))
    (b : L(p, m, P)) :
    (∑ j ∈ Finset.range m, Ring.inverse ((j + 1 : ℕ) : L(p, m, P)) *
        (-(algebraMap S L(p, m, P) h)) ^ j) * graphOrdinaryDerivative p m P t b =
      ∑ a ∈ Finset.range m, Ring.inverse ((a + 1 : ℕ) : L(p, m, P)) *
        (-(algebraMap S L(p, m, P) h)) ^ a *
        (graphJacksonAway p m P t * (LinearMap.mulLeft S
          (algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) t)) *
            graphJacksonAway p m P t) ^ a) b := by
  let f := (Algebra.linearMap E(p, m, P) L(p, m, P)).restrictScalars S
  have hloc := sw331_97_localized p m P
  let N := graphJacksonAway p m P t
  let T := LinearMap.mulLeft S (algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) t))
  let c : ℕ → L(p, m, P) := fun a ↦ Ring.inverse ((a + 1 : ℕ) : L(p, m, P)) *
    (-(algebraMap S L(p, m, P) h)) ^ a
  have hpow : ∀ (a : ℕ) (y : E(p, m, P)), ((T * N) ^ a) (algebraMap E(p, m, P) L(p, m, P) y) =
      algebraMap E(p, m, P) L(p, m, P) ((fun y ↦ envX p m (P.idealAt p) t *
        jacksonHPrec p (P.idealAt p) m t y)^[a] y) := by
    intro a y
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply', mul_apply_eq_comp,
        graphJacksonAway_apply, LinearMap.mulLeft_apply, map_mul]
  have key : LinearMap.mulLeft S (∑ j ∈ Finset.range m, c j) *
      (graphOrdinaryDerivative p m P t).toLinearMap =
      ∑ a ∈ Finset.range m, LinearMap.mulLeft S (c a) * (N * (T * N) ^ a) := by
    refine IsLocalizedModule.ext (Submonoid.powers ((p : ℕ) : S)) f
      (IsLocalizedModule.map_units f) (LinearMap.ext fun y ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply]
    refine ((exists_graphDerivative p m P).choose_spec.2.2 t y).trans
      (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mulLeft_apply]
    refine congrArg (c a * ·) ?_
    exact (graphJacksonAway_apply p m P t _).symm.trans (congrArg N (hpow a y).symm)
  have h1 := LinearMap.congr_fun key b
  rw [LinearMap.sum_apply] at h1
  exact h1

end

/-- Paper: Complete Lemma A.7.3.10, p. 580, clause c3, display (A.7.3.7).
On every relative exterior coefficient, conjugation by inverse Taylor takes the
base Jackson operator to the finite Taylor sum in the ordinary base derivative. -/
theorem relativeGraphInverseTaylor_baseJackson (p : Nat.Primes) (m : ℕ) (P : RelPres F)
    (i : Fin d) {r : ℕ} (J : Fin r ↪o Fin P.n) (b : L(p, m, P)) :
    let t := Fin.castAdd P.n i
    let T := algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) t)
    let D := (graphOrdinaryDerivative p m P t).toLinearMap
    let forwardTaylor := (List.ofFn fun k ↦
      let j := Fin.natAdd d (J k)
      taylor L(p, m, P) (algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) j))
        (graphOrdinaryDerivative p m P j).toLinearMap m).reverse.prod
    relativeGraphInverseTaylor p m P J (graphJacksonAway p m P t (forwardTaylor b)) =
      ∑ k ∈ Finset.range m,
        (algebraMap S L(p, m, P) h ^ k * T ^ k *
          Ring.inverse (((k + 1).factorial : ℕ) : L(p, m, P))) *
          (D ^ (k + 1)) b := by
  intro t T D forwardTaylor
  have hm := ode338_h_pow p m P
  have hN : ∀ b, graphJacksonAway p m P t b = ∑ k ∈ Finset.range m,
      (algebraMap S L(p, m, P) h ^ k * T ^ k *
        Ring.inverse (((k + 1).factorial : ℕ) : L(p, m, P))) * (D ^ (k + 1)) b :=
    ode338_jackson_eq (ode338_natCast_isUnit p m P) m hm T (graphOrdinaryDerivative p m P t)
      ((ode338_deriv_X p m P t t).trans (ite_eq_left rfl)) _ (ode338_graph_log p m P t)
  have hNop : graphJacksonAway p m P t = ∑ k ∈ Finset.range m,
      (Ring.inverse (((k + 1).factorial : ℕ) : L(p, m, P)) * algebraMap S L(p, m, P) h ^ k * T ^ k) •
        D ^ (k + 1) := LinearMap.ext fun z ↦ by
    rw [hN, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    ring
  have hne : ∀ k, Fin.natAdd d (J k) ≠ t := fun k hk ↦ by
    have h1 := congrArg Fin.val hk
    rw [Fin.val_natAdd, Fin.val_castAdd] at h1
    have := i.isLt
    omega
  have hcomm : Commute (graphJacksonAway p m P t) forwardTaylor := by
    refine Commute.list_prod_right _ _ fun x hx ↦ ?_
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp (List.mem_reverse.mp hx)
    change Commute _ (taylor L(p, m, P)
      (algebraMap E(p, m, P) L(p, m, P) (envX p m (P.idealAt p) (Fin.natAdd d (J k))))
      (graphOrdinaryDerivative p m P (Fin.natAdd d (J k))).toLinearMap m)
    rw [hNop, ode338_taylor_def]
    refine Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦ ?_
    exact ode338_smul_commute _ _ (ode338_deriv_commute p m P _ _) _ _
      (ode338_coeff_const _ _ ((ode338_deriv_X p m P _ _).trans (ite_eq_right (hne k))) _ _)
      (ode338_coeff_const _ _ ((ode338_deriv_X p m P _ _).trans (ite_eq_right (hne k).symm)) _ _)
      _ _
  have hinv : relativeGraphInverseTaylor p m P J * forwardTaylor = 1 := by
    rw [relativeGraphInverseTaylor_def]
    exact ode338_list_prod _ _ fun k ↦ ode338_taylor_inv _ _ _ hm
  have h1 := LinearMap.congr_fun hcomm.eq b
  have h2 := LinearMap.congr_fun hinv (graphJacksonAway p m P t b)
  exact (congrArg (relativeGraphInverseTaylor p m P J) h1).trans (h2.trans (hN b))

section

open scoped TensorProduct

open Masullo.ADII.Scholze (smoothAlgebras)

private theorem ode342_idealAt_eq_bot (P : RelPres F) (p : Nat.Primes)
    (e : MvPolynomial (Fin (d + P.n)) ℤ ≃ₐ[ℤ] P.E.obj) (he : ∀ j, P.ε (MvPolynomial.X j) =
      e (MvPolynomial.X j)) : P.idealAt p = ⊥ := by
  let B := MvPolynomial (Fin (d + P.n)) (Sp p)
  let f : P.E.obj →ₐ[ℤ] B := (MvPolynomial.map (algebraMap ℤ (Sp p))).toIntAlgHom.comp e.symm.toAlgHom
  let g : S ⊗[ℤ] P.E.obj →ₐ[S] B :=
    Algebra.TensorProduct.lift (Algebra.ofId S B) f fun _ _ ↦ Commute.all _ _
  let l : Sp p ⊗[S] (S ⊗[ℤ] P.E.obj) →ₐ[Sp p] B :=
    Algebra.TensorProduct.lift (Algebra.ofId (Sp p) B) g fun _ _ ↦ Commute.all _ _
  have hl : l.comp (P.augAt p) = AlgHom.id (Sp p) B := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, RelPres.augAt, MvPolynomial.aeval_X, AlgHom.id_apply, he]
    simp only [l, g, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change MvPolynomial.map (algebraMap ℤ (Sp p)) (e.symm (e (MvPolynomial.X j))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.map_X]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    (Function.LeftInverse.injective fun x ↦ AlgHom.congr_fun hl x)

private theorem ode342_polynomialPresentation :
    ∃ P : RelPres (ZFrame.polynomial 1), P.n = 1 ∧ P.idealAt primeTwo = ⊥ := by
  let R₀ := MvPolynomial (Fin 1) ℤ
  let A := MvPolynomial (Fin 1) R₀
  let e : MvPolynomial (Fin (1 + 1)) ℤ ≃ₐ[ℤ] A :=
    (MvPolynomial.renameEquiv ℤ (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 1) (Fin 1)))).trans
      (MvPolynomial.sumAlgEquiv ℤ (Fin 1) (Fin 1))
  have hs : smoothAlgebras R₀ (CommAlgCat.of R₀ A) := by
    change Algebra.Smooth R₀ A
    infer_instance
  let P : RelPres (ZFrame.polynomial 1) :=
    { E := ⟨CommAlgCat.of R₀ A, hs⟩
      n := 1
      ε := e.toAlgHom
      surj := e.surjective
      base := fun i ↦ by
        change e (MvPolynomial.X (Fin.castAdd 1 i)) = MvPolynomial.C (MvPolynomial.X i)
        simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply,
          Sum.swap_inl]
        exact MvPolynomial.sumAlgEquiv_X_inr ℤ (Fin 1) (Fin 1) i }
  exact ⟨P, rfl, ode342_idealAt_eq_bot P primeTwo e fun _ ↦ rfl⟩

private theorem ode342_polynomialEnvelope_retraction {p : Nat.Primes} {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (hI : I = ⊥) :
    ∃ g : envelopeAlg p I →+* MvPolynomial (Fin e) (Sp p),
      ∀ x, g (algebraMap _ (envelopeAlg p I) x) = x := by
  subst I
  let B := MvPolynomial (Fin e) (Sp p)
  let A := toricAmbient p e
  let M := A.denoms p
  -- Evaluation at q = 1 shows that every ambient denominator is nonzero.
  let b : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  have hb : ∀ s : primeToDenoms p, IsUnit (b s) := by
    rintro ⟨s, hs⟩
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p s).mp hs
    rw [map_intCast, isUnit_iff_ne_zero, Int.cast_ne_zero]
    exact fun hz ↦ hn (hz ▸ dvd_zero _)
  let c : Sp p →+* ℚ := IsLocalization.lift (M := primeToDenoms p) (g := b) hb
  let g : B →+* ℚ := MvPolynomial.eval₂Hom c fun _ ↦ 1
  have gq : g (algebraMap S B Polynomial.X) = 1 := by
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C, IsLocalization.lift_eq]
    exact Polynomial.eval₂_X _ _
  have horbit (j : ℕ) :
      (A.lambda.adams p.val)^[j] (algebraMap S B (Masullo.ADII.qInt p.val)) =
        ∑ i ∈ Finset.range p.val, ((algebraMap S B Polynomial.X) ^ (p.val ^ j)) ^ i := by
    let φ := A.special.adamsRingHom p.property.ne_zero
    rw [← A.special.coe_adamsRingHom p.property.ne_zero]
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, pow_one, Masullo.ADII.qInt_eq_sum, map_sum, map_pow]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hφ : φ (algebraMap S B Polynomial.X) = (algebraMap S B Polynomial.X) ^ p.val :=
        (congrFun (A.special.coe_adamsRingHom p.property.ne_zero) _).trans
          (A.adams_q p.val p.property.ne_zero)
      rw [map_pow, map_pow, hφ, pow_succ']
      simp only [← pow_mul, Nat.mul_assoc]
  have hM : M ≤ (IsUnit.submonoid ℚ).comap g := by
    apply sup_le
    · rintro _ ⟨n, hn, rfl⟩
      change IsUnit (g (n : B))
      rw [map_intCast, isUnit_iff_ne_zero, Int.cast_ne_zero]
      exact nonZeroDivisors.ne_zero hn
    · apply Submonoid.closure_le.mpr
      rintro _ ⟨j, rfl⟩
      change IsUnit (g ((A.lambda.adams p.val)^[j] (algebraMap S B (Masullo.ADII.qInt p.val))))
      rw [horbit, map_sum]
      simp only [map_pow, gq, one_pow, Finset.sum_const, Finset.card_range, nsmul_one,
        isUnit_iff_ne_zero, Nat.cast_ne_zero]
      exact p.property.ne_zero
  have hSp : primeToDenoms p ≤ nonZeroDivisors S := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p s).mp hs
    exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr fun hz ↦ hn (hz ▸ dvd_zero _))
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors (Sp p) hSp
  have hi : Function.Injective (algebraMap B (envelopeAlg p (⊥ : Ideal B))) := by
    have hregular : M ≤ nonZeroDivisors B := fun s hs ↦
      mem_nonZeroDivisors_of_ne_zero fun hz ↦ by
        have hu : IsUnit (g s) := hM hs
        rw [hz, map_zero] at hu
        exact not_isUnit_zero hu
    intro x y hxy
    exact IsLocalization.injective (Localization M) hregular (congrArg Subtype.val hxy)
  have hs : Function.Surjective (algebraMap B (envelopeAlg p (⊥ : Ideal B))) := by
    intro z
    have hz : (z : Localization M) ∈ (⊥ : Subalgebra B (Localization M)) := by
      refine (?_ : envelopeAlg p (⊥ : Ideal B) ≤ ⊥) z.property
      rw [envelopeAlg_eq_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, j, rfl⟩
      rw [Ideal.mem_bot] at hx
      subst x
      have hzero : A.fraction p (0 : B) = 0 := by
        rw [Masullo.ADII.Ambient.fraction, ← A.special.coe_adamsRingHom p.property.ne_zero, map_zero]
        exact Localization.mk_zero _
      have hd : (A.localizationDelta p).delta (0 : Localization M) = 0 :=
        (A.localizationDelta p).delta_zero
      rw [hzero, Function.iterate_fixed hd j]
      exact Subalgebra.zero_mem _
    obtain ⟨x, hx⟩ := Algebra.mem_bot.mp hz
    exact ⟨x, Subtype.ext hx⟩
  let e₀ := RingEquiv.ofBijective (algebraMap B (envelopeAlg p (⊥ : Ideal B))) ⟨hi, hs⟩
  exact ⟨e₀.symm.toRingHom, e₀.symm_apply_apply⟩

end

section

private theorem ode342_h_mul_monomial_ne_zero (P : RelPres F) (hI : P.idealAt primeTwo = ⊥)
    (t w : Fin (d + P.n)) (a : ℕ) :
    let T := algebraMap E(primeTwo, 2, P) L(primeTwo, 2, P) (envX primeTwo 2 (P.idealAt primeTwo) t)
    let W := algebraMap E(primeTwo, 2, P) L(primeTwo, 2, P) (envX primeTwo 2 (P.idealAt primeTwo) w)
    algebraMap S L(primeTwo, 2, P) h * T ^ a * W ≠ 0 := by
  intro T W hz
  let I := P.idealAt primeTwo
  let A := envelopeAlg primeTwo I
  let E₀ := envelopeHPrec primeTwo I 2
  let B := MvPolynomial (Fin (d + P.n)) (Sp primeTwo)
  let z : E₀ := algebraMap S E₀ h * (envX primeTwo 2 I t) ^ a * envX primeTwo 2 I w
  have hz' : algebraMap E₀ L(primeTwo, 2, P) z = 0 := by
    simpa only [z, map_mul, map_pow, ← IsScalarTower.algebraMap_apply S E₀ L(primeTwo, 2, P)] using hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers ((primeTwo.val : ℕ) : E₀)) _ z).mp hz'
  -- At precision k + 1, the coefficient of ε detects the cleared denominator 2 ^ k.
  obtain ⟨g, hg⟩ := ode342_polynomialEnvelope_retraction I hI
  let K := ZMod (2 ^ (k + 1))
  let Q := DualNumber K
  let ε : Q := DualNumber.eps
  let f : S →+* Q := Polynomial.eval₂RingHom (Int.castRingHom Q) (1 + ε)
  have hf : ∀ s : primeToDenoms primeTwo, IsUnit (f s) := by
    rintro ⟨s, hs⟩
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms primeTwo s).mp hs
    have hn' : ¬ 2 ∣ n.natAbs := fun hd ↦ hn (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd))
    have hu : IsUnit (n.natAbs : K) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos k)).mpr hn'
    rw [map_intCast, ← map_intCast (TrivSqZeroExt.inlHom K K)]
    apply IsUnit.map
    rcases Int.natAbs_eq n with he | he
    · rw [he, Int.cast_natCast]
      exact hu
    · rw [he, Int.cast_neg, Int.cast_natCast]
      exact hu.neg
  let c : Sp primeTwo →+* Q := IsLocalization.lift hf
  let v : B →+* Q := MvPolynomial.eval₂Hom c fun _ ↦ 1
  let u : A →+* Q := v.comp g
  have uh : u (algebraMap S A h) = ε := by
    rw [IsScalarTower.algebraMap_apply S B A, RingHom.comp_apply, hg,
      MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C, IsLocalization.lift_eq]
    rw [h, map_sub, map_one, show f Polynomial.X = 1 + ε from Polynomial.eval₂_X _ _, add_sub_cancel_left]
  have uX (i : Fin (d + P.n)) : u (algebraMap B A (MvPolynomial.X i)) = 1 := by
    rw [RingHom.comp_apply, hg, MvPolynomial.eval₂Hom_X']
  have hu : rectIdeal primeTwo A (k + 1) 2 ≤ RingHom.ker u := by
    rw [rectIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_pow, map_natCast, uh]
    refine ⟨?_, DualNumber.eps_pow_two⟩
    calc
      ((primeTwo.val : ℕ) : Q) ^ (k + 1) =
          TrivSqZeroExt.inlHom K K ((2 ^ (k + 1) : ℕ) : K) := by
        exact ((Nat.cast_pow 2 (k + 1)).symm :
          (2 : Q) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : Q)).trans
          (map_natCast (TrivSqZeroExt.inlHom K K) _).symm
      _ = 0 := by rw [ZMod.natCast_self, map_zero]
  have hkill (x : A) (hx : x ∈ rectIdeal primeTwo A (k + 1) 2) : u x = 0 :=
    RingHom.mem_ker.mp (hu hx)
  let π : E₀ →+* Q := (Ideal.Quotient.lift _ u hkill).comp (hPrecToRect primeTwo I 2 (k + 1))
  have hπ (x : A) : π ((rectSystem primeTwo A 2).of x) = u x :=
    Ideal.Quotient.lift_mk _ u hkill
  have hπh : π (algebraMap S E₀ h) = ε := (hπ _).trans uh
  have hπX (i : Fin (d + P.n)) : π (envX primeTwo 2 I i) = 1 := (hπ _).trans (uX i)
  have hzero := congrArg π hk
  simp only [z, map_mul, map_pow, map_natCast, map_zero, hπh, hπX, one_pow, mul_one] at hzero
  have hc := congrArg TrivSqZeroExt.snd hzero
  have hpow : ((primeTwo.val : Q) ^ k) = TrivSqZeroExt.inl ((2 ^ k : ℕ) : K) := by
    rw [← Nat.cast_pow, ← map_natCast (TrivSqZeroExt.inlHom K K)]
    rfl
  rw [hpow] at hc
  change (TrivSqZeroExt.inl ((2 ^ k : ℕ) : K) * TrivSqZeroExt.inr (1 : K)).snd = (0 : K) at hc
  rw [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one] at hc
  have hd := (ZMod.natCast_eq_zero_iff (2 ^ k) (2 ^ (k + 1))).mp hc
  exact (Nat.not_succ_le_self k) ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd)

end

section

private theorem ode342_taylorInv_two {A : Type} [CommRing A] [Algebra S A] (x : A)
    (D : A →ₗ[S] A) (b : A) :
    taylorInv A x D 2 b = b - Ring.inverse 2 * algebraMap S A h * x * D b := by
  have ht : taylor A x D 2 b = b + Ring.inverse 2 * algebraMap S A h * x * D b := by
    rw [ode338_taylor_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_zero, pow_one, one_apply_eq_self,
      zero_add, Nat.factorial_one, Nat.cast_one, Ring.inverse_one, mul_one, one_smul, smul_eq_mul,
      Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]
  rw [taylorInv, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, ht]
  ring

private theorem ode342_jackson_two (P : RelPres F) (t : Fin (d + P.n)) (b : L(primeTwo, 2, P)) :
    let T := algebraMap E(primeTwo, 2, P) L(primeTwo, 2, P) (envX primeTwo 2 (P.idealAt primeTwo) t)
    let D := graphOrdinaryDerivative primeTwo 2 P t
    graphJacksonAway primeTwo 2 P t b =
      D b + algebraMap S L(primeTwo, 2, P) h * T * Ring.inverse 2 * D (D b) := by
  intro T D
  rw [ode338_jackson_eq (ode338_natCast_isUnit primeTwo 2 P) 2 (ode338_h_pow primeTwo 2 P)
    T D ((ode338_deriv_X primeTwo 2 P t t).trans (ite_eq_left rfl)) _
    (ode338_graph_log primeTwo 2 P t), Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.reduceAdd, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, Ring.inverse_one, mul_one, one_mul, pow_two, mul_apply_eq_comp]
  rfl

private theorem ode342_monomial_derivatives {A : Type} [CommRing A] [Algebra S A]
    (D Dw : Derivation S A A) (T W : A) (hDT : D T = 1) (hDW : D W = 0)
    (hDwT : Dw T = 0) (hDwW : Dw W = 1) :
    D (T ^ 2 * W) = 2 * T * W ∧ D (D (T ^ 2 * W)) = 2 * W ∧ Dw (T ^ 2 * W) = T ^ 2 := by
  have hDb : D (T ^ 2 * W) = 2 * T * W := by
    rw [D.leibniz, D.leibniz_pow, hDT, hDW]
    simp only [smul_eq_mul, Nat.reduceSub, pow_one, mul_one, two_nsmul]
    ring
  refine ⟨hDb, ?_, ?_⟩
  · rw [hDb, D.leibniz, D.leibniz, show D 2 = 0 from D.map_natCast 2, hDT, hDW]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
    exact mul_comm W 2
  · rw [Dw.leibniz, Dw.leibniz_pow, hDwT, hDwW]
    simp only [smul_eq_mul, mul_zero, smul_zero, add_zero, mul_one]

private theorem ode342_monomial_corrections {A : Type} [CommRing A] (H T W : A)
    (htwo : IsUnit (2 : A)) :
    (2 * T * W + H * T * Ring.inverse 2 * (2 * W) = (2 + H) * T * W) ∧
    (T ^ 2 * W - Ring.inverse 2 * H * W * T ^ 2 = (1 - Ring.inverse 2 * H) * (T ^ 2 * W)) ∧
    (H * T ^ 2 * W ≠ 0 → (1 - Ring.inverse 2 * H) * (T ^ 2 * W) ≠ T ^ 2 * W) := by
  have hhalf : Ring.inverse (2 : A) * 2 = 1 := Ring.inverse_mul_cancel _ htwo
  refine ⟨?_, by ring, ?_⟩
  · calc
      2 * T * W + H * T * Ring.inverse 2 * (2 * W) =
          2 * T * W + H * T * (Ring.inverse 2 * 2) * W := by ring
      _ = (2 + H) * T * W := by rw [hhalf, mul_one, add_mul, add_mul]
  · intro hn he
    have hzero : Ring.inverse (2 : A) * (H * T ^ 2 * W) = 0 := by linear_combination -he
    have hz := congrArg (fun x : A ↦ (2 : A) * x) hzero
    rw [← mul_assoc, Ring.mul_inverse_cancel _ htwo, one_mul, mul_zero] at hz
    exact hn hz

end

/-- Paper: Complete Lemma A.7.3.10, p. 580, display (A.7.3.7). Joint non-vacuity on
the polynomial graph with one base and one fibre variable at `p = 2` and `m = 2`.
On the coefficient `T²w` of `dw` both the inverse Taylor correction and the first
positive-order Jackson correction are nonzero. -/
theorem relativeGraphInverseTaylor_witness :
    ∃ (P : RelPres (ZFrame.polynomial 1)) (J : Fin 1 ↪o Fin P.n),
      P.n = 1 ∧ P.idealAt primeTwo = ⊥ ∧
      let t := Fin.castAdd P.n (0 : Fin 1)
      let w := Fin.natAdd 1 (J 0)
      let T := algebraMap E(primeTwo, 2, P) L(primeTwo, 2, P) (envX primeTwo 2 (P.idealAt primeTwo) t)
      let W := algebraMap E(primeTwo, 2, P) L(primeTwo, 2, P) (envX primeTwo 2 (P.idealAt primeTwo) w)
      let b := T ^ 2 * W
      let H := algebraMap S L(primeTwo, 2, P) h
      H * T * W ≠ 0 ∧
      graphOrdinaryDerivative primeTwo 2 P t b = 2 * T * W ∧
      graphJacksonAway primeTwo 2 P t b = (2 + H) * T * W ∧
      relativeGraphInverseTaylor primeTwo 2 P J b = (1 - Ring.inverse 2 * H) * b ∧
      relativeGraphInverseTaylor primeTwo 2 P J b ≠ b := by
  obtain ⟨P, hn, hI⟩ := ode342_polynomialPresentation
  let J : Fin 1 ↪o Fin P.n := (Fin.castOrderIso hn.symm).toOrderEmbedding
  refine ⟨P, J, hn, hI, ?_⟩
  intro t w T W b H
  let A := L(primeTwo, 2, P)
  let D : Derivation S A A := graphOrdinaryDerivative primeTwo 2 P t
  let Dw : Derivation S A A := graphOrdinaryDerivative primeTwo 2 P w
  have htw : t ≠ w := by
    intro he
    have hf := congrArg Fin.val he
    rw [Fin.val_castAdd, Fin.val_natAdd] at hf
    omega
  have hDT : D T = 1 := (ode338_deriv_X primeTwo 2 P t t).trans (ite_eq_left rfl)
  have hDW : D W = 0 := (ode338_deriv_X primeTwo 2 P t w).trans (ite_eq_right htw.symm)
  have hDwT : Dw T = 0 := (ode338_deriv_X primeTwo 2 P w t).trans (ite_eq_right htw)
  have hDwW : Dw W = 1 := (ode338_deriv_X primeTwo 2 P w w).trans (ite_eq_left rfl)
  obtain ⟨hDb, hDDb, hDwb⟩ := ode342_monomial_derivatives D Dw T W hDT hDW hDwT hDwW
  have htwo : IsUnit (2 : A) := ode338_natCast_isUnit primeTwo 2 P 2 (by decide)
  obtain ⟨hJackson, hInverse, hCorrection⟩ := ode342_monomial_corrections H T W htwo
  have hJ : graphJacksonAway primeTwo 2 P t b = (2 + H) * T * W := by
    have hvalue := ode342_jackson_two P t b
    change graphJacksonAway primeTwo 2 P t b = D b + H * T * Ring.inverse 2 * D (D b) at hvalue
    exact hvalue.trans (congrArg₂ (fun x y ↦ x + H * T * Ring.inverse 2 * y) hDb hDDb |>.trans hJackson)
  have hTaylor : relativeGraphInverseTaylor primeTwo 2 P J b = (1 - Ring.inverse 2 * H) * b := by
    rw [relativeGraphInverseTaylor_def, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
      ode342_taylorInv_two]
    change b - Ring.inverse 2 * H * W * Dw b = (1 - Ring.inverse 2 * H) * b
    exact (congrArg (fun x ↦ b - Ring.inverse 2 * H * W * x) hDwb).trans hInverse
  refine ⟨?_, hDb, hJ, hTaylor, ?_⟩
  · simpa only [pow_one] using ode342_h_mul_monomial_ne_zero P hI t w 1
  · exact fun he ↦ hCorrection (ode342_h_mul_monomial_ne_zero P hI t w 2) (hTaylor.symm.trans he)

end Masullo.ADI.Scholze
