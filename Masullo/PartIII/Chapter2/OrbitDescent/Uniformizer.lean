module

public import Masullo.PartIII.Chapter2.OrbitDescent.NormSubgroups
public import Masullo.PartIII.Chapter2.OrbitDescent.GlobalTwists
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Masullo.PartIII.Chapter2.OrbitDescent.Uniformizer_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §9.3, pp. 33–34 (TeX lines 3222–3295). The polynomial of the unit orbit
(Definition 9.6, (9.3.1)) and a uniformizer of the local orbit field (Lemma 9.7,
(9.3.2)–(9.3.3)). The local orbit field M = T_m^{E_{𝔭^m}} itself (`localOrbitField`) is defined
in Sec9a, next to Lemma 9.3. This file imports Sec9a (§9.1) and Sec9b (§9.2), so it is the whole
of §9.

Encoding.
* "Uniformizer of a finite extension M ⊆ Ω of L = H_w" is read on the integral closure of 𝒪_L
  in Ω through `IsLocalIntegral` and `IsLocalNonunit` of Sec8a (`IsLocalUniformizerIn`).
* E_{𝔭^m} ⊆ (A/𝔭^m)^× is indexed by its elements, each represented by a chosen global unit
  (`unitResidueImage.lift`); the value [e](t_m) does not depend on the representative.
* An integral local parameter is f ∈ 𝒪_L⟦X⟧ with f(0) = 0 and f'(0) ∈ 𝒪_L^×; its value at a
  point P is P(f) (`parameterValue`), and [e](t_m) is P(f([e](X))) (`scalarParameterValue`).
* The primary division polynomials P_j of Appendix A, (A.1.1), used in the proof of Lemma 9.7,
  are `primaryDivisionPoly`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

/-! ### §9.3 A generator of the local orbit field -/

section Sec9IntegralHelpers

open Polynomial

variable {H : Type*} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))
variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω]

/-- An element of L is integral over 𝒪_L in Ω exactly when it lies in 𝒪_L. -/
private theorem sec9_isLocalIntegral_algebraMap_iff (x : w.adicCompletion H) :
    IsLocalIntegral w (algebraMap (w.adicCompletion H) Ω x) ↔ Valued.v x ≤ 1 := by
  constructor
  · rintro ⟨P, hP, hroot⟩
    rw [← Polynomial.hom_eval₂, map_eq_zero] at hroot
    have hint : IsIntegral (w.adicCompletionIntegers H) x := ⟨P, hP, hroot⟩
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact y.property
  · intro hx
    refine ⟨X - C (⟨x, hx⟩ : w.adicCompletionIntegers H), monic_X_sub_C _, ?_⟩
    rw [eval₂_sub, eval₂_X, eval₂_C]
    exact sub_self _

/-- The image of a non-unit of 𝒪_L has no integral inverse. -/
private theorem sec9_no_integral_inverse {z : w.adicCompletionIntegers H} (hz : ¬ IsUnit z)
    (t : Ω) (ht : t * algebraMap (w.adicCompletion H) Ω (z : w.adicCompletion H) = 1) :
    ¬ IsLocalIntegral w t := by
  intro hti
  have hz0 : (z : w.adicCompletion H) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at ht
    exact zero_ne_one ht
  have ht' : t = algebraMap (w.adicCompletion H) Ω (z : w.adicCompletion H)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left ht
  rw [ht', sec9_isLocalIntegral_algebraMap_iff] at hti
  exact hz (IsUnit.of_mul_eq_one (⟨(z : w.adicCompletion H)⁻¹, hti⟩ : w.adicCompletionIntegers H)
    (Subtype.ext (mul_inv_cancel₀ hz0)))

end Sec9IntegralHelpers

section Uniformizer

variable {H : Type uH} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))
variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω]

/-- Paper: Complete Lemma III.2.7.3.2, p. 279. b is a uniformizer of the finite extension K ⊆ Ω of L = H_w:
b is a nonzero element of K in the maximal ideal of the integral closure of 𝒪_L, and every
element of K in that maximal ideal is b times an element integral over 𝒪_L. -/
@[expose] def IsLocalUniformizerIn (K : IntermediateField (w.adicCompletion H) Ω) (b : Ω) : Prop :=
  b ∈ K ∧ b ≠ 0 ∧ IsLocalNonunit w b ∧ ∀ y ∈ K, IsLocalNonunit w y → IsLocalIntegral w (y * b⁻¹)

/-- Paper: Complete Lemma III.2.7.3.2, p. 279. Non-vacuity and non-triviality of `IsLocalUniformizerIn`: a
uniformizer of L is a uniformizer of K = L, and 1 is not. -/
theorem isLocalUniformizerIn_bot_witness [IsAlgClosure (w.adicCompletion H) Ω] :
    ∃ π : w.adicCompletion H, IsLocalUniformizerIn w ⊥ (algebraMap _ Ω π) ∧
      ¬ IsLocalUniformizerIn w (⊥ : IntermediateField (w.adicCompletion H) Ω) 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers H)
  have hne : (ϖ : w.adicCompletion H) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hint (z : w.adicCompletionIntegers H) :
      IsLocalIntegral w (algebraMap (w.adicCompletion H) Ω (z : w.adicCompletion H)) :=
    (sec9_isLocalIntegral_algebraMap_iff w _).mpr z.property
  refine ⟨(ϖ : w.adicCompletion H), ⟨IntermediateField.algebraMap_mem _ _,
    (map_ne_zero _).mpr hne, ⟨hint ϖ, sec9_no_integral_inverse w hϖ.not_isUnit⟩, ?_⟩,
    fun h ↦ ?_⟩
  · rintro y hy ⟨hyi, hyn⟩
    obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp hy
    rw [sec9_isLocalIntegral_algebraMap_iff] at hyi
    have hx' : ¬ IsUnit (⟨x, hyi⟩ : w.adicCompletionIntegers H) := by
      rintro ⟨u, hu⟩
      refine hyn (algebraMap (w.adicCompletion H) Ω
        (((u⁻¹ : (w.adicCompletionIntegers H)ˣ) : w.adicCompletionIntegers H) :
          w.adicCompletion H)) ?_ (hint _)
      have h1 : ((u⁻¹ : (w.adicCompletionIntegers H)ˣ) : w.adicCompletionIntegers H) *
          (⟨x, hyi⟩ : w.adicCompletionIntegers H) = 1 := by
        rw [← hu]
        exact u.inv_mul
      rw [← map_mul]
      exact (congrArg (algebraMap (w.adicCompletion H) Ω) (congrArg Subtype.val h1)).trans
        (map_one _)
    have hmem : (⟨x, hyi⟩ : w.adicCompletionIntegers H) ∈
        IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hx'
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hxz : x = (ϖ : w.adicCompletion H) * (z : w.adicCompletion H) :=
      congrArg Subtype.val hz
    rw [← map_inv₀, ← map_mul, hxz, mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    exact hint z
  · have h1 := hint 1
    rw [OneMemClass.coe_one, map_one] at h1
    exact h.2.2.1.2 1 (one_mul 1) h1

end Uniformizer

section PrimaryPolynomial

variable {R : Type*} [CommRing R]

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279, with Appendix A, Definition A.1, (ADIII A.1.1). The
primary division polynomials in the relative Lubin–Tate parameter f(T) = πT + T^q:
P_0 = T and P_{j+1} = τ^j(π) P_j + P_j^q. -/
@[expose] def primaryDivisionPoly (π : R) (τ : R ≃+* R) (q : ℕ) : ℕ → Polynomial R
  | 0 => Polynomial.X
  | j + 1 => Polynomial.C ((τ ^ j) π) * primaryDivisionPoly π τ q j +
      primaryDivisionPoly π τ q j ^ q

/-- Paper: ADIII (A.1.1). P_0 = T. -/
theorem primaryDivisionPoly_zero (π : R) (τ : R ≃+* R) (q : ℕ) :
    primaryDivisionPoly π τ q 0 = Polynomial.X :=
  rfl

/-- Paper: ADIII (A.1.1). P_{j+1} = τ^j(π) P_j + P_j^q. -/
theorem primaryDivisionPoly_succ (π : R) (τ : R ≃+* R) (q j : ℕ) :
    primaryDivisionPoly π τ q (j + 1) =
      Polynomial.C ((τ ^ j) π) * primaryDivisionPoly π τ q j + primaryDivisionPoly π τ q j ^ q :=
  rfl

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. The quotient P_m/P_{m-1} =
σ_v^{m-1}(π_v) + P_{m-1}(T)^{q_v-1}, here with index n = m - 1. -/
@[expose] def primitiveDivisionPoly (π : R) (τ : R ≃+* R) (q n : ℕ) : Polynomial R :=
  Polynomial.C ((τ ^ n) π) + primaryDivisionPoly π τ q n ^ (q - 1)

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. P_m = P_{m-1} · (σ_v^{m-1}(π_v) + P_{m-1}^{q-1})
for q ≥ 1, i.e. (9.3.2) as an identity of polynomials. -/
theorem primaryDivisionPoly_succ_eq_mul (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    primaryDivisionPoly π τ q (n + 1) =
      primaryDivisionPoly π τ q n * primitiveDivisionPoly π τ q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [primaryDivisionPoly_succ, primitiveDivisionPoly, Nat.add_sub_cancel_left, pow_add, pow_one,
    mul_add, mul_comm]

end PrimaryPolynomial

section Sec9ProdHelpers

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- A product of monic linear factors is monic of degree the number of factors. -/
private theorem sec9_prod_monic [Nontrivial K] (a : ι → K) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).Monic ∧
      (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree = Nat.card ι := by
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]

/-- The constant coefficient of a product of linear factors. -/
private theorem sec9_prod_coeff_zero (a : ι → K) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).coeff 0 = (-1) ^ Nat.card ι * ∏ i, a i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  rw [Finset.prod_neg, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The coefficients of a product of linear factors with roots in a subring lie in it. -/
private theorem sec9_prod_coeff_mem (S : Subring K) (a : ι → K) (ha : ∀ i, a i ∈ S) (n : ℕ) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).coeff n ∈ S := by
  have h : ∏ i, (Polynomial.X - Polynomial.C (a i)) =
      (∏ i, (Polynomial.X - Polynomial.C (⟨a i, ha i⟩ : S))).map S.subtype := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Subring.subtype_apply]
  rw [h, Polynomial.coeff_map]
  exact Subtype.property _

end Sec9ProdHelpers

section Sec9PrimaryHelpers

variable {R : Type*} [CommRing R]

/-- P_n is monic of degree q^n for q ≥ 2. -/
private theorem sec9_primary_monic [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) :
    (primaryDivisionPoly π τ q n).Monic ∧ (primaryDivisionPoly π τ q n).natDegree = q ^ n := by
  induction n with
  | zero =>
    exact ⟨Polynomial.monic_X, by rw [primaryDivisionPoly_zero, Polynomial.natDegree_X, pow_zero]⟩
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have hpow : (primaryDivisionPoly π τ q n ^ q).Monic := hm.pow q
    have hpd : (primaryDivisionPoly π τ q n ^ q).natDegree = q ^ (n + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ']
    have hlt : (Polynomial.C ((τ ^ n) π) * primaryDivisionPoly π τ q n).degree <
        (primaryDivisionPoly π τ q n ^ q).degree := by
      apply Polynomial.degree_lt_degree
      rw [hpd]
      calc (Polynomial.C ((τ ^ n) π) * primaryDivisionPoly π τ q n).natDegree
          ≤ (primaryDivisionPoly π τ q n).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = q ^ n := hd
        _ < q ^ (n + 1) := Nat.pow_lt_pow_right hq (Nat.lt_succ_self n)
    rw [primaryDivisionPoly_succ]
    exact ⟨hpow.add_of_right hlt,
      by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hpd]⟩

/-- The quotient (9.3.2) is monic of degree q^n (q − 1) for q ≥ 2. -/
private theorem sec9_primitive_monic [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) :
    (primitiveDivisionPoly π τ q n).Monic ∧
      (primitiveDivisionPoly π τ q n).natDegree = q ^ n * (q - 1) := by
  obtain ⟨hm, hd⟩ := sec9_primary_monic π τ hq n
  have hpow : (primaryDivisionPoly π τ q n ^ (q - 1)).Monic := hm.pow _
  have hpd : (primaryDivisionPoly π τ q n ^ (q - 1)).natDegree = q ^ n * (q - 1) := by
    rw [hm.natDegree_pow, hd, mul_comm]
  have hlt : (Polynomial.C ((τ ^ n) π)).degree <
      (primaryDivisionPoly π τ q n ^ (q - 1)).degree := by
    apply Polynomial.degree_lt_degree
    rw [hpd, Polynomial.natDegree_C]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  rw [primitiveDivisionPoly]
  exact ⟨hpow.add_of_right hlt,
    by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hpd]⟩

/-- P_n(0) = 0 for q ≥ 1. -/
private theorem sec9_primary_eval_zero (π : R) (τ : R ≃+* R) {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (primaryDivisionPoly π τ q n).eval 0 = 0 := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, Polynomial.eval_X]
  | succ n ih =>
    rw [primaryDivisionPoly_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      ih, mul_zero, zero_pow hq, add_zero]

/-- P_n ≡ T^{q^n} modulo an ideal containing all conjugates τ^j(π). -/
private theorem sec9_primary_map_mk (π : R) (τ : R ≃+* R) (q : ℕ) (I : Ideal R)
    (hπ : ∀ j, (τ ^ j) π ∈ I) (n : ℕ) :
    (primaryDivisionPoly π τ q n).map (Ideal.Quotient.mk I) = Polynomial.X ^ (q ^ n) := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, Polynomial.map_X, pow_zero, pow_one]
  | succ n ih =>
    rw [primaryDivisionPoly_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, ih, Ideal.Quotient.eq_zero_iff_mem.mpr (hπ n), map_zero, zero_mul,
      zero_add, ← pow_mul, ← pow_succ]

/-- The quotient (9.3.2) is Eisenstein at an ideal containing the conjugates of π whose square
does not contain τ^n(π). -/
private theorem sec9_primitive_isEisensteinAt [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ}
    (hq : 2 ≤ q) (I : Ideal R) (hI : I ≠ ⊤) (hπ : ∀ j, (τ ^ j) π ∈ I) (n : ℕ)
    (hn : (τ ^ n) π ∉ I ^ 2) : (primitiveDivisionPoly π τ q n).IsEisensteinAt I := by
  obtain ⟨hm, hd⟩ := sec9_primitive_monic π τ hq n
  refine hm.isEisensteinAt_of_mem_of_notMem hI (fun {k} hk ↦ ?_) ?_
  · rw [hd] at hk
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, primitiveDivisionPoly,
      Polynomial.map_add, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (hπ n), map_zero,
      zero_add, Polynomial.map_pow, sec9_primary_map_mk π τ q I hπ n, ← pow_mul,
      Polynomial.coeff_X_pow]
    simp only [hk.ne, ↓reduceIte]
  · rw [Polynomial.coeff_zero_eq_eval_zero, primitiveDivisionPoly, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_pow, sec9_primary_eval_zero π τ (by omega) n,
      zero_pow (by omega), add_zero]
    exact hn

/-- An irreducible element of a discrete valuation ring is not in the square of the maximal
ideal. -/
private theorem sec9_irreducible_notMem_sq [IsDomain R] [IsDiscreteValuationRing R] {x : R}
    (hx : Irreducible x) : x ∉ IsLocalRing.maximalIdeal R ^ 2 := by
  rw [hx.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨y, hy⟩
  apply hx.not_isUnit
  have h1 : x * 1 = x * (x * y) := by rw [mul_one, ← mul_assoc, ← sq]; exact hy
  exact IsUnit.of_mul_eq_one y (mul_left_cancel₀ hx.ne_zero h1).symm

end Sec9PrimaryHelpers

section Sec9PrimaryConjugacy

open PowerSeries

variable {R : Type*} [CommRing R]

/-- A twisted affine equation x = d + c τ(x) with c topologically nilpotent has a solution in an
adically complete ring. -/
private theorem un318_fixed_point (I : Ideal R) [IsAdicComplete I R] (τ : R →+* R)
    (hτ : I ≤ I.comap τ) {c : R} (hc : c ∈ I) (d : R) : ∃ x, x = d + c * τ x := by
  let s : ℕ → R := fun n ↦ Nat.rec 0 (fun _ y ↦ d + c * τ y) n
  have hs (n : ℕ) : s (n + 1) = d + c * τ (s n) := rfl
  have hτn (n : ℕ) {x : R} (hx : x ∈ I ^ n) : τ x ∈ I ^ n :=
    Ideal.le_comap_pow τ n (Ideal.pow_right_mono hτ n hx)
  have hstep (n : ℕ) : s (n + 1) - s n ∈ I ^ n := by
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      have he : s (n + 1 + 1) - s (n + 1) = c * τ (s (n + 1) - s n) := by
        rw [hs (n + 1), map_sub, mul_sub]
        nth_rewrite 2 [hs n]
        ring
      rw [he, pow_succ']
      exact Ideal.mul_mem_mul hc (hτn n ih)
  have hmod (n : ℕ) (x y : R) : x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := s) (by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact SModEq.rfl
    | succ n hn ih =>
      refine ih.trans (SModEq.symm ?_)
      rw [hmod]
      exact Ideal.pow_le_pow_right hn (hstep n))
  refine ⟨L, sub_eq_zero.mp (IsHausdorff.haus (I := I) inferInstance _ fun n ↦ ?_)⟩
  rw [hmod, sub_zero]
  have h1 := (hmod _ _ _).mp (hL (n + 1))
  have h2 := Ideal.mul_mem_mul hc (hτn n ((hmod _ _ _).mp (hL n)))
  rw [← pow_succ'] at h2
  have he : L - (d + c * τ L) = c * τ (s n - L) - (s (n + 1) - L) := by
    rw [hs, map_sub]
    ring
  rw [he]
  exact Ideal.pow_le_pow_right n.le_succ (sub_mem h2 h1)

/-- The defect u^τ(A) − (πu + u^q) of the twisted conjugacy equation. -/
private def un318_defect (π : R) (τ : R →+* R) (q : ℕ) (A u : R⟦X⟧) : R⟦X⟧ :=
  (u.map τ).subst A - (C π * u + u ^ q)

/-- Changing u in degrees ≥ n changes the defect in degrees ≥ n. -/
private theorem un318_defect_congr (π : R) (τ : R →+* R) (q : ℕ) {A : R⟦X⟧}
    (hA : constantCoeff A = 0) {u u' : R⟦X⟧} {n : ℕ} (h : X ^ n ∣ u - u') :
    X ^ n ∣ un318_defect π τ q A u - un318_defect π τ q A u' := by
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  have he : un318_defect π τ q A u - un318_defect π τ q A u' =
      ((u - u').map τ).subst A - (C π * (u - u') + (u ^ q - u' ^ q)) := by
    rw [un318_defect, un318_defect, map_sub, subst_sub hs]
    ring
  rw [he]
  refine dvd_sub ?_ (dvd_add (h.mul_left _) (h.trans (sub_dvd_pow_sub_pow _ _ _)))
  obtain ⟨y, hy⟩ := h
  rw [hy, map_mul, map_pow, map_X, subst_mul hs, subst_pow hs, subst_X hs]
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hA) n).mul_right _

/-- Adding xT^n to u changes the degree-n coefficient of the defect by π^n τ(x) − πx. -/
private theorem un318_defect_coeff_add {π : R} (τ : R →+* R) {q : ℕ} (hq : 2 ≤ q) {A u : R⟦X⟧}
    (hA : constantCoeff A = 0) (hA' : coeff 1 A = π) (hu : constantCoeff u = 0) {n : ℕ}
    (hn : 1 ≤ n) (x : R) :
    coeff n (un318_defect π τ q A (u + C x * X ^ n)) =
      coeff n (un318_defect π τ q A u) + (π ^ n * τ x - π * x) := by
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  let y := C x * (X : R⟦X⟧) ^ n
  have hy : constantCoeff y = 0 := by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  have hpow : coeff n ((u + y) ^ q - u ^ q) = 0 := by
    have hg := (Commute.all (u + y) u).mul_geom_sum₂ q
    rw [add_sub_cancel_left] at hg
    have hz : X ∣ ∑ i ∈ Finset.range q, (u + y) ^ i * u ^ (q - 1 - i) := by
      rw [X_dvd_iff, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_mul, map_pow, map_pow, map_add, hu, hy, add_zero, ← pow_add]
      exact zero_pow (by have := Finset.mem_range.mp hi; omega)
    obtain ⟨z, hz⟩ := hz
    rw [← hg, hz, show y * (X * z) = X ^ (n + 1) * (C x * z) by simp only [y]; ring,
      coeff_X_pow_mul', ite_eq_right (by omega)]
  have hAn : coeff n (A ^ n) = π ^ n := by
    obtain ⟨z, rfl⟩ := X_dvd_iff.mpr hA
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hA'
    rw [mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply,
      map_pow, ← hA']
  have he : un318_defect π τ q A (u + y) = un318_defect π τ q A u +
      (C (τ x) * A ^ n - C π * y - ((u + y) ^ q - u ^ q)) := by
    rw [un318_defect, un318_defect, map_add, subst_add hs]
    have : (y.map τ).subst A = C (τ x) * A ^ n := by
      rw [map_mul, map_pow, map_X, map_C, subst_mul hs, subst_pow hs, subst_X hs, subst_C]
      rfl
    rw [this]
    ring
  change coeff n (un318_defect π τ q A (u + y)) = _
  rw [he, map_add, map_sub, map_sub, hpow, sub_zero, coeff_C_mul, hAn, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_self, mul_one, mul_comm (τ x)]

/-- The twisted conjugacy equation u^τ(A(T)) = πu(T) + u(T)^q has a solution u = T + ⋯ when π
divides every defect: the coefficients are found one at a time from x = d + π^k τ(x). -/
private theorem un318_exists_conjugacy {π : R} [IsAdicComplete (Ideal.span {π}) R]
    (τ : R →+* R) (hτ : π ∣ τ π) {q : ℕ} (hq : 2 ≤ q) {A : R⟦X⟧}
    (hA : constantCoeff A = 0) (hA' : coeff 1 A = π)
    (hd : ∀ (u : R⟦X⟧) (n : ℕ), π ∣ coeff n (un318_defect π τ q A u)) :
    ∃ u : R⟦X⟧, constantCoeff u = 0 ∧ coeff 1 u = 1 ∧
      (u.map τ).subst A = C π * u + u ^ q := by
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  have hI : Ideal.span {π} ≤ (Ideal.span {π}).comap τ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact hτ
  have step (n : ℕ) (u : R⟦X⟧) (hu : constantCoeff u = 0)
      (hn : X ^ (n + 2) ∣ un318_defect π τ q A u) :
      ∃ x : R, X ^ (n + 3) ∣ un318_defect π τ q A (u + C x * X ^ (n + 2)) := by
    obtain ⟨d, hd'⟩ := hd u (n + 2)
    obtain ⟨x, hx⟩ := un318_fixed_point (Ideal.span {π}) τ hI (c := π ^ (n + 1))
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self π) _ n.succ_pos) d
    refine ⟨x, X_pow_dvd_iff.mpr fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · have h := un318_defect_congr π τ q hA (u := u + C x * X ^ (n + 2)) (u' := u) (n := n + 2)
        (by rw [add_sub_cancel_left]; exact dvd_mul_left _ _)
      have h' := X_pow_dvd_iff.mp ((dvd_sub_left hn).mp h) m hm
      exact h'
    · rw [un318_defect_coeff_add τ hq hA hA' hu (by omega), hd']
      linear_combination (-π) * hx
  choose! f hf using step
  let S : ℕ → R⟦X⟧ := fun n ↦ Nat.rec X (fun k u ↦ u + C (f k u) * X ^ (k + 2)) n
  have hS (n : ℕ) : S (n + 1) = S n + C (f n (S n)) * X ^ (n + 2) := rfl
  have hS' (n : ℕ) : constantCoeff (S n) = 0 ∧ X ^ (n + 2) ∣ un318_defect π τ q A (S n) := by
    induction n with
    | zero =>
      refine ⟨constantCoeff_X, X_pow_dvd_iff.mpr fun m hm ↦ ?_⟩
      change coeff m (un318_defect π τ q A X) = 0
      rw [un318_defect, map_X, subst_X hs, map_sub, map_add, coeff_C_mul, coeff_X_pow,
        ite_eq_right (by omega), add_zero, coeff_X]
      interval_cases m
      · rw [coeff_zero_eq_constantCoeff_apply, hA, ite_eq_right zero_ne_one, mul_zero, sub_zero]
      · rw [hA', ite_eq_left rfl, mul_one, sub_self]
    | succ n ih =>
      refine ⟨?_, hS n ▸ hf n (S n) ih.1 ih.2⟩
      rw [hS, map_add, ih.1, map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero,
        add_zero]
  have hdvd (n k : ℕ) : X ^ (n + 2) ∣ S (n + k) - S n := by
    induction k with
    | zero => rw [add_zero, sub_self]; exact dvd_zero _
    | succ k ih =>
      rw [← add_assoc, hS, add_sub_right_comm]
      exact dvd_add ih ((pow_dvd_pow _ (by omega)).mul_left _)
  let u : R⟦X⟧ := mk fun n ↦ coeff n (S n)
  have hu (n : ℕ) : X ^ n ∣ u - S n := by
    refine X_pow_dvd_iff.mpr fun m hm ↦ ?_
    rw [map_sub, coeff_mk]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have h := X_pow_dvd_iff.mp (hdvd m (k + 1)) m (by omega)
    rw [map_sub, sub_eq_zero, ← add_assoc] at h
    rw [h, sub_self]
  refine ⟨u, ?_, ?_, sub_eq_zero.mp (PowerSeries.ext fun n ↦ ?_)⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply,
      (hS' 0).1]
  · rw [coeff_mk, show S 1 = _ from hS 0, map_add, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), mul_zero, add_zero]
    exact coeff_one_X
  · have h1 := X_pow_dvd_iff.mp (un318_defect_congr π τ q hA (hu (n + 1))) n n.lt_succ_self
    rw [map_sub, X_pow_dvd_iff.mp (hS' (n + 1)).2 n (by omega), sub_zero] at h1
    rw [map_zero]
    exact h1

/-- If A reduces to T^q and τ lifts the q-power map in characteristic p, with q a power of p,
then u^τ(A) ≡ u^q. -/
private theorem un318_map_subst {k : Type*} [CommRing k] (r : R →+* k) (τ : R →+* R) {p f : ℕ}
    [Fact p.Prime] [CharP k p] (hτ : ∀ x, r (τ x) = r x ^ p ^ f) {A : R⟦X⟧}
    (hA : constantCoeff A = 0) (hA' : A.map r = X ^ p ^ f) (u : R⟦X⟧) :
    PowerSeries.map r ((u.map τ).subst A) = (u.map r) ^ p ^ f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs : HasSubst A := .of_constantCoeff_zero' hA
  have h1 : PowerSeries.map r ((u.map τ).subst A) = ((u.map τ).map r).subst (A.map r) :=
    map_subst hs _
  have h2 : (u.map τ).map r = (u.map r).map (iterateFrobenius k p f) := by
    ext n
    rw [coeff_map, coeff_map, coeff_map, coeff_map, hτ, iterateFrobenius_def]
  rw [h1, h2, hA', ← expand_apply (p ^ f) (pow_ne_zero f hp), ← map_expand,
    map_iterateFrobenius_expand p hp]

/-- The primary polynomials iterate the twists of f(T) = πT + T^q: if u^τ(A) = f(u) and B_n is
the n-th twisted iterate of A, then P_n(u) = u^{τ^n}(B_n). -/
private theorem un318_primary_subst {π : R} (τ : R ≃+* R) (q : ℕ) {A u : R⟦X⟧}
    (hA : constantCoeff A = 0) (hu : constantCoeff u = 0)
    (h : (u.map (τ : R →+* R)).subst A = C π * u + u ^ q) {B : ℕ → R⟦X⟧} (hB0 : B 0 = X)
    (hB : ∀ n, constantCoeff (B n) = 0)
    (hBs : ∀ n, B (n + 1) = (A.map ((τ ^ n : R ≃+* R) : R →+* R)).subst (B n)) (n : ℕ) :
    (primaryDivisionPoly π τ q n : R⟦X⟧).subst u =
      (u.map ((τ ^ n : R ≃+* R) : R →+* R)).subst (B n) := by
  have hsu : HasSubst u := .of_constantCoeff_zero' hu
  have hsA : HasSubst A := .of_constantCoeff_zero' hA
  induction n with
  | zero =>
    have he : ((τ ^ 0 : R ≃+* R) : R →+* R) = RingHom.id R := rfl
    rw [primaryDivisionPoly_zero, Polynomial.coe_X, subst_X hsu, hB0, he, map_id, X_subst]
    rfl
  | succ n ih =>
    have hsB : HasSubst (B n) := .of_constantCoeff_zero' (hB n)
    let t : R →+* R := ((τ ^ n : R ≃+* R) : R →+* R)
    have hsA' : HasSubst (A.map t) := .of_constantCoeff_zero' (by
      rw [constantCoeff_map, hA, map_zero])
    have ht : ((τ ^ (n + 1) : R ≃+* R) : R →+* R) = t.comp (τ : R →+* R) := by
      ext x
      rw [pow_succ]
      rfl
    have hm : (u.map (t.comp (τ : R →+* R))).subst (A.map t) = C (t π) * u.map t + u.map t ^ q := by
      have h'' : PowerSeries.map t ((u.map (τ : R →+* R)).subst A) =
        ((u.map (τ : R →+* R)).map t).subst (A.map t) := map_subst hsA _
      have h' := congrArg (PowerSeries.map t) h
      rw [h'', map_add, map_mul, map_pow, map_C] at h'
      rw [map_comp]
      exact h'
    rw [primaryDivisionPoly_succ, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, subst_add hsu, subst_mul hsu, subst_pow hsu, ih, hBs, ht,
      ← subst_comp_subst_apply hsA' hsB, hm, subst_add hsB, subst_mul hsB, subst_pow hsB,
      subst_C, subst_C]
    rfl

/-- Substituting B into a series with zero constant term and linear coefficient one gives a unit
multiple of B. -/
private theorem un318_span_subst {u B : R⟦X⟧} (hu : constantCoeff u = 0) (hu' : coeff 1 u = 1)
    (hB : constantCoeff B = 0) : Ideal.span {u.subst B} = Ideal.span {B} := by
  have hs : HasSubst B := .of_constantCoeff_zero' hB
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hu
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hu'
  have hg : IsUnit (g.subst B) := by
    have : IsUnit g := isUnit_iff_constantCoeff.mpr (hu' ▸ isUnit_one)
    rw [← coe_substAlgHom hs]
    exact this.map _
  rw [subst_mul hs, subst_X hs]
  exact Ideal.span_singleton_mul_right_unit hg B

end Sec9PrimaryConjugacy

section Sec9NormHelpers

variable {F : Type*} [Field F] [NumberField F]

/-- The norm of a prime is at least two. -/
private theorem sec9_two_le_absNorm (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ v.asIdeal.absNorm :=
  lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
    (fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))

end Sec9NormHelpers

section Sec9AdjoinHelpers

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Adjoining b or ± b gives the same field. -/
private theorem sec9_adjoin_sign_mul (n : ℕ) (b : E) :
    IntermediateField.adjoin K {b} = IntermediateField.adjoin K {(-1) ^ n * b} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hb : (-1) ^ n * ((-1) ^ n * b) = b := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hmem : (-1) ^ n * ((-1) ^ n * b) ∈ IntermediateField.adjoin K {(-1) ^ n * b} :=
      mul_mem (pow_mem (neg_mem (one_mem _)) n) (IntermediateField.mem_adjoin_simple_self K _)
    rwa [hb] at hmem
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) n)
      (IntermediateField.mem_adjoin_simple_self K _)

end Sec9AdjoinHelpers

section Sec9PointHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

/-- Every value of a geometric point on the division algebra is integral over 𝒪_L: the
division algebra is finite over 𝒪_L (Lemma 3.2). -/
private theorem sec9_point_isLocalIntegral
    (P : (w.adicCompletion H ⊗[w.adicCompletionIntegers H]
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m)) →ₐ[w.adicCompletion H] Ω)
    (d : PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) :
    IsLocalIntegral w (P (1 ⊗ₜ d)) := by
  obtain ⟨b⟩ := M.divisionAlgebra_basis s m
  have hfin : Module.Finite (w.adicCompletionIntegers H)
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) := Module.Finite.of_basis b
  obtain ⟨p, hp, hroot⟩ := Algebra.IsIntegral.isIntegral (R := w.adicCompletionIntegers H) d
  refine ⟨p, hp, ?_⟩
  let φ : (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) →+* Ω :=
    P.toRingHom.comp (Algebra.TensorProduct.includeRight (R := w.adicCompletionIntegers H)
      (A := w.adicCompletion H)
      (B := PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m)).toRingHom
  have hφ : φ.comp (algebraMap (w.adicCompletionIntegers H)
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m)) =
      (algebraMap (w.adicCompletion H) Ω).comp (w.adicCompletionIntegers H).subtype := by
    ext r
    show P (Algebra.TensorProduct.includeRight (algebraMap (w.adicCompletionIntegers H)
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) r)) =
      algebraMap (w.adicCompletion H) Ω (r : w.adicCompletion H)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (w.adicCompletionIntegers H)
      (w.adicCompletion H), AlgHom.commutes]
    rfl
  have h := congrArg φ hroot
  rw [Polynomial.hom_eval₂, map_zero, hφ] at h
  exact h

end Sec9PointHelpers

section OrbitPolynomial

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Ipm" => primeIdeal v ^ (m : ℕ)

/-- Paper: Complete Definition III.2.7.3.1, p. 279. A primitive division point: a geometric point P of
G_w[𝔭^m] of exact level 𝔭^m, i.e. [a]P is the origin (its coordinate P([a](X)) vanishes) only
for a ∈ 𝔭^m. -/
@[expose] def IsPrimitiveDivisionPoint (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Prop :=
  ∀ a : 𝓞 F, P (1 ⊗ₜ Ideal.Quotient.mk _ (M.completedScalar w a)) = 0 → a ∈ v.asIdeal ^ (m : ℕ)

/-- Paper: Complete Definition III.2.7.3.1, p. 279. Non-vacuity of `IsPrimitiveDivisionPoint`: primitive points
exist (a generator of the free rank-one A/𝔭^m-module of points), and the coordinate of a
primitive point is nonzero (it is not the origin). -/
theorem exists_isPrimitiveDivisionPoint [IsAlgClosure Lw Ω] :
    (∃ P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, IsPrimitiveDivisionPoint M s m Ω P) ∧
      ∀ P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, IsPrimitiveDivisionPoint M s m Ω P →
        divisionPointCoord M s m Ω P ≠ 0 := by
  constructor
  · obtain ⟨P₀, -, hfree⟩ := divisionPoints_freeRankOne M s m Ω
    refine ⟨P₀, fun a ha ↦ ?_⟩
    obtain ⟨Q, hQ, -⟩ := existsUnique_isScalarDivisionPoint M s m Ω a P₀
    have hQ0 : divisionPointCoord M s m Ω Q = 0 :=
      ((isScalarDivisionPoint_iff M s m Ω a P₀ Q).mp hQ).trans ha
    have h := (hfree a 0 Q hQ).mp ((isScalarDivisionPoint_zero M s m Ω P₀ Q).mpr hQ0)
    rwa [sub_zero] at h
  · intro P hP h0
    have h1 : (1 : 𝓞 F) ∈ v.asIdeal ^ (m : ℕ) := by
      apply hP 1
      rw [IntegralModel.completedScalar, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
        PowerSeries.map_X]
      exact h0
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (Ideal.pow_le_self m.ne_zero h1))

/-- Paper: Complete Definition III.2.7.3.1, p. 279. The value t = P(f) at a point P of an integral local
parameter f ∈ 𝒪_L⟦X⟧ (f(0) = 0, f'(0) ∈ 𝒪_L^×). -/
@[expose] def parameterValue (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  P (1 ⊗ₜ Ideal.Quotient.mk _ f)

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The parameter [a](t) = f([a]P) given by the formal
scalar action: P evaluated at f([a](X)). -/
@[expose] def scalarParameterValue (f : PowerSeries Rw) (a : 𝓞 F)
    (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  P (1 ⊗ₜ Ideal.Quotient.mk _ (f.subst (M.completedScalar w a)))

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The polynomial of the unit orbit
W_{t_m}(Z) = ∏_{e ∈ E_{𝔭^m}} (Z − [e](t_m)), the product over E_{𝔭^m} ⊆ (A/𝔭^m)^× with each e
represented by a global unit. -/
@[expose] def orbitPolynomial (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    Polynomial Ω :=
  haveI : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  letI : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  ∏ ε : unitResidueImage (primeIdeal v ^ (m : ℕ)), (Polynomial.X - Polynomial.C
    (scalarParameterValue M s m Ω f ((unitResidueImage.lift _ ε : (𝓞 F)ˣ) : 𝓞 F) P))

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The orbit product b_m = ∏_{e ∈ E_{𝔭^m}} [e](t_m). -/
@[expose] def orbitProduct (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  haveI : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  letI : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  ∏ ε : unitResidueImage (primeIdeal v ^ (m : ℕ)),
    scalarParameterValue M s m Ω f ((unitResidueImage.lift _ ε : (𝓞 F)ˣ) : 𝓞 F) P

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. W_{t_m} is monic of degree |E_{𝔭^m}|. -/
theorem orbitPolynomial_monic (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    (orbitPolynomial M s m Ω f P).Monic ∧
      (orbitPolynomial M s m Ω f P).natDegree = Nat.card (unitResidueImage (primeIdeal v ^ (m : ℕ))) := by
  have : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  let : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  exact sec9_prod_monic _

/-- Paper: Complete Definition III.2.7.3.1 and Lemma III.2.7.3.2, p. 279. The constant coefficient is
W_{t_m}(0) = (−1)^{|E_{𝔭^m}|} b_m. -/
theorem orbitPolynomial_coeff_zero (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    (orbitPolynomial M s m Ω f P).coeff 0 =
      (-1) ^ Nat.card (unitResidueImage (primeIdeal v ^ (m : ℕ))) * orbitProduct M s m Ω f P := by
  have : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  let : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  exact sec9_prod_coeff_zero _

variable [IsAlgClosure (w.adicCompletion H) Ω]

section Sec9Evaluation

open PowerSeries

/-- A series evaluated at an integral coordinate is determined by that coordinate.
Weierstrass division by its monic equation reduces the assertion to polynomials. -/
private theorem sec9_eval_ext {R E : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field E] [Algebra R E]
    (p q : PowerSeries R →ₐ[R] E) (hi : IsIntegral R (p X)) (h : p X = q X)
    (f : PowerSeries R) : p f = q f := by
  have hp (φ : PowerSeries R →ₐ[R] E) (t : Polynomial R) :
      φ (t : PowerSeries R) = Polynomial.aeval (φ X) t := by
    rw [Polynomial.aeval_algHom_apply, ← subst_coe HasSubst.X', X_subst]
  obtain ⟨t, ht, he⟩ := hi
  have hn : (t : PowerSeries R).map (IsLocalRing.residue R) ≠ 0 := by
    intro hz
    have h1 := congrArg (coeff t.natDegree) hz
    rw [coeff_map, Polynomial.coeff_coe, ht.coeff_natDegree, map_one, map_zero] at h1
    exact one_ne_zero h1
  obtain ⟨u, r, hr⟩ := exists_isWeierstrassDivision f hn
  have hz : Polynomial.aeval (p X) t = 0 := he
  rw [hr.eq_mul_add, map_add, map_add, map_mul, map_mul, hp, hp, hp, hp, ← h, hz,
    zero_mul, zero_mul]

private def sec9_eval (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : PowerSeries Rw →ₐ[Rw] Ω :=
  (P.restrictScalars Rw).comp
    (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ Rw (M.divisionIdeal s m)))

private theorem sec9_eval_int (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (f : PowerSeries Rw) :
    IsIntegral Rw (sec9_eval M s m Ω P f) :=
  sec9_point_isLocalIntegral M s m Ω P _

private theorem sec9_hasSubst (a : 𝓞 F) : HasSubst (M.completedScalar w a) :=
  .of_constantCoeff_zero' (by rw [IntegralModel.completedScalar, ← coeff_zero_eq_constantCoeff,
    coeff_map, coeff_zero_eq_constantCoeff,
    (M.action.act a).zero_constantCoeff, map_zero])

private theorem sec9_eval_subst (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) {a : 𝓞 F}
    (hQ : IsScalarDivisionPoint M s m Ω a P Q) (f : PowerSeries Rw) :
    sec9_eval M s m Ω Q f = sec9_eval M s m Ω P (f.subst (M.completedScalar w a)) := by
  have hs := sec9_hasSubst M (w := w) a
  rw [← coe_substAlgHom hs]
  exact sec9_eval_ext _ ((sec9_eval M s m Ω P).comp (substAlgHom hs))
    (sec9_eval_int M s m Ω Q X) (by rw [AlgHom.comp_apply, coe_substAlgHom, subst_X hs]; exact hQ) f

private theorem sec9_scalar_comp {P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} {d : 𝓞 F}
    (hd : IsScalarDivisionPoint M s m Ω d P Q) (x : 𝓞 F) :
    sec9_eval M s m Ω Q (M.completedScalar w x) =
      sec9_eval M s m Ω P (M.completedScalar w (x * d)) := by
  rw [sec9_eval_subst M s m Ω P Q hd, IntegralModel.completedScalar,
    IntegralModel.completedScalar, IntegralModel.completedScalar, M.action.act_mul_toPowerSeries]
  exact congrArg (sec9_eval M s m Ω P) (PowerSeries.map_subst (M.action.act d).hasSubst _).symm

private theorem sec9_param_eq (f : PowerSeries Rw) (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (a b : 𝓞 F) :
    scalarParameterValue M s m Ω f a P = scalarParameterValue M s m Ω f b P ↔
      sec9_eval M s m Ω P (M.completedScalar w a) = sec9_eval M s m Ω P (M.completedScalar w b) := by
  let p := sec9_eval M s m Ω P
  have step (x y : PowerSeries Rw) (hx : HasSubst x) (hy : HasSubst y) (h : p x = p y)
      (t : PowerSeries Rw) : p (t.subst x) = p (t.subst y) := by
    rw [← coe_substAlgHom hx, ← coe_substAlgHom hy]
    exact sec9_eval_ext (p.comp (substAlgHom hx)) (p.comp (substAlgHom hy))
      (by rw [AlgHom.comp_apply, coe_substAlgHom, subst_X hx]; exact sec9_eval_int M s m Ω P x)
      (by rw [AlgHom.comp_apply, AlgHom.comp_apply, coe_substAlgHom, coe_substAlgHom,
        subst_X hx, subst_X hy]; exact h) t
  have ha := sec9_hasSubst M (w := w) a
  have hb := sec9_hasSubst M (w := w) b
  have hf : HasSubst f := .of_constantCoeff_zero' hf0
  refine ⟨fun h ↦ ?_, fun h ↦ step _ _ ha hb h f⟩
  have ha' := hf.comp ha
  have hb' := hf.comp hb
  rw [coe_substAlgHom] at ha' hb'
  have he := step _ _ ha' hb' h (f.substInvOfIsUnit hf1)
  rw [← subst_comp_subst_apply hf ha, ← subst_comp_subst_apply hf hb,
    subst_substInvOfIsUnit_left _ hf0 hf1, subst_X ha, subst_X hb] at he
  exact he

end Sec9Evaluation

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. On a primitive division point the scalar action is free,
and an integral local parameter separates the points: [a](t_m) = [b](t_m) exactly when
a ≡ b mod 𝔭^m. In particular the roots of W_{t_m} are distinct. -/
theorem scalarParameterValue_eq_iff (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (a b : 𝓞 F) :
    scalarParameterValue M s m Ω f a P = scalarParameterValue M s m Ω f b P ↔
      a - b ∈ v.asIdeal ^ (m : ℕ) := by
  obtain ⟨P₀, hgen, hfree⟩ := divisionPoints_freeRankOne M s m Ω
  obtain ⟨d, hd⟩ := hgen P
  have he (x y : 𝓞 F) :
      sec9_eval M s m Ω P₀ (M.completedScalar w x) =
        sec9_eval M s m Ω P₀ (M.completedScalar w y) ↔ x - y ∈ v.asIdeal ^ (m : ℕ) := by
    obtain ⟨Q, hQ, -⟩ := existsUnique_isScalarDivisionPoint M s m Ω x P₀
    rw [← hfree x y Q hQ]
    exact ⟨fun h ↦ Eq.trans hQ h, fun h ↦ Eq.trans (Eq.symm hQ) h⟩
  have hd' (x : 𝓞 F) :
      sec9_eval M s m Ω P (M.completedScalar w x) =
        sec9_eval M s m Ω P₀ (M.completedScalar w (x * d)) :=
    sec9_scalar_comp M s m Ω hd x
  rw [sec9_param_eq M s m Ω f hf0 hf1 P a b, hd', hd', he, ← sub_mul]
  refine ⟨fun h ↦ hP _ ?_, fun h ↦ Ideal.mul_mem_right _ _ h⟩
  have h' := (he ((a - b) * d) 0).mpr (by rwa [sub_zero])
  rw [← hd', IntegralModel.completedScalar, IntegralModel.completedScalar, M.action.act_zero,
    map_zero, map_zero] at h'
  exact h'

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. The coefficients of W_{t_m} are integral over 𝒪_{H_w}. -/
theorem orbitPolynomial_coeff_isLocalIntegral (f : PowerSeries Rw)
    (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (n : ℕ) :
    IsLocalIntegral w ((orbitPolynomial M s m Ω f P).coeff n) := by
  have : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  let : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  exact sec9_prod_coeff_mem (integralClosure Rw Ω).toSubring _
    (fun ε ↦ sec9_point_isLocalIntegral M s m Ω P _) n

section Sec9PrimitiveAction

open PowerSeries

/-- Every primitive point generates, by cancellation on the finite residue ring. -/
private theorem sec9_generates {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    ∃ a, IsScalarDivisionPoint M s m Ω a P Q := by
  obtain ⟨P₀, hgen, hfree⟩ := divisionPoints_freeRankOne M s m Ω
  obtain ⟨d, hd⟩ := hgen P
  obtain ⟨b, hb⟩ := hgen Q
  let I := v.asIdeal ^ (m : ℕ)
  let r := Ideal.Quotient.mk I
  have : Finite (𝓞 F ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero Ipm.2)
  have hinj : Function.Injective (fun x ↦ x * r d) := by
    intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective y
    have he : r (a * d) = r (a' * d) := by rw [map_mul, map_mul]; exact h
    obtain ⟨T, hT, -⟩ := existsUnique_isScalarDivisionPoint M s m Ω (a * d) P₀
    have hT' := (hfree _ (a' * d) T hT).mpr (Ideal.Quotient.eq.mp he)
    apply Ideal.Quotient.eq.mpr
    apply (scalarParameterValue_eq_iff M s m Ω X constantCoeff_X
      (by rw [coeff_one_X]; exact isUnit_one) hP a a').mp
    rw [sec9_param_eq M s m Ω X constantCoeff_X (by rw [coeff_one_X]; exact isUnit_one),
      sec9_scalar_comp M s m Ω hd, sec9_scalar_comp M s m Ω hd]
    exact Eq.trans (Eq.symm hT) hT'
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj (r b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : r b = r (a * d) := by rw [map_mul]; exact hx.symm
  have hQ := (hfree _ _ Q hb).mpr (Ideal.Quotient.eq.mp he)
  exact ⟨a, Eq.trans hQ (sec9_scalar_comp M s m Ω hd a).symm⟩

private theorem sec9_scalar_one (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (f : PowerSeries Rw) :
    scalarParameterValue M s m Ω f 1 P = parameterValue M s m Ω f P := by
  rw [scalarParameterValue, IntegralModel.completedScalar, M.action.act_one,
    TauCeti.FormalGroupHom.id_toPowerSeries, PowerSeries.map_X, X_subst]
  rfl

/-- An automorphism carrying the parameter to a scalar translate acts by the same
scalar on the whole division scheme. -/
private theorem sec9_acts_of_image (f : PowerSeries Rw) (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (σ : Ω ≃ₐ[Lw] Ω) (a : 𝓞 F)
    (h : σ (parameterValue M s m Ω f P) = scalarParameterValue M s m Ω f a P) :
    ActsAsScalar Ω (M.divisionIdeal s m) (M.completedScalar w) σ a := by
  obtain ⟨T, hT, -⟩ := existsUnique_isScalarDivisionPoint M s m Ω a P
  let S := σ.toAlgHom.comp P
  have hf : HasSubst f := .of_constantCoeff_zero' hf0
  have he : sec9_eval M s m Ω S f = sec9_eval M s m Ω T f := by
    rw [sec9_eval_subst M s m Ω P T hT]
    exact h
  have he' := sec9_eval_ext ((sec9_eval M s m Ω S).comp (substAlgHom hf))
    ((sec9_eval M s m Ω T).comp (substAlgHom hf))
    (by rw [AlgHom.comp_apply, substAlgHom_X]; exact sec9_eval_int M s m Ω S f)
    (by rw [AlgHom.comp_apply, AlgHom.comp_apply, substAlgHom_X]; exact he)
    (f.substInvOfIsUnit hf1)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coe_substAlgHom,
    subst_substInvOfIsUnit_left _ hf0 hf1] at he'
  intro Q
  obtain ⟨b, hb⟩ := sec9_generates M s m Ω hP Q
  have hh := sec9_eval_ext _ _ (sec9_eval_int M s m Ω S X) he' (M.completedScalar w b)
  rw [sec9_scalar_comp M s m Ω hT, mul_comm, ← sec9_scalar_comp M s m Ω hb] at hh
  exact (congrArg σ hb).trans hh

private theorem sec9_parameter_mem (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (f : PowerSeries Rw) :
    parameterValue M s m Ω f P ∈ localDivisionField M s m Ω := by
  let T := localDivisionField M s m Ω
  have := IsAlgClosure.isGalois Lw Ω
  suffices parameterValue M s m Ω f P ∈ IntermediateField.fixedField T.fixingSubgroup by
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ (divisionPointCoord M s m Ω P)
    (IntermediateField.subset_adjoin _ _ ⟨P, rfl⟩)
  exact (sec9_eval_ext _ (sec9_eval M s m Ω (σ.toAlgHom.comp P)) (sec9_eval_int M s m Ω P X)
    he.symm f).symm

end Sec9PrimitiveAction

section Sec9UnitOrbit

private theorem sec9_scalar_image (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (f : PowerSeries Rw)
    (σ : Ω ≃ₐ[Lw] Ω) (e : 𝓞 F)
    (he : ActsAsScalar Ω (M.divisionIdeal s m) (M.completedScalar w) σ e) (a : 𝓞 F) :
    σ (scalarParameterValue M s m Ω f a P) = scalarParameterValue M s m Ω f (a * e) P := by
  have hQ : IsScalarDivisionPoint M s m Ω e P (σ.toAlgHom.comp P) := he P
  have h := sec9_eval_subst M s m Ω P _ hQ (f.subst (M.completedScalar w a))
  rw [PowerSeries.subst_comp_subst_apply (sec9_hasSubst M a) (sec9_hasSubst M e)] at h
  have hm : M.completedScalar w (a * e) =
      (M.completedScalar w a).subst (M.completedScalar w e) := by
    simp only [IntegralModel.completedScalar, M.action.act_mul_toPowerSeries]
    exact PowerSeries.map_subst (M.action.act e).hasSubst _
  rw [← hm] at h
  exact h

/-- Multiplication by a global unit permutes the chosen residue representatives. -/
private theorem sec9_map_orbit (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (σ : Ω ≃ₐ[Lw] Ω) (e : (𝓞 F)ˣ)
    (he : ActsAsScalar Ω (M.divisionIdeal s m) (M.completedScalar w) σ e) :
    (orbitPolynomial M s m Ω f P).map σ.toRingEquiv.toRingHom = orbitPolynomial M s m Ω f P := by
  let r := Units.map (Ideal.Quotient.mk (Ipm).val).toMonoidHom
  let u : unitResidueImage Ipm := ⟨r e, ⟨e, rfl⟩⟩
  have : Finite (𝓞 F ⧸ (Ipm).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero Ipm.2)
  let : Fintype (unitResidueImage Ipm) := Fintype.ofFinite _
  rw [orbitPolynomial, Polynomial.map_prod]
  apply Fintype.prod_equiv (Equiv.mulRight u)
  intro ε
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  apply congrArg (fun x ↦ Polynomial.X - Polynomial.C x)
  refine (sec9_scalar_image M s m Ω P f σ e he _).trans ?_
  apply (scalarParameterValue_eq_iff M s m Ω f hf0 hf1 hP _ _).mpr
  have h : r (unitResidueImage.lift Ipm ε * e) =
      r (unitResidueImage.lift Ipm (ε * u)) := by
    rw [map_mul]
    dsimp only [r]
    rw [unitResidueImage.lift_spec, unitResidueImage.lift_spec]
    rfl
  exact Ideal.Quotient.eq.mp (congrArg Units.val h)

/-- If the polynomial is fixed, the parameter is sent to another root. -/
private theorem sec9_image_root (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (σ : Ω ≃ₐ[Lw] Ω)
    (h : (orbitPolynomial M s m Ω f P).map σ.toRingEquiv.toRingHom = orbitPolynomial M s m Ω f P) :
    ∃ e : (𝓞 F)ˣ, σ (parameterValue M s m Ω f P) = scalarParameterValue M s m Ω f e P := by
  have roots (z : Ω) : (orbitPolynomial M s m Ω f P).eval z = 0 ↔
      ∃ ε : unitResidueImage Ipm, z = scalarParameterValue M s m Ω f
        (unitResidueImage.lift Ipm ε) P := by
    simp only [orbitPolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  have ht := (roots (parameterValue M s m Ω f P)).mpr (by
    refine ⟨1, ?_⟩
    rw [← sec9_scalar_one M s m Ω P f, scalarParameterValue_eq_iff M s m Ω f hf0 hf1 hP]
    exact Ideal.Quotient.eq.mp (congrArg Units.val (unitResidueImage.lift_spec Ipm 1).symm))
  have he := Polynomial.eval_map_apply (p := orbitPolynomial M s m Ω f P)
    σ.toRingEquiv.toRingHom (parameterValue M s m Ω f P)
  rw [h, ht, map_zero] at he
  obtain ⟨ε, hε⟩ := (roots _).mp he
  exact ⟨unitResidueImage.lift Ipm ε, hε⟩

end Sec9UnitOrbit

/-- Paper: Complete Lemma III.2.7.3.2, p. 279, first sentence. For a primitive division point and an integral
local parameter, the coefficients of W_{t_m} generate M = T_m^{E_{𝔭^m}} over H_w. -/
theorem adjoin_orbitPolynomial_coeff (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw (Set.range (orbitPolynomial M s m Ω f P).coeff) =
      localOrbitField M s m Ω := by
  have := IsAlgClosure.isGalois Lw Ω
  let W := orbitPolynomial M s m Ω f P
  let B := IntermediateField.adjoin Lw (Set.range W.coeff)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n, rfl⟩
    apply (mem_unitOrbitField_iff Ω (M.divisionIdeal s m) (M.completedScalar w) _).mpr
    refine ⟨?_, fun σ e he ↦ ?_⟩
    · have : Finite (𝓞 F ⧸ (Ipm).val) := Ring.HasFiniteQuotients.finiteQuotient
        (nonZeroDivisors.ne_zero Ipm.2)
      let : Fintype (unitResidueImage Ipm) := Fintype.ofFinite _
      exact sec9_prod_coeff_mem (localDivisionField M s m Ω).toSubalgebra.toSubring _
        (fun _ ↦ sec9_parameter_mem M s m Ω P _) n
    · have h := congrArg (fun p : Polynomial Ω ↦ p.coeff n)
        (sec9_map_orbit M s m Ω f hf0 hf1 hP σ e he)
      rw [Polynomial.coeff_map] at h
      exact h
  · intro z hz
    suffices z ∈ IntermediateField.fixedField B.fixingSubgroup by
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    have hW : W.map σ.toRingEquiv.toRingHom = W := by
      ext n
      rw [Polynomial.coeff_map]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
        (IntermediateField.subset_adjoin Lw (Set.range W.coeff) ⟨n, rfl⟩)
    obtain ⟨e, he⟩ := sec9_image_root M s m Ω f hf0 hf1 hP σ hW
    exact ((mem_unitOrbitField_iff Ω (M.divisionIdeal s m) (M.completedScalar w) z).mp hz).2 σ e
      (sec9_acts_of_image M s m Ω f hf0 hf1 hP σ e he)

section Sec9PrimaryParameter

local notation "πw" => algebraMap (𝓞 H) Rw (c.pi v)
local notation "qv" => v.asIdeal.absNorm

/-- The completed coefficient map carries the powers of the Artin automorphism at v to those of
the local Frobenius. -/
private theorem un318_algebraMap_sigma_pow (n : ℕ) (a : 𝓞 H) :
    algebraMap (𝓞 H) Rw (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v ^ n)) a) =
      (s.tauInt ^ n) (algebraMap (𝓞 H) Rw a) := by
  have h1 (a : 𝓞 H) : algebraMap (𝓞 H) Rw
      (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) a) =
        s.tauInt (algebraMap (𝓞 H) Rw a) := by
    apply Subtype.ext
    rw [s.tauInt_coe]
    exact (s.tau_extends (a : H)).symm
  have hσ (n : ℕ) : g.sigma (primeIdeal v ^ n) = g.sigma (primeIdeal v) ^ n := by
    simp only [Ground.sigma, map_pow]
  rw [hσ]
  induction n generalizing a with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    have e : RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ (n + 1)) a =
        RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ n)
          (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) a) := by
      apply RingOfIntegers.ext
      rw [pow_succ]
      rfl
    rw [e, ih, h1, pow_succ, RingAut.mul_apply]

/-- The twisted iterates of the completed prime isogeny, starting from T. In positive degree
they are the completed prime-power isogenies. -/
private def un318_iterate : ℕ → PowerSeries Rw
  | 0 => PowerSeries.X
  | n + 1 => (M.idealHom (primeIdeal v ^ (n + 1))).toPowerSeries.map (algebraMap (𝓞 H) Rw)

private theorem un318_iterate_zero (n : ℕ) :
    PowerSeries.constantCoeff (un318_iterate M (v := v) (w := w) n) = 0 := by
  cases n with
  | zero => exact PowerSeries.constantCoeff_X
  | succ n =>
    rw [un318_iterate, PowerSeries.constantCoeff_map, (M.idealHom _).zero_constantCoeff, map_zero]

private theorem un318_iterate_one :
    un318_iterate M (v := v) (w := w) 1 =
      (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw) :=
  congrArg (fun I ↦ (M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) Rw))
    (pow_one (primeIdeal v))

private theorem un318_iterate_succ (n : ℕ) :
    un318_iterate M (v := v) (w := w) (n + 1) =
      ((un318_iterate M (v := v) (w := w) 1).map
        ((s.tauInt ^ n : Rw ≃+* Rw) : Rw →+* Rw)).subst (un318_iterate M (v := v) (w := w) n) := by
  cases n with
  | zero =>
    have he : ((s.tauInt ^ 0 : Rw ≃+* Rw) : Rw →+* Rw) = RingHom.id Rw := rfl
    rw [he, PowerSeries.map_id, un318_iterate, PowerSeries.X_subst]
    rfl
  | succ n =>
    let I := primeIdeal v ^ (n + 1)
    have h1 : (M.idealHom (primeIdeal v ^ (n + 1 + 1))).toPowerSeries =
        (M.idealHom (I * primeIdeal v)).toPowerSeries :=
      congrArg (fun J ↦ (M.idealHom J).toPowerSeries) (pow_succ (primeIdeal v) (n + 1))
    have h2 : PowerSeries.map (algebraMap (𝓞 H) Rw)
        (((M.idealHom (primeIdeal v)).toPowerSeries.map
          (RingOfIntegers.mapAlgEquiv (g.sigma I)).toRingHom).subst
            (M.idealHom I).toPowerSeries) = _ :=
      PowerSeries.map_subst (.of_constantCoeff_zero' (M.idealHom I).zero_constantCoeff) _
    rw [un318_iterate_one, un318_iterate, h1, M.idealHom_mul, h2]
    refine congrArg (fun P ↦ PowerSeries.subst (un318_iterate M (v := v) (w := w) (n + 1)) P) ?_
    refine PowerSeries.ext fun k ↦ ?_
    simp only [PowerSeries.coeff_map]
    exact un318_algebraMap_sigma_pow s (n + 1) _

include s in
/-- A rational integer in v vanishes in the residue field at w. -/
private theorem un318_residue_natCast {n : ℕ} (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    (n : IsLocalRing.ResidueField Rw) = 0 := by
  have hw : (n : 𝓞 H) ∈ w.asIdeal := by
    have := s.liesOver
    rw [← map_natCast (algebraMap (𝓞 F) (𝓞 H))]
    exact (Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mp hn
  rw [← map_natCast (IsLocalRing.residue Rw), ← map_natCast (algebraMap (𝓞 H) Rw)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (IsLocalRing.mem_maximalIdeal _).mpr
    (fun hu ↦ (w.isUnit_algebraMap_adicCompletionIntegers_iff _).mp hu hw)

/-- The twisted conjugacy of the completed prime isogeny to f(T) = π_v T + T^{q_v}: there is
u = T + ⋯ with u^τ(A(T)) = f(u(T)). -/
private theorem un318_exists_prime_conjugacy :
    ∃ u : PowerSeries Rw, PowerSeries.constantCoeff u = 0 ∧ PowerSeries.coeff 1 u = 1 ∧
      (u.map (s.tauInt : Rw →+* Rw)).subst (un318_iterate M (v := v) (w := w) 1) =
        PowerSeries.C πw * u + u ^ qv := by
  let r := IsLocalRing.residue Rw
  have hπ : Irreducible πw := primeGenerator_uniformizer c s.liesOver
  have hm := hπ.maximalIdeal_eq
  have : IsAdicComplete (Ideal.span {πw}) Rw := hm ▸ inferInstance
  have hA : PowerSeries.coeff 1 (un318_iterate M (v := v) (w := w) 1) = πw := by
    rw [un318_iterate_one, PowerSeries.coeff_map, M.primeHom_linear]
  have hτ : πw ∣ s.tauInt πw := by
    rw [← Ideal.mem_span_singleton, ← hm, IsLocalRing.mem_maximalIdeal]
    exact (hπ.map s.tauInt.toMulEquiv).not_isUnit
  refine un318_exists_conjugacy (s.tauInt : Rw →+* Rw) hτ (sec9_two_le_absNorm v)
    (un318_iterate_zero M 1) hA fun u n ↦ ?_
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨p, hp, f, hpprime, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  have hq : qv = p ^ (f : ℕ) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  have : Fact p.Prime := ⟨hpprime⟩
  have hv : (p : 𝓞 F) ∈ v.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, CharP.cast_eq_zero])
  have : CharP (IsLocalRing.ResidueField Rw) p :=
    (CharP.charP_iff_prime_eq_zero hpprime).mpr (un318_residue_natCast s hv)
  have hred : (un318_iterate M (v := v) (w := w) 1).map r = PowerSeries.X ^ p ^ (f : ℕ) := by
    rw [← hq]
    exact (M.divisionSeries_reduction s 1).trans (by rw [PNat.one_coe, pow_one])
  have hmap := un318_map_subst r (s.tauInt : Rw →+* Rw) (f := f)
    (fun x ↦ hq ▸ s.residue_pow x) (un318_iterate_zero M 1) hred u
  rw [← Ideal.mem_span_singleton, ← hm, ← IsLocalRing.residue_eq_zero_iff,
    ← PowerSeries.coeff_map, un318_defect, map_sub, hmap, map_add, map_mul, map_pow,
    PowerSeries.map_C,
    (IsLocalRing.residue_eq_zero_iff πw).mpr (hm ▸ Ideal.mem_span_singleton_self _),
    map_zero, zero_mul, zero_add, hq, sub_self, map_zero]

end Sec9PrimaryParameter

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279, with Appendix A, Lemma A.3, p. 45 (the integral parameter
comparison; the polynomials P_n are (A.1.1)). In an integral change of parameter u with unit
derivative to the relative Lubin–Tate parameter T = u(X) of f(T) = π_v T + T^{q_v}, the
division ideal of the integral model at every level 𝔭^n is generated by P_n(u(X)). -/
theorem exists_primaryParameter :
    ∃ u : PowerSeries Rw, PowerSeries.constantCoeff u = 0 ∧ IsUnit (PowerSeries.coeff 1 u) ∧
      ∀ n : ℕ+, M.divisionIdeal s n = Ideal.span {(primaryDivisionPoly
        (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt v.asIdeal.absNorm n : PowerSeries Rw).subst u} := by
  obtain ⟨u, hu, hu', h⟩ := un318_exists_prime_conjugacy M s
  refine ⟨u, hu, hu' ▸ isUnit_one, fun n ↦ ?_⟩
  have hB : un318_iterate M (v := v) (w := w) n = M.divisionSeries s n := by
    obtain ⟨n, hn⟩ := n
    cases n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ n => rfl
  rw [un318_primary_subst s.tauInt _ (un318_iterate_zero M 1) hu h rfl (un318_iterate_zero M)
    (un318_iterate_succ M s) n,
    un318_span_subst (by rw [PowerSeries.constantCoeff_map, hu, map_zero])
    (by rw [PowerSeries.coeff_map, hu', map_one]) (un318_iterate_zero M n), hB]
  rfl

section Sec9PrimaryRoots

local notation "πw" => algebraMap (𝓞 H) Rw (c.pi v)
local notation "qv" => v.asIdeal.absNorm

/-- At a primitive point the ideal of a lower level cannot vanish. -/
private theorem sec9_lower_level {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (n : ℕ+) (hn : (n : ℕ) + 1 = m)
    (h : ∀ t ∈ M.divisionIdeal s n, sec9_eval M s m Ω P t = 0) : False := by
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_lt (Ideal.pow_succ_lt_pow v.ne_bot (n : ℕ))
  rw [hn] at ha'
  apply ha' ∘ hP a
  let O := v.adicCompletionIntegers F
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply h (M.completedScalar w a)
  rw [hspan π hπ, Ideal.mem_span_singleton, IntegralModel.completedScalar, ← hρ]
  apply ρ.act_dvd_act_of_dvd
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq,
    v.mem_maximalIdeal_pow_iff]
  exact (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := F)).mp ha

/-- A change of parameter with unit derivative preserves nonvanishing. -/
private theorem sec9_parameter_ne_zero (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) : parameterValue M s m Ω f P ≠ 0 := by
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.mpr hf0
  have hr' : IsUnit r := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rwa [hr, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at hf1
  have hx : sec9_eval M s m Ω P PowerSeries.X ≠ 0 :=
    (exists_isPrimitiveDivisionPoint M s m Ω).2 P hP
  have hh : sec9_eval M s m Ω P f ≠ 0 := by
    rw [hr, map_mul]
    exact mul_ne_zero hx (hr'.map _).ne_zero
  exact hh

private theorem sec9_primary_root (u : PowerSeries Rw) (hu : PowerSeries.constantCoeff u = 0)
    (hu' : IsUnit (PowerSeries.coeff 1 u))
    (hi : ∀ n : ℕ+, M.divisionIdeal s n = Ideal.span
      {(primaryDivisionPoly πw s.tauInt qv n : PowerSeries Rw).subst u})
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    Polynomial.aeval (parameterValue M s m Ω u P)
      (primitiveDivisionPoly πw s.tauInt qv ((m : ℕ) - 1)) = 0 := by
  let p := sec9_eval M s m Ω P
  let t := parameterValue M s m Ω u P
  let A := primaryDivisionPoly πw s.tauInt qv
  have h (n : ℕ+) : M.divisionIdeal s n = Ideal.span {Polynomial.aeval u (A n)} := by
    rw [hi, PowerSeries.subst_coe (.of_constantCoeff_zero' hu)]
  have ht (n : ℕ) : Polynomial.aeval t (A n) = p (Polynomial.aeval u (A n)) :=
    Polynomial.aeval_algHom_apply p u _
  have hm : Polynomial.aeval t (A m) = 0 := by
    rw [ht]
    have hz : Ideal.Quotient.mk (M.divisionIdeal s m) (Polynomial.aeval u (A m)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [h]; exact Ideal.mem_span_singleton_self _)
    exact (congrArg (fun d ↦ P (1 ⊗ₜ[Rw] d)) hz).trans
      (by rw [TensorProduct.tmul_zero, map_zero])
  have hs := Nat.sub_add_cancel m.pos
  have hq := sec9_two_le_absNorm v
  have he := primaryDivisionPoly_succ_eq_mul πw s.tauInt (q := qv) (by omega) ((m : ℕ) - 1)
  rw [hs] at he
  dsimp only [A] at hm
  rw [he, map_mul] at hm
  refine (mul_eq_zero.mp hm).resolve_left ?_
  intro h0
  by_cases hn : (m : ℕ) - 1 = 0
  · rw [hn, primaryDivisionPoly_zero, Polynomial.aeval_X] at h0
    exact sec9_parameter_ne_zero M s m Ω u hu hu' hP h0
  let n : ℕ+ := ⟨(m : ℕ) - 1, Nat.pos_of_ne_zero hn⟩
  apply sec9_lower_level M s m Ω hP n hs
  intro x hx
  rw [h, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  have hz : p (Polynomial.aeval u (A n)) = 0 := (ht n).symm.trans h0
  rw [map_mul, hz, zero_mul]

end Sec9PrimaryRoots

section Sec9NormCriterion

/-- In a finite free algebra the norm reflects units, by Cayley–Hamilton. -/
private theorem sec9_unit_of_norm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] {x : S}
    (h : IsUnit (Algebra.norm R x)) : IsUnit x := by
  classical
  let b := Module.Free.chooseBasis R S
  have hx : ((Algebra.leftMulMatrix b x).charpoly.map (algebraMap R S)).IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Algebra.aeval_charpoly_leftMulMatrix]
  apply isUnit_of_dvd_unit hx.dvd_coeff_zero
  rw [Polynomial.coeff_map]
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff] at h
  exact (isUnit_of_mul_isUnit_right h).map _

/-- An integral element whose field norm is a uniformizer generates the maximal ideal
of the integral closure in a finite extension of a complete discretely valued field. -/
private theorem sec9_norm_prime {R K E : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Module.IsTorsionFree R E] {x : E} (hi : IsIntegral R x) {π : R} (hπ : Irreducible π)
    (hn : Algebra.norm K x = algebraMap R K π) :
    x ≠ 0 ∧ ¬ IsIntegral R x⁻¹ ∧ ∀ y : E, IsIntegral R y →
      (∀ t : E, t * y = 1 → ¬ IsIntegral R t) → IsIntegral R (y * x⁻¹) := by
  let S := integralClosure R E
  have := IsIntegralClosure.finite R K E S
  have := IsIntegralClosure.module_free R K E S
  have := IsIntegralClosure.isLocalization R K E S
  have hDed := IsIntegralClosure.isDedekindDomain R K E S
  have := TauCeti.IsIntegralClosure.isLocalRing R E S
  have hnf : ¬ IsField S := fun h ↦ IsDiscreteValuationRing.not_isField R
    (isField_of_isIntegral_of_isField (algebraMap_injective_of_field_isFractionRing R S K E) h)
  have : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hnf).out 1 3).mpr hDed
  let a : S := ⟨x, hi⟩
  have ha : Algebra.norm R a = π :=
    (Algebra.norm_eq_iff R (Sₘ := E) (Rₘ := K) le_rfl).mpr hn
  have hir : Irreducible a := by
    have h : Irreducible (Algebra.norm R a) := ha.symm ▸ hπ
    refine ⟨fun hu ↦ h.not_isUnit (hu.map _), fun b c hbc ↦ ?_⟩
    exact (h.isUnit_or_isUnit ((congrArg (Algebra.norm R) hbc).trans
      (map_mul _ b c))).imp sec9_unit_of_norm sec9_unit_of_norm
  have hx : x ≠ 0 := fun he ↦ hir.ne_zero (Subtype.ext he)
  refine ⟨hx, fun h ↦ hir.not_isUnit (IsUnit.of_mul_eq_one (⟨x⁻¹, h⟩ : S)
    (Subtype.ext (mul_inv_cancel₀ hx))), ?_⟩
  intro y hy hy'
  let b : S := ⟨y, hy⟩
  have hb : b ∈ IsLocalRing.maximalIdeal S := by
    apply (IsLocalRing.mem_maximalIdeal _).mpr
    rintro ⟨u, hu⟩
    have h1 : (↑u⁻¹ : S) * b = 1 := by rw [← hu]; exact u.inv_mul
    exact hy' _ (congrArg Subtype.val h1) (↑u⁻¹ : S).property
  rw [hir.maximalIdeal_eq, Ideal.mem_span_singleton] at hb
  obtain ⟨d, hd⟩ := hb
  have hd' : y = x * (d : E) := congrArg Subtype.val hd
  rw [hd', mul_comm x, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  exact d.property

private theorem sec9_uniformizer_of_norm (K : IntermediateField Lw Ω) [FiniteDimensional Lw K]
    {x : K} (hi : IsIntegral Rw x) {π : Rw} (hπ : Irreducible π)
    (hn : Algebra.norm Lw x = algebraMap Rw Lw π) : IsLocalUniformizerIn w K (x : Ω) := by
  have := Module.IsTorsionFree.trans_faithfulSMul Rw Lw K
  obtain ⟨hx, hni, hdiv⟩ := sec9_norm_prime hi hπ hn
  have hx' : (x : Ω) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  refine ⟨x.property, hx', ⟨IntermediateField.coe_isIntegral_iff.mpr hi, ?_⟩, ?_⟩
  · intro t ht hti
    rw [eq_inv_of_mul_eq_one_left ht] at hti
    exact hni ((IntermediateField.coe_isIntegral_iff (R := Rw) (x := x⁻¹)).mp hti)
  · rintro y hy ⟨hyi, hyn⟩
    let b : K := ⟨y, hy⟩
    apply (IntermediateField.coe_isIntegral_iff (R := Rw) (x := b * x⁻¹)).mpr
    exact hdiv b ((IntermediateField.coe_isIntegral_iff (R := Rw) (x := b)).mp hyi) fun t ht hit ↦
      hyn _ (congrArg Subtype.val ht) (IntermediateField.coe_isIntegral_iff.mpr hit)

end Sec9NormCriterion

section Sec9ParameterField

open PowerSeries

local notation "πw" => algebraMap (𝓞 H) Rw (c.pi v)
local notation "qv" => v.asIdeal.absNorm
local notation "T" => localDivisionField M s m Ω

private theorem sec9_parameter_adjoin (f : PowerSeries Rw) (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw {parameterValue M s m Ω f P} = T := by
  have := IsAlgClosure.isGalois Lw Ω
  refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
    (sec9_parameter_mem M s m Ω P f)) ?_
  let B := IntermediateField.adjoin Lw {parameterValue M s m Ω f P}
  suffices T ≤ IntermediateField.fixedField B.fixingSubgroup by
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨Q, rfl⟩
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  have h := sec9_acts_of_image M s m Ω f hf0 hf1 hP σ 1 (by
    rw [sec9_scalar_one]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (IntermediateField.mem_adjoin_simple_self _ _)) Q
  rw [IntegralModel.completedScalar, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
    PowerSeries.map_X] at h
  exact h

private theorem sec9_primary_minpoly (u : PowerSeries Rw) (hu : constantCoeff u = 0)
    (hu' : IsUnit (coeff 1 u))
    (hi : ∀ n : ℕ+, M.divisionIdeal s n = Ideal.span
      {(primaryDivisionPoly πw s.tauInt qv n : PowerSeries Rw).subst u})
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    minpoly Lw (parameterValue M s m Ω u P) =
      (primitiveDivisionPoly πw s.tauInt qv ((m : ℕ) - 1)).map (algebraMap Rw Lw) := by
  have hq := sec9_two_le_absNorm v
  have hd : Irreducible πw := primeGenerator_uniformizer c s.liesOver
  have hirr (j : ℕ) : Irreducible ((s.tauInt ^ j) πw) := hd.map (s.tauInt ^ j).toMulEquiv
  obtain ⟨hm, hdeg⟩ := sec9_primitive_monic πw s.tauInt hq ((m : ℕ) - 1)
  have he := sec9_primitive_isEisensteinAt πw s.tauInt hq (IsLocalRing.maximalIdeal Rw)
    (Ideal.IsPrime.ne_top inferInstance)
    (fun j ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hirr j).not_isUnit) ((m : ℕ) - 1)
    (sec9_irreducible_notMem_sq (hirr _))
  refine (minpoly.eq_of_irreducible_of_monic
    (hm.irreducible_iff_irreducible_map_fraction_map.mp
      (he.irreducible inferInstance hm.isPrimitive ?_)) ?_ (hm.map _)).symm
  · rw [hdeg]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  · rw [Polynomial.aeval_map_algebraMap]
    exact sec9_primary_root M s m Ω u hu hu' hi hP

private theorem sec9_simple_norm {K E R : Type*} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra R K] (B : IntermediateField K E) (x : B)
    (hx : IsIntegral K (x : E)) (hgen : IntermediateField.adjoin K {(x : E)} = B)
    {p : Polynomial R} (hp : minpoly K (x : E) = p.map (algebraMap R K))
    (h0 : Irreducible (p.coeff 0)) :
    ∃ a : R, Irreducible a ∧ Algebra.norm K x = algebraMap R K a := by
  generalize h : (x : E) = y at hx hgen hp
  subst B
  have he : x = IntermediateField.AdjoinSimple.gen K y := Subtype.ext h
  let b := IntermediateField.adjoin.powerBasis hx
  refine ⟨(-1) ^ b.dim * p.coeff 0,
    irreducible_mul_iff.mpr (.inr ⟨h0, (isUnit_one.neg).pow _⟩), ?_⟩
  rw [he, ← IntermediateField.adjoin.powerBasis_gen hx,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.minpoly_gen, hp, Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one]

private theorem sec9_series_unit {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf0 : constantCoeff f = 0) (hf1 : IsUnit (coeff 1 f)) :
    ∃ a : (PowerSeries R)ˣ, f = X * (a : PowerSeries R) := by
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr hf0
  have hu : IsUnit r := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rwa [hr, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at hf1
  exact ⟨hu.unit, hr⟩

/-- Changing an integral parameter multiplies its norm by a unit of the base. -/
private theorem sec9_norm_unit {R K E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] {x y : E} (hx : IsIntegral R x) (hy : IsIntegral R y)
    (h : x * y = 1) : ∃ a : R, IsUnit a ∧ Algebra.norm K x = algebraMap R K a := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm K hx)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm K hy)
  refine ⟨a, IsUnit.of_mul_eq_one b (IsFractionRing.injective R K ?_), ha.symm⟩
  rw [map_mul, ha, hb, ← map_mul, h, map_one, map_one]

end Sec9ParameterField

section Sec9ParameterNorm

local notation "T" => localDivisionField M s m Ω

private theorem sec9_parameter_norm (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    ∃ π : Rw, Irreducible π ∧ Algebra.norm Lw
      (⟨parameterValue M s m Ω f P, sec9_parameter_mem M s m Ω P f⟩ : T) =
        algebraMap Rw Lw π := by
  obtain ⟨u, hu, hu', hi⟩ := exists_primaryParameter M s
  let p : PowerSeries Rw →+* T := (sec9_eval M s m Ω P).toRingHom.codRestrict
    (T).toSubalgebra.toSubring
    (sec9_parameter_mem M s m Ω P)
  have hint (g : PowerSeries Rw) : IsIntegral Rw (p g) :=
    IntermediateField.coe_isIntegral_iff.mp (sec9_eval_int M s m Ω P g)
  have hp := sec9_primary_minpoly M s m Ω u hu hu' hi hP
  have h0 : Irreducible ((primitiveDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt
      v.asIdeal.absNorm ((m : ℕ) - 1)).coeff 0) := by
    have hq := sec9_two_le_absNorm v
    rw [Polynomial.coeff_zero_eq_eval_zero, primitiveDivisionPoly, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_pow, sec9_primary_eval_zero _ _ (by omega),
      zero_pow (by omega), add_zero]
    exact (primeGenerator_uniformizer c s.liesOver).map (s.tauInt ^ ((m : ℕ) - 1)).toMulEquiv
  obtain ⟨π, hπ, hn⟩ := sec9_simple_norm T (p u) (Algebra.IsIntegral.isIntegral _)
    (sec9_parameter_adjoin M s m Ω u hu hu' hP) hp h0
  obtain ⟨a, ha⟩ := sec9_series_unit hf0 hf1
  obtain ⟨b, hb⟩ := sec9_series_unit hu hu'
  let d := b⁻¹ * a
  have hfu : f = u * (d : PowerSeries Rw) := by
    rw [ha, hb, mul_assoc, ← Units.val_mul]
    dsimp only [d]
    rw [mul_inv_cancel_left]
  obtain ⟨r, hr, he⟩ := sec9_norm_unit (K := Lw) (hint d) (hint (↑d⁻¹ : PowerSeries Rw))
    (by rw [← map_mul, d.mul_inv, map_one])
  refine ⟨π * r, irreducible_mul_iff.mpr (.inl ⟨hπ, hr⟩), ?_⟩
  have hh : Algebra.norm Lw (p f) = algebraMap Rw Lw (π * r) := by
    rw [hfu, map_mul, map_mul, hn, he, map_mul]
  exact hh

end Sec9ParameterNorm

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. The value t_m of an integral local parameter at a
primitive division point lies in T_m and is a uniformizer of T_m = H_w(t_m) (the same holds
after an integral change of parameter with unit derivative). -/
theorem parameterValue_isLocalUniformizerIn (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw {parameterValue M s m Ω f P} = localDivisionField M s m Ω ∧
      IsLocalUniformizerIn w (localDivisionField M s m Ω) (parameterValue M s m Ω f P) := by
  have he := sec9_parameter_adjoin M s m Ω f hf0 hf1 hP
  have : FiniteDimensional Lw (localDivisionField M s m Ω) := by
    rw [← he]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨π, hπ, hn⟩ := sec9_parameter_norm M s m Ω f hf0 hf1 hP
  exact ⟨he, sec9_uniformizer_of_norm Ω _ (IntermediateField.coe_isIntegral_iff.mp
    (sec9_eval_int M s m Ω P f)) hπ hn⟩

section Sec9OrbitEmbeddings

/-- Compute the relative norm by indexing embeddings by their distinct images of
a generator. Each embedding lifts to an automorphism of the algebraic closure. -/
private theorem sec9_norm_product {K E ι : Type*} [Field K] [CharZero K] [Field E]
    [Algebra K E] [IsAlgClosure K E] [Fintype ι] {B C : IntermediateField K E} (hBC : B ≤ C)
    (x : IntermediateField.extendScalars hBC) (hx : IntermediateField.adjoin K {(x : E)} = C)
    (r : ι → E) (hr : Function.Injective r)
    (ha : ∀ i, ∃ σ : E ≃ₐ[K] E, (∀ z ∈ B, σ z = z) ∧ σ x = r i)
    (hb : ∀ σ : E ≃ₐ[K] E, (∀ z ∈ B, σ z = z) → ∃ i, σ x = r i) :
    ((Algebra.norm B x : B) : E) = ∏ i, r i := by
  let D' := IntermediateField.extendScalars hBC
  have hgen : D' = IntermediateField.adjoin B {(x : E)} := by
    apply le_antisymm
    · rw [IntermediateField.extendScalars_le_iff]
      apply hx.ge.trans
      rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.mem_adjoin_simple_self _ _
    · exact IntermediateField.adjoin_simple_le_iff.mpr x.property
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have := Algebra.IsAlgebraic.tower_top (K := K) (L := B) (A := E)
  have : FiniteDimensional B D' := by
    rw [hgen]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  choose σ hσ hσx using ha
  let e (i : ι) : D' →ₐ[B] E :=
    { (σ i).toRingEquiv.toRingHom.comp (algebraMap D' E) with
      commutes' := fun b ↦ hσ i b b.property }
  have hei (i : ι) : e i x = r i := hσx i
  have hinj : Function.Injective e := by
    intro i j hij
    exact hr (by rw [← hei, ← hei, hij])
  have hsur : Function.Surjective e := by
    intro φ
    let τ := φ.liftNormal E
    let a := (AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ)).restrictScalars K
    obtain ⟨i, hi⟩ := hb a (fun z hz ↦ τ.commutes ⟨z, hz⟩)
    refine ⟨i, IntermediateField.algHom_ext_of_eq_adjoin B hgen ?_⟩
    rintro _ rfl
    exact (hei i).trans (hi.symm.trans (φ.liftNormal_commutes E x))
  exact (Algebra.norm_eq_prod_embeddings B E x).trans
    (Fintype.prod_bijective e ⟨hinj, hsur⟩ r (fun φ ↦ φ x) fun i ↦ (hei i).symm).symm

/-- A unit sends a primitive point to a primitive point, so both primary values
have the same Eisenstein minimal polynomial. -/
private theorem sec9_unit_automorphism {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (e : (𝓞 F)ˣ) :
    ∃ σ : Ω ≃ₐ[Lw] Ω, ActsAsScalar Ω (M.divisionIdeal s m) (M.completedScalar w) σ e := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_isScalarDivisionPoint M s m Ω e P
  have hQ' : IsPrimitiveDivisionPoint M s m Ω Q := by
    intro a ha
    have he := hP (a * e) ((sec9_scalar_comp M s m Ω hQ a).symm.trans ha)
    have h := Ideal.mul_mem_right (↑e⁻¹ : 𝓞 F) _ he
    rwa [mul_assoc, e.mul_inv, mul_one] at h
  obtain ⟨u, hu, hu', hi⟩ := exists_primaryParameter M s
  have hc : IsConjRoot Lw (parameterValue M s m Ω u Q) (parameterValue M s m Ω u P) :=
    (sec9_primary_minpoly M s m Ω u hu hu' hi hQ').trans
      (sec9_primary_minpoly M s m Ω u hu hu' hi hP).symm
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp hc
  exact ⟨σ, sec9_acts_of_image M s m Ω u hu hu' hP σ e
    (hσ.trans (sec9_eval_subst M s m Ω P Q hQ u))⟩

private theorem sec9_orbit_images (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    let r := fun ε : unitResidueImage Ipm ↦
      scalarParameterValue M s m Ω f (unitResidueImage.lift Ipm ε) P
    Function.Injective r ∧
    (∀ i, ∃ σ : Ω ≃ₐ[Lw] Ω, (∀ z ∈ localOrbitField M s m Ω, σ z = z) ∧
      σ (parameterValue M s m Ω f P) = r i) ∧
    (∀ σ : Ω ≃ₐ[Lw] Ω, (∀ z ∈ localOrbitField M s m Ω, σ z = z) →
      ∃ i, σ (parameterValue M s m Ω f P) = r i) := by
  intro r
  have hres (a b : 𝓞 F) : scalarParameterValue M s m Ω f a P =
      scalarParameterValue M s m Ω f b P ↔
      Ideal.Quotient.mk (Ipm).val a = Ideal.Quotient.mk (Ipm).val b :=
    (scalarParameterValue_eq_iff M s m Ω f hf0 hf1 hP a b).trans Ideal.Quotient.eq.symm
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply Subtype.ext
    rw [← unitResidueImage.lift_spec Ipm i, ← unitResidueImage.lift_spec Ipm j]
    exact Units.ext ((hres (unitResidueImage.lift Ipm i) (unitResidueImage.lift Ipm j)).mp hij)
  · intro ε
    let e := unitResidueImage.lift Ipm ε
    obtain ⟨σ, hσ⟩ := sec9_unit_automorphism M s m Ω hP e
    refine ⟨σ, fun z hz ↦ ((mem_unitOrbitField_iff Ω (M.divisionIdeal s m)
      (M.completedScalar w) z).mp hz).2 σ e hσ, ?_⟩
    have h := sec9_scalar_image M s m Ω P f σ e hσ 1
    rw [sec9_scalar_one, one_mul] at h
    exact h
  · intro σ hσ
    have hW : (orbitPolynomial M s m Ω f P).map σ.toRingEquiv.toRingHom =
        orbitPolynomial M s m Ω f P := by
      ext n
      rw [Polynomial.coeff_map]
      apply hσ
      rw [← adjoin_orbitPolynomial_coeff M s m Ω f hf0 hf1 hP]
      exact IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩
    obtain ⟨e, he⟩ := sec9_image_root M s m Ω f hf0 hf1 hP σ hW
    let ε : unitResidueImage Ipm := ⟨Units.map (Ideal.Quotient.mk (Ipm).val).toMonoidHom e, ⟨e, rfl⟩⟩
    exact ⟨ε, he.trans ((hres e (unitResidueImage.lift Ipm ε)).mpr (congrArg Units.val
      (unitResidueImage.lift_spec Ipm ε).symm))⟩

end Sec9OrbitEmbeddings

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.3), p. 279. t_m lies in T_m (viewed over M) and
b_m = ∏_{e ∈ E_{𝔭^m}} [e](t_m) = N_{T_m/M}(t_m). The membership is part of the conclusion (it
also follows from `parameterValue_isLocalUniformizerIn`), so no extra hypothesis is taken. -/
theorem orbitProduct_eq_norm (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    ∃ ht : parameterValue M s m Ω f P ∈ IntermediateField.extendScalars
        (localOrbitField_le_localDivisionField M s m Ω),
      ((Algebra.norm (localOrbitField M s m Ω) (⟨_, ht⟩ : IntermediateField.extendScalars
        (localOrbitField_le_localDivisionField M s m Ω)) : localOrbitField M s m Ω) : Ω) =
        orbitProduct M s m Ω f P := by
  have : Finite (𝓞 F ⧸ (Ipm).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero Ipm.2)
  let : Fintype (unitResidueImage Ipm) := Fintype.ofFinite _
  let r (ε : unitResidueImage Ipm) :=
    scalarParameterValue M s m Ω f (unitResidueImage.lift Ipm ε) P
  obtain ⟨hr, ha, hb⟩ := sec9_orbit_images M s m Ω f hf0 hf1 hP
  have ht := sec9_parameter_mem M s m Ω P f
  exact ⟨ht, sec9_norm_product (localOrbitField_le_localDivisionField M s m Ω)
    ⟨parameterValue M s m Ω f P, ht⟩ (sec9_parameter_adjoin M s m Ω f hf0 hf1 hP)
    r hr ha hb⟩

section Sec9NormTower

private theorem sec9_norm_trans {K E : Type*} [Field K] [Field E] [Algebra K E]
    {B C : IntermediateField K E} (h : B ≤ C) (x : IntermediateField.extendScalars h) :
    Algebra.norm K (Algebra.norm B x) = Algebra.norm K (⟨x, x.property⟩ : C) := by
  let : Algebra B C := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.norm_norm (S := B) (a := (⟨x, x.property⟩ : C))

/-- By transitivity, the norm down to the original base is still a uniformizer. -/
private theorem sec9_product_norm (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    FiniteDimensional Lw (localOrbitField M s m Ω) ∧
    ∃ x : localOrbitField M s m Ω, (x : Ω) = orbitProduct M s m Ω f P ∧ IsIntegral Rw x ∧
      ∃ π : Rw, Irreducible π ∧ Algebra.norm Lw x = algebraMap Rw Lw π := by
  have h := localOrbitField_le_localDivisionField M s m Ω
  have : FiniteDimensional Lw (localDivisionField M s m Ω) := by
    rw [← sec9_parameter_adjoin M s m Ω f hf0 hf1 hP]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨ht, he⟩ := orbitProduct_eq_norm M s m Ω f hf0 hf1 hP
  let t : IntermediateField.extendScalars h := ⟨parameterValue M s m Ω f P, ht⟩
  refine ⟨FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective, Algebra.norm (localOrbitField M s m Ω) t,
    he, ?_, ?_⟩
  · apply IntermediateField.coe_isIntegral_iff.mp
    rw [he]
    have : Finite (𝓞 F ⧸ (Ipm).val) := Ring.HasFiniteQuotients.finiteQuotient
      (nonZeroDivisors.ne_zero Ipm.2)
    let : Fintype (unitResidueImage Ipm) := Fintype.ofFinite _
    exact IsIntegral.prod _ fun _ _ ↦ sec9_eval_int M s m Ω P _
  · rw [sec9_norm_trans h]
    exact sec9_parameter_norm M s m Ω f hf0 hf1 hP

end Sec9NormTower

/-- Paper: Complete Lemma III.2.7.3.2, p. 279, and (III.2.7.3.3), p. 34. The orbit product b_m is a uniformizer of M
(v_M(b_m) = 1). -/
theorem orbitProduct_isLocalUniformizerIn (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IsLocalUniformizerIn w (localOrbitField M s m Ω) (orbitProduct M s m Ω f P) := by
  obtain ⟨hfin, x, hx, hi, π, hπ, hn⟩ := sec9_product_norm M s m Ω f hf0 hf1 hP
  rw [← hx]
  exact sec9_uniformizer_of_norm Ω _ hi hπ hn

section Sec9ConstantField

/-- If the norm is irreducible, the relative degree over the field generated by
the element is one. Otherwise the norm would be a proper power in the base DVR. -/
private theorem sec9_adjoin_of_norm {R K E : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    (B : IntermediateField K E) [FiniteDimensional K B]
    (x : B) (hi : IsIntegral R x) {π : R} (hπ : Irreducible π)
    (hn : Algebra.norm K x = algebraMap R K π) :
    IntermediateField.adjoin K {(x : E)} = B := by
  let A := IntermediateField.adjoin K {x}
  have hgen : IsIntegral R (IntermediateField.AdjoinSimple.gen K x) :=
    IntermediateField.coe_isIntegral_iff.mp hi
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm K hgen)
  have he : a ^ Module.finrank A B = π := by
    apply IsFractionRing.injective R K
    rw [map_pow, ha, ← hn, Algebra.norm_eq_norm_adjoin K x]
  have hdeg : Module.finrank A B = 1 :=
    Classical.byContradiction fun h ↦ not_irreducible_pow h (he.symm ▸ hπ)
  apply IntermediateField.eq_of_le_of_finrank_le
    (IntermediateField.adjoin_simple_le_iff.mpr x.property)
  have hxi : IsIntegral K x := hi.tower_top
  have hxe : IsIntegral K (x : E) := IntermediateField.coe_isIntegral_iff.mpr hxi
  have hm : minpoly K (x : E) = minpoly K x :=
    minpoly.algebraMap_eq (algebraMap B E).injective x
  rw [← Module.finrank_mul_finrank K A B, hdeg, mul_one, IntermediateField.adjoin.finrank hxe, hm]
  exact (IntermediateField.adjoin.finrank hxi).le

end Sec9ConstantField

/-- Paper: Complete Lemma III.2.7.3.2, p. 279, second sentence. The single coefficient W_{t_m}(0) already
generates M over H_w. -/
theorem adjoin_orbitPolynomial_coeff_zero (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw {(orbitPolynomial M s m Ω f P).coeff 0} =
      localOrbitField M s m Ω := by
  obtain ⟨hfin, x, hx, hi, π, hπ, hn⟩ := sec9_product_norm M s m Ω f hf0 hf1 hP
  rw [orbitPolynomial_coeff_zero, ← sec9_adjoin_sign_mul, ← hx]
  exact sec9_adjoin_of_norm _ x hi hπ hn

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. M = H_w(b_m): the orbit product generates M over H_w. -/
theorem adjoin_orbitProduct (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw {orbitProduct M s m Ω f P} = localOrbitField M s m Ω := by
  rw [← adjoin_orbitPolynomial_coeff_zero M s m Ω f hf0 hf1 hP, orbitPolynomial_coeff_zero]
  exact sec9_adjoin_sign_mul _ _

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. M/H_w is totally ramified: every element of M integral
over 𝒪_{H_w} is congruent modulo the maximal ideal to an element of 𝒪_{H_w}. -/
theorem localOrbitField_totallyRamified (y : Ω) (hy : y ∈ localOrbitField M s m Ω)
    (hint : IsLocalIntegral w y) :
    ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw)) := by
  obtain ⟨ι, hι⟩ := exists_isCompatibleCompletion s
  let : Algebra (v.adicCompletion F) Lw := ι.toAlgebra
  let : Algebra (v.adicCompletion F) Ω := ((algebraMap Lw Ω).comp ι).toAlgebra
  have : IsScalarTower (v.adicCompletion F) Lw Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact localDivisionField_totallyRamified M s m Ω hι y
    (localOrbitField_le_localDivisionField M s m Ω hy) hint

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. In the relative Lubin–Tate parameter the
quotient σ_v^{m-1}(π_v) + P_{m-1}^{q_v-1} is monic and Eisenstein at w, for π_v the coherent
principalizer, τ the Frobenius of 𝒪_{H_w} and q_v = #(A/𝔭_v). -/
theorem primitiveDivisionPoly_isEisensteinAt :
    (primitiveDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt v.asIdeal.absNorm
        ((m : ℕ) - 1)).Monic ∧
      (primitiveDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt v.asIdeal.absNorm
        ((m : ℕ) - 1)).IsEisensteinAt (IsLocalRing.maximalIdeal Rw) := by
  have hq := sec9_two_le_absNorm v
  have hd : Irreducible (algebraMap (𝓞 H) Rw (c.pi v)) := primeGenerator_uniformizer c s.liesOver
  have hirr (j : ℕ) : Irreducible ((s.tauInt ^ j) (algebraMap (𝓞 H) Rw (c.pi v))) :=
    hd.map (s.tauInt ^ j).toMulEquiv
  exact ⟨(sec9_primitive_monic _ _ hq _).1,
    sec9_primitive_isEisensteinAt _ _ hq _ (Ideal.IsPrime.ne_top inferInstance)
      (fun j ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hirr j).not_isUnit) _
      (sec9_irreducible_notMem_sq (hirr _))⟩

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. The roots of the quotient (III.2.7.3.2) have exact level m: at a
root of P_{m-1} the quotient takes the nonzero value σ_v^{m-1}(π_v). -/
theorem primitiveDivisionPoly_eval_of_root (y : Ω)
    (hy : Polynomial.aeval y (primaryDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt
      v.asIdeal.absNorm ((m : ℕ) - 1)) = 0) :
    Polynomial.aeval y (primitiveDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt
      v.asIdeal.absNorm ((m : ℕ) - 1)) ≠ 0 := by
  have hq := sec9_two_le_absNorm v
  have hd : Irreducible (algebraMap (𝓞 H) Rw (c.pi v)) := primeGenerator_uniformizer c s.liesOver
  have hirr : Irreducible ((s.tauInt ^ ((m : ℕ) - 1)) (algebraMap (𝓞 H) Rw (c.pi v))) :=
    hd.map (s.tauInt ^ ((m : ℕ) - 1)).toMulEquiv
  rw [primitiveDivisionPoly, map_add, Polynomial.aeval_C, map_pow, hy, zero_pow (by omega),
    add_zero, IsScalarTower.algebraMap_apply Rw Lw Ω, Ne, map_eq_zero]
  exact fun h0 ↦ hirr.ne_zero (Subtype.ext h0)

end OrbitPolynomial

/-! ### Joint witnesses for §9.1 and §9.3 over ℚ_5

The joint witness for Lemma 9.3 lives here rather than in Sec9a to keep that file within the
declaration budget; this file imports Sec9a. -/

section LocalWitness

local notation "K" v => HeightOneSpectrum.adicCompletion ℚ v
local notation "W" v => AlgebraicClosure (K v)

section Sec9Five

private theorem sec9_rat_ground (g : Ground ℚ ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ s : LocalGround g v v, IsCompatibleCompletion v v s := by
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨s⟩ := localGround_nonempty g hw
  exact ⟨{ s with
    intMap := RingHom.id _
    intMap_continuous := continuous_id
    intMap_extends := fun a ↦ congrArg (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ))
      (RingOfIntegers.coe_injective («K» := ℚ) rfl) },
    fun _ ↦ rfl⟩

private theorem sec9_five_norm (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) : v.asIdeal.absNorm = 5 := by
  rw [hv, ← Nat.cast_ofNat (R := 𝓞 ℚ) (n := 5), Ideal.absNorm_span_natCast,
    RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem sec9_minus_one_ne : (-1 : 𝓞 ℚ) - 1 ∉ Ideal.span {(5 : 𝓞 ℚ)} := by
  intro h
  have hd := map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.mp h)
  rw [map_sub, map_neg, map_one, map_ofNat] at hd
  exact (by decide : ¬ (5 : ℤ) ∣ -1 - 1) hd

private theorem sec9_five_card (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(5 : 𝓞 ℚ)}) :
    Nat.card (unitResidueImage I) = 2 := by
  let r := Units.map (Ideal.Quotient.mk I.val).toMonoidHom
  let u : unitResidueImage I := ⟨r (-1), ⟨-1, rfl⟩⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨u, 1, fun h ↦ ?_, ?_⟩
  · have he : Ideal.Quotient.mk I.val (-1) = Ideal.Quotient.mk I.val 1 := by
      rw [map_one]
      exact congrArg (fun x : unitResidueImage I ↦ ((x : (𝓞 ℚ ⧸ I.val)ˣ) : 𝓞 ℚ ⧸ I.val)) h
    rw [Ideal.Quotient.eq, hI] at he
    exact sec9_minus_one_ne he
  · ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨x, a, rfl⟩ := x
    let e := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
    rcases Int.units_eq_one_or (e a) with h | h
    · have ha := e.injective (h.trans (map_one e).symm)
      subst a
      exact Or.inr (Subtype.ext (map_one r))
    · have he : e (-1) = -1 := Units.ext Rat.ringOfIntegersEquiv.map_neg_one
      have ha := e.injective (h.trans he.symm)
      subst a
      exact Or.inl rfl

end Sec9Five

section Sec9RationalData

local notation "O" v => HeightOneSpectrum.adicCompletionIntegers ℚ v

/-- The untwisted Lubin–Tate construction with the specified local uniformizer. -/
private theorem sec9_rat_datum (v : HeightOneSpectrum (𝓞 ℚ)) (π : O v)
    (hπ : Irreducible π) :
    ∃ D : RelativeLubinTateDatum v v, (D.xi : K v) = π ∧ adicOrd v (D.xi : K v) = 1 := by
  have hcard := v.natCard_residueField_adicCompletionIntegers_eq_absNorm («K» := ℚ)
  have hq : 2 ≤ Nat.card (IsLocalRing.ResidueField (O v)) := hcard.symm ▸ sec9_two_le_absNorm v
  have hf := TauCeti.isLubinTateSeries_C_mul_X_add_X_pow
    ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit) hq
  obtain ⟨G, ρ, he, -⟩ := TauCeti.exists_formalModule_of_isLubinTateSeries hπ hf
  have hlin : PowerSeries.coeff 1 (ρ.act π).toPowerSeries = π := he ▸ hf.coeff_one
  have hord : adicOrd v (π : K v) = 1 := by
    have hval : Valued.v (π : K v) = WithZero.exp (-1 : ℤ) :=
      v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ
    rw [adicOrd, hval, WithZero.log_exp, neg_neg]
  have hne : (π : K v) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  refine ⟨{ finite := inferInstance
            compat := fun _ ↦ rfl
            unramified := by rw [Algebra.algebraMap_self, Ideal.map_id]
            tau := RingEquiv.refl _
            tau_fix := fun _ ↦ rfl
            tau_frob := ?_
            law := G
            action := ρ
            frobHom := ρ.act π
            frob_ord := ?_
            frob_reduction := ?_
            frob_intertwine := ?_
            xi := Units.mk0 _ hne
            xi_norm := ?_ }, rfl, hord⟩
  · intro x
    have := hf.finite_residueField
    let := Fintype.ofFinite (IsLocalRing.ResidueField (O v))
    rw [← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
    rfl
  · rw [hlin]
    exact hord
  · rw [he, hf.map_residue, hcard]
  · intro a
    have h := congrArg (fun b ↦ (ρ.act b).toPowerSeries) (mul_comm π a)
    rw [ρ.act_mul_toPowerSeries, ρ.act_mul_toPowerSeries] at h
    exact h
  · rw [hlin, Algebra.norm_self]
    rfl

end Sec9RationalData

section Sec9RationalAction

local notation "O" v => HeightOneSpectrum.adicCompletionIntegers ℚ v

private theorem sec9_pow_ord (v : HeightOneSpectrum (𝓞 ℚ)) (a : (K v)ˣ)
    (ha : adicOrd v (a : K v) = 1) (k : ℤ) (y : K v) (hy : Valued.v y = 1) :
    adicOrd v ((a : K v) ^ k * y) = k := by
  have hva : Valued.v (a : K v) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
  rw [adicOrd] at ha
  rw [adicOrd, map_mul, map_zpow₀, hy, mul_one, WithZero.log_zpow, ← smul_neg, ha,
    smul_eq_mul, mul_one]

private theorem sec9_minus_nontrivial (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) (a : (K v)ˣ) (ha : adicOrd v (a : K v) = 1)
    (k : ℤ) (y : O v) (he : (-1 : K v) = (a : K v) ^ k * y)
    (hy : y - 1 ∈ IsLocalRing.maximalIdeal (O v) ^ ((1 : ℕ+) : ℕ)) : False := by
  rw [PNat.one_coe, pow_one] at hy
  have hu : IsUnit y := by
    by_contra hnu
    have h := sub_mem ((IsLocalRing.mem_maximalIdeal y).mpr hnu) hy
    rw [sub_sub_cancel, IsLocalRing.mem_maximalIdeal] at h
    exact h isUnit_one
  have h := sec9_pow_ord v a ha k y
    (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu)
  rw [← he, adicOrd, Valuation.map_neg, map_one, WithZero.log_one, neg_zero] at h
  rw [← h, zpow_zero, one_mul] at he
  have hy' : y = algebraMap (𝓞 ℚ) (O v) (-1) := by
    rw [map_neg, map_one]
    exact Subtype.ext he.symm
  rw [hy', ← map_one (algebraMap (𝓞 ℚ) (O v)), ← map_sub, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, v.isUnit_algebraMap_adicCompletionIntegers_iff, not_not, hv] at hy
  exact sec9_minus_one_ne hy

/-- Local reciprocity at the unit −1 acts by −1, and the kernel formula
excludes it from the subgroup fixing the full division field. -/
private theorem sec9_minus_action (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) (D : RelativeLubinTateDatum v v)
    (ha : adicOrd v (D.xi : K v) = 1)
    (rec : (K v)ˣ → ((W v) ≃ₐ[K v] (W v))) (hrec : IsLocalArtinMap v rec) :
    ∃ σ : ((W v) ≃ₐ[K v] (W v)), ActsAsScalar (W v) (D.divisionIdeal 1) D.unitScalar σ (-1) ∧
      ∃ z ∈ divisionFieldOf (W v) (D.divisionIdeal 1), σ z ≠ z := by
  obtain ⟨-, -, -, hker, hact⟩ := relativeLubinTate_reciprocity D 1 (W v) rec hrec
  let b := Units.map (algebraMap (O v) (K v)).toMonoidHom (-1)
  refine ⟨rec b, ?_, ?_⟩
  · intro P
    exact hact (-1) (algebraMap (𝓞 ℚ) (O v) (-1))
      (by rw [map_neg, map_one, Units.val_neg, Units.val_one, neg_mul_neg, one_mul, sub_self]
          exact zero_mem _) P ((rec b).toAlgHom.comp P) (fun _ ↦ rfl)
  · by_contra! h
    obtain ⟨k, y, he, hy⟩ := (hker b).mp h
    have hb : (b : K v) = -1 := by
      have hneg : algebraMap (O v) (K v) (-1) = -1 := by rw [map_neg, map_one]
      exact hneg
    exact sec9_minus_nontrivial v hv D.xi ha k y (hb.symm.trans he) hy

private theorem sec9_ten_not_mem (v : HeightOneSpectrum (𝓞 ℚ)) (a b : (K v)ˣ)
    (ha : adicOrd v (a : K v) = 1) (hb : adicOrd v (b : K v) = 1)
    (h : b * a⁻¹ ∉ unitCongruenceSubgroup v 1) : b ∉ parameterNormSubgroup v a 1 := by
  intro hm
  obtain ⟨k, y, hy, rfl⟩ := (mem_parameterNormSubgroup_iff v a 1 b).mp hm
  have hy0 := adicOrd_of_mem_unitCongruenceSubgroup v 1 hy
  have hvy : Valued.v (y : K v) = 1 := by
    rw [adicOrd, neg_eq_zero] at hy0
    have hne : Valued.v (y : K v) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    rw [← WithZero.exp_log hne, hy0, WithZero.exp_zero]
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, sec9_pow_ord v a ha _ _ hvy] at hb
  rw [hb, zpow_one, mul_comm, inv_mul_cancel_left] at h
  exact h hy

end Sec9RationalAction

section Sec9RationalPair

local notation "O" v => HeightOneSpectrum.adicCompletionIntegers ℚ v

private theorem sec9_data_pair (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) (hπ : Irreducible (5 : O v))
    (y : (K v)ˣ) (hy : (y : K v) = 2) (hyn : y ∉ unitCongruenceSubgroup v 1) :
    ∃ D D' : RelativeLubinTateDatum v v, (D.xi : K v) = 5 ∧ (D'.xi : K v) = 10 ∧
      adicOrd v (D.xi : K v) = 1 ∧ adicOrd v (D'.xi : K v) = 1 ∧
      D'.xi * D.xi⁻¹ ∉ unitCongruenceSubgroup v 1 := by
  have h2 : IsUnit (2 : O v) := by
    rw [← map_ofNat (algebraMap (𝓞 ℚ) (O v)) 2,
      v.isUnit_algebraMap_adicCompletionIntegers_iff, hv, Ideal.mem_span_singleton]
    intro h
    have hd := map_dvd Rat.ringOfIntegersEquiv h
    rw [map_ofNat, map_ofNat] at hd
    exact (by decide : ¬ (5 : ℤ) ∣ 2) hd
  have hπ' : Irreducible (10 : O v) := by
    rw [show (10 : O v) = 2 * 5 by norm_num]
    exact irreducible_mul_iff.mpr (.inr ⟨hπ, h2⟩)
  obtain ⟨D, hD, ha⟩ := sec9_rat_datum v 5 hπ
  obtain ⟨D', hD', hb⟩ := sec9_rat_datum v 10 hπ'
  have h5 : (D.xi : K v) = 5 := hD.trans (map_ofNat (algebraMap (O v) (K v)) 5)
  have h10 : (D'.xi : K v) = 10 := hD'.trans (map_ofNat (algebraMap (O v) (K v)) 10)
  have hr : D'.xi = y * D.xi := by
    apply Units.ext
    rw [h10, Units.val_mul, hy, h5]
    norm_num
  refine ⟨D, D', h5, h10, ha, hb, ?_⟩
  rwa [hr, mul_inv_cancel_right]

end Sec9RationalPair

/-- Paper: ADIII Definitions 9.1–9.2 and Lemma 9.3, p. 32. Joint non-vacuity of the comparison of
the two local fields over ℚ_5 at m = r_v = 1, a_v = 5: there are a relative Lubin–Tate datum D
with norm η = 5 (e.g. from 5T + T^5) and D' with η = 10 (e.g. from 10T + T^5), both of
valuation r_v, together with compatible towers, an Artin map, a realization ρ at I = (5), S = ∅,
and an embedding j, such that 5 ∈ 5^ℤ V_1 and 10 ∉ 5^ℤ V_1 (10/5 = 2 ∉ V_1 = ±(1 + 5ℤ_5)),
the orbit field of D is the completed unsigned ray field ℚ_5(√−5) and that of D' (which is
ℚ_5(√−10)) is not, the orbit field of the integral model agrees with that of D, and the global
unit −1 acts on the points of D as a scalar moving some division coordinate. -/
theorem agreement_joint :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v)
      (D D' : RelativeLubinTateDatum v v) (a : (K v)ˣ)
      (rec : (K v)ˣ → ((W v) ≃ₐ[K v] (W v)))
      (_ : Algebra ℚ (W v)) (_ : IsScalarTower ℚ (K v) (W v))
      (j : AlgebraicClosure ℚ →ₐ[ℚ] W v)
      (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* SignedResidueClass (primeIdeal v ^ 1) ∅),
      v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)} ∧ c.pi v = 5 ∧
      IsCompatibleCompletion v v s ∧ IsLocalArtinMap v rec ∧
      IsSignedRealization (primeIdeal v ^ 1) ∅ g ρ ∧
      IsPrimePowerGenerator v 5 ∧ (a : K v) = algebraMap ℚ (K v) ((5 : 𝓞 ℚ) : ℚ) ∧
      algebraMap (𝓞 ℚ) (𝓞 ℚ) 5 = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
      D.xi = a ∧ (D'.xi : K v) = 10 ∧
      adicOrd v (D'.xi : K v) = localDegree v ∧ adicOrd v (a : K v) = localDegree v ∧
      D.xi ∈ parameterNormSubgroup v a 1 ∧ D'.xi ∉ parameterNormSubgroup v a 1 ∧
      D.orbitField 1 (W v) = completedRealizationField v j ρ ∧
      D'.orbitField 1 (W v) ≠ completedRealizationField v j ρ ∧
      localOrbitField M s 1 (W v) = D.orbitField 1 (W v) ∧
      ∃ σ : ((W v) ≃ₐ[K v] (W v)), ActsAsScalar (W v) (D.divisionIdeal 1) D.unitScalar σ (-1) ∧
        ∃ z ∈ divisionFieldOf (W v) (D.divisionIdeal 1), σ z ≠ z := by
  obtain ⟨v, hv, _, y, _, hy, _, hyn⟩ := unitCongruenceSubgroup_rational_witness
  obtain ⟨g, c, hc, hnorm, -⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨s, hs⟩ := sec9_rat_ground g v
  have hπ : c.pi v = 5 := by rw [hc, sec9_five_norm v hv, Nat.cast_ofNat]
  have hir := primeGenerator_uniformizer c s.liesOver
  rw [hπ, map_ofNat] at hir
  obtain ⟨D, D', h5, h10, ha, hb, hne⟩ := sec9_data_pair v hv hir y hy hyn
  have hdeg : localDegree v = 1 := by
    have hσ : g.sigma (primeIdeal v) = 1 := by
      apply AlgEquiv.ext
      intro x
      exact (g.sigma (primeIdeal v)).commutes x
    rw [localDegree_eq_orderOf_sigma g v, hσ, orderOf_one]
  have hgen : IsPrimePowerGenerator v 5 := by rw [IsPrimePowerGenerator, hdeg, pow_one, hv]
  let : Algebra ℚ (K v) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have haK : (D.xi : K v) = algebraMap ℚ (K v) ((5 : 𝓞 ℚ) : ℚ) := by
    rw [h5, RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat]
  obtain ⟨rec, hrec⟩ := exists_isLocalArtinMap v (Ω := W v)
  have ht : IsScalarTower ℚ (K v) (W v) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let j : AlgebraicClosure ℚ →ₐ[ℚ] W v := IsAlgClosed.lift
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := AlgebraicClosure ℚ) (primeIdeal v ^ 1) ∅ g
  have he (A : RelativeLubinTateDatum v v) :=
    A.orbitField_eq_completedRealizationField_iff (W v) s hs 1 hρ j hgen D.xi haK
  have hD := (he D).mpr (by rw [mul_inv_cancel]; exact one_mem _)
  refine ⟨g, c, M, v, s, D, D', D.xi, rec, inferInstance, ht, j, ρ, hv, hπ, hs, hrec, hρ,
    hgen, haK, ?_, rfl, h10, ?_, ?_, Subgroup.mem_sup_left (Subgroup.mem_zpowers D.xi),
    sec9_ten_not_mem v _ _ ha hb hne, hD, (he D').not.mpr hne,
    (localOrbitField_eq_completedRealizationField M (W v) s 1 hρ j).trans hD.symm,
    sec9_minus_action v hv D ha rec hrec⟩
  · rw [map_ofNat, hnorm, hπ]
  · rw [hdeg, Nat.cast_one, hb]
  · rw [hdeg, Nat.cast_one, ha]

/-- Paper: Complete Definition III.2.7.3.1 and Lemma III.2.7.3.2, p. 279. Joint non-vacuity of the parameter value,
the scalar action, the orbit polynomial and the orbit product on one primitive orbit over ℚ_5
at m = 1 (c.pi v = 5): for the polynomial parameter t with t^4 = −5 (a root of
P_1/P_0 = 5 + T^4) and [−1](t) = −t, the orbit polynomial is W = Z² − t² of degree
|E_{(5)}| = 2 and b = −t² ≠ 0 (with b² = −5). This excludes the degenerate input f = 0, which
gives W = Z^{|E|} and b = 0 even at a primitive point. -/
theorem polynomial_joint :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v),
      v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)} ∧ c.pi v = 5 ∧
      ∃ f : PowerSeries (v.adicCompletionIntegers ℚ), ∃ P,
        f.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 f) ∧
        IsPrimitiveDivisionPoint M s 1 (W v) P ∧
        parameterValue M s 1 (W v) f P ∈ IntermediateField.extendScalars
          (localOrbitField_le_localDivisionField M s 1 (W v)) ∧
        parameterValue M s 1 (W v) f P ≠ 0 ∧
        Polynomial.aeval (parameterValue M s 1 (W v) f P)
          (primitiveDivisionPoly 5 s.tauInt 5 0) = 0 ∧
        scalarParameterValue M s 1 (W v) f (-1) P ≠ parameterValue M s 1 (W v) f P ∧
        (orbitPolynomial M s 1 (W v) f P).natDegree = 2 ∧
        orbitProduct M s 1 (W v) f P ≠ 0 := by
  obtain ⟨v, hv, -⟩ := unitCongruenceSubgroup_rational_witness
  obtain ⟨g, c, hc, -⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨s, -⟩ := sec9_rat_ground g v
  have hq := sec9_five_norm v hv
  have hπ : c.pi v = 5 := by rw [hc, hq, Nat.cast_ofNat]
  obtain ⟨f, hf0, hf1, hi⟩ := exists_primaryParameter M s
  obtain ⟨P, hP⟩ := (exists_isPrimitiveDivisionPoint M s 1 (W v)).1
  refine ⟨g, c, M, v, s, hv, hπ, f, P, hf0, hf1, hP,
    sec9_parameter_mem M s 1 (W v) P f, sec9_parameter_ne_zero M s 1 (W v) f hf0 hf1 hP,
    ?_, ?_, ?_, (orbitProduct_isLocalUniformizerIn M s 1 (W v) f hf0 hf1 hP).2.1⟩
  · have h := sec9_primary_root M s 1 (W v) f hf0 hf1 hi hP
    rw [hπ, map_ofNat, hq, PNat.one_coe, Nat.sub_self] at h
    exact h
  · rw [← sec9_scalar_one M s 1 (W v) P f, Ne, scalarParameterValue_eq_iff M s 1 (W v) f
      hf0 hf1 hP, PNat.one_coe, pow_one, hv]
    exact sec9_minus_one_ne
  · rw [(orbitPolynomial_monic M s 1 (W v) f P).2, PNat.one_coe, pow_one]
    exact sec9_five_card _ hv

end LocalWitness

end Masullo.ADIII
