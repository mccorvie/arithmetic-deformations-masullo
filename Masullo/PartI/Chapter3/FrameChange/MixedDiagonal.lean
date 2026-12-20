module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Results
public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Masullo.PartI.Chapter3.FrameChange.MixedDiagonal_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §9.5, pp. 29–32 (TeX lines 2110–2434). The mixed diagonal and the integral
change of frame: the denominator calculations behind Lemma 9.5.1, Example 9.5.1
(a denominator at 2 on a mixed diagonal), the operator identities used in Lemma 9.5.2,
the arithmetic steps of the proof of Theorem 9.4.1, and Example 9.5.2 (the scope of the
coefficient theorem).

Lemma 9.5.1 (evaluation of the mixed `q`-PD envelope on ordinary diagonal jets),
Lemma 9.5.2 (horizontality of mixed crystal evaluation) and the Beauville–Laszlo gluing
step of the proof of Theorem 9.4.1 need the mixed completed `q`-PD envelope of
`(h, I)` in `P⁰⟦h⟧`, `q`-crystals and their evaluations, and Beauville–Laszlo gluing of
finite projective modules; see `.agent/REPORT.md`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m

/-! ### Lemma 9.5.1: denominators -/

section Sec9Easy

private theorem sec9_geom_scaled {A : Type} [CommRing A] (c : A) (n : ℕ) :
    ∃ g : A, ∑ k ∈ Finset.range n, (1 + c) ^ k = (n : A) + c * g := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨e, he⟩ : (1 + c - 1) ∣ (1 + c) ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ n
    rw [add_sub_cancel_left, one_pow] at he
    refine ⟨g + e, ?_⟩
    rw [Finset.sum_range_succ, hg, eq_add_of_sub_eq he, Nat.cast_succ]
    ring

private theorem sec9_weyl_comm {W : Type} [Ring W] (u D : W) (hD : D * u = u * D + 1) (j : ℕ) :
    (u * D) * D ^ j = D ^ j * (u * D - (j : W)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc]
    congr 1
    have hc : (j : W) * D = D * (j : W) := (Nat.cast_commute j D).eq
    rw [Nat.cast_succ, sub_mul, mul_sub, mul_add, mul_one, ← mul_assoc D u D, hD, add_mul,
      one_mul, hc]
    abel

private theorem sec9_charP_end (p : ℕ) [Fact p.Prime] :
    CharP (Module.End (ZMod p) (Polynomial (ZMod p))) p :=
  charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (ZMod p) (Module.End (ZMod p) (Polynomial (ZMod p)))) p

end Sec9Easy

/-- Paper: Complete proof of Lemma I.3.5.7.1, p. 112. With `h = pt`, `φ(t) = ((1+pt)^p - 1)/p`
belongs to `pB`: `(1+pt)^p - 1` is `p²t` times an integral polynomial in `t`. -/
theorem frobenius_t_mem (p : ℕ) (_ : p.Prime) :
    ∃ g : Polynomial ℤ, (1 + (p : Polynomial ℤ) * Polynomial.X) ^ p - 1 =
      (p : Polynomial ℤ) ^ 2 * Polynomial.X * g := by
  obtain ⟨g, hg⟩ := sec9_geom_scaled ((p : Polynomial ℤ) * Polynomial.X) p
  refine ⟨1 + Polynomial.X * g, ?_⟩
  rw [← mul_geom_sum, hg]
  ring

/-- Paper: Complete proof of Lemma I.3.5.7.1, p. 112. `[p]_{1+pt}/p` is one plus a multiple of `t`:
`∑_{k<p} (1+pt)^k = p(1 + t g(t))` with `g` integral. -/
theorem qInt_scaled (p : ℕ) (_ : p.Prime) :
    ∃ g : Polynomial ℤ, ∑ k ∈ Finset.range p, (1 + (p : Polynomial ℤ) * Polynomial.X) ^ k =
      (p : Polynomial ℤ) * (1 + Polynomial.X * g) := by
  obtain ⟨g, hg⟩ := sec9_geom_scaled ((p : Polynomial ℤ) * Polynomial.X) p
  exact ⟨g, by rw [hg]; ring⟩

section Sec9QIntUnit

private theorem sec9_choose_term (p m : ℕ) (hp : p.Prime) (hm : m + 1 < p) (i : ℕ) :
    ∃ a b : Polynomial ℤ, (p.choose (i + 1 + 1) : Polynomial ℤ) * Polynomial.X ^ (i + 1) =
      (p : Polynomial ℤ) * (Polynomial.X * a) + Polynomial.X ^ m * b := by
  by_cases h : i + 1 < m
  · have hdvd : p ∣ p.choose (i + 1 + 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      have h2 : n + 1 ∣ (n + 1).choose (i + 1 + 1) * (i + 1 + 1) :=
        ⟨n.choose (i + 1), (Nat.add_one_mul_choose_eq n (i + 1)).symm⟩
      rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact h3
      · exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(c : Polynomial ℤ) * Polynomial.X ^ i, 0, ?_⟩
    rw [hc]
    push_cast
    ring
  · obtain ⟨e, he⟩ : ∃ e, i + 1 = m + e := ⟨i + 1 - m, by omega⟩
    refine ⟨0, (p.choose (i + 1 + 1) : Polynomial ℤ) * Polynomial.X ^ e, ?_⟩
    rw [he]
    ring

private theorem sec9_geom_sum_split (p m : ℕ) (hp : p.Prime) (hm : m + 1 < p) :
    ∃ g r : Polynomial ℤ, ∑ k ∈ Finset.range p, (1 + Polynomial.X : Polynomial ℤ) ^ k =
      (p : Polynomial ℤ) * (1 + Polynomial.X * g) + Polynomial.X ^ m * r := by
  choose a b hab using sec9_choose_term p m hp hm
  have h1 : ∑ k ∈ Finset.range p, (1 + Polynomial.X : Polynomial ℤ) ^ k =
      ∑ i ∈ Finset.range p, (p.choose (i + 1) : Polynomial ℤ) * Polynomial.X ^ i := by
    rw [← Polynomial.geom_sum_X_comp_X_add_one_eq_sum, add_comm (1 : Polynomial ℤ) Polynomial.X]
    simp only [Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  refine ⟨∑ i ∈ Finset.range n, a i, ∑ i ∈ Finset.range n, b i, ?_⟩
  rw [h1, Finset.sum_range_succ', Finset.sum_congr rfl (fun i _ => hab i),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [zero_add, Nat.choose_one_right, pow_zero, mul_one]
  ring

end Sec9QIntUnit

/-- Paper: Complete proof of Lemma I.3.5.7.1, p. 112. With `h` unscaled, `[p]_q/p` is an integral
unit modulo `h^m` when `p > m + 1`, since then the binomial coefficients
`C(p, j+1)`, `j < m`, are divisible by `p`. Here `q = 1 + h` and `h` is the variable. -/
theorem qInt_unit_mod (p m : ℕ) (_ : p.Prime) (_ : m + 1 < p) :
    ∃ u : Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ m}, IsUnit u ∧
      Ideal.Quotient.mk _ (∑ k ∈ Finset.range p, (1 + Polynomial.X) ^ k) = p • u := by
  rename_i hp hm
  obtain ⟨g, r, hgr⟩ := sec9_geom_sum_split p m hp hm
  refine ⟨Ideal.Quotient.mk _ (1 + Polynomial.X * g), ?_, ?_⟩
  · rw [map_add, map_one, map_mul]
    have hX : IsNilpotent (Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ m}) Polynomial.X) :=
      ⟨m, by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)⟩
    exact IsNilpotent.isUnit_one_add ((Commute.all _ _).isNilpotent_mul_right hX)
  · rw [hgr, map_add, map_mul, map_natCast, nsmul_eq_mul, add_eq_left]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

-- Lemma 9.5.1 (p. 29): the canonical continuous evaluation `E → J_s[1/p][h]/h^m` of the
-- mixed completed `q`-PD envelope of `(h, I)` in `P⁰⟦h⟧`, its compatibilities and its
-- integrality for `s = 0`, `p > m + 1` and for `m = 1, s = 0`, is now stated via `MixedTriple`:
-- `Masullo.ADII.Scholze.MixedTriple.jet_exists` (`MixedTriple/Jets.lean`), `jet_diagonal`
-- (`MixedTriple/Truncation.lean`) and `diagonal_integral`
-- (`MixedTriple/Integral.lean`).

/-! ### Example 9.5.1 -/

section Sec9MixedDenominator

open Polynomial in
private theorem sec9_mixed_H_sq :
    (Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2}) X) ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

open Polynomial in
private theorem sec9_mixed_half :
    Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2}) (C (C (1 / 2 : ℚ))) * 2 = 1 := by
  have h2 : (2 : (ℚ[X])[X]) = C (C (2 : ℚ)) := by
    rw [map_ofNat, map_ofNat]
  rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2})) 2, ← map_mul, h2,
    ← C_mul, ← C_mul]
  norm_num

open Polynomial in
private theorem sec9_mixed_no_integral (z : (ℤ[X])[X])
    (hz : Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2})
        (z.map (mapRingHom (Int.castRingHom ℚ))) =
      Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2}) (C X) -
        Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2}) (C (C (1 / 2 : ℚ))) *
          Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2}) (C X) *
          Ideal.Quotient.mk (Ideal.span {(X : (ℚ[X])[X]) ^ 2}) X) : False := by
  rw [← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    X_pow_dvd_iff] at hz
  have h1 := hz 1 (by norm_num)
  rw [coeff_sub, coeff_sub, coeff_map, coeff_C, ← C_mul, coeff_C_mul_X] at h1
  simp only [one_ne_zero, ↓reduceIte, zero_sub, sub_neg_eq_add, coe_mapRingHom] at h1
  have h2 := congrArg (fun f : ℚ[X] => f.coeff 1) h1
  simp only [coeff_add, coeff_map, coeff_C_mul, coeff_X_one, mul_one, coeff_zero,
    eq_intCast] at h2
  have h3 : (2 * ((z.coeff 1).coeff 1) + 1 : ℚ) = 0 := by linarith
  have h4 : (2 * ((z.coeff 1).coeff 1) + 1 : ℤ) = 0 := by exact_mod_cast h3
  omega

end Sec9MixedDenominator

/-- Paper: Complete Example I.3.5.7.2, p. 113. On `ℤ[x]` the parameters `x` and `y = x + 1` have graph
equation `f = Y - X - 1`. For their toric lifts at `2`, ordinary diagonal evaluation
`Y = X + 1` gives `φ₂(f)/[2]_q = ((X+1)² - X² - 1)/(2 + h) = X - (X/2)h` modulo `h²`.
In `ℚ[X][h]/h²`: `2 + h` is a unit, `X - (X/2)h` is the quotient, and it is not the
image of any element of `ℤ[X][h]/h²` (a denominator at 2). The outer polynomial
variable is `h`; the coefficient ring is `ℚ[X]`. -/
theorem mixed_denominator :
    let T := Polynomial (Polynomial ℚ) ⧸ Ideal.span {(Polynomial.X : Polynomial (Polynomial ℚ)) ^ 2}
    let H : T := Ideal.Quotient.mk _ Polynomial.X
    let Xc : T := Ideal.Quotient.mk _ (Polynomial.C Polynomial.X)
    let y : T := Xc - Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C (1 / 2 : ℚ))) * Xc * H
    IsUnit (2 + H) ∧ (2 + H) * y = (Xc + 1) ^ 2 - Xc ^ 2 - 1 ∧
      ¬ ∃ z : Polynomial (Polynomial ℤ),
        Ideal.Quotient.mk _ (z.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) = y := by
  intro T H Xc y
  have hH : H ^ 2 = 0 := sec9_mixed_H_sq
  have ha := sec9_mixed_half
  refine ⟨?_, ?_, ?_⟩
  · refine IsUnit.of_mul_eq_one
      (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C (1 / 2 : ℚ))) -
        Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C (1 / 2 : ℚ))) *
          Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C (1 / 2 : ℚ))) * H) ?_
    linear_combination
      (1 - Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C (1 / 2 : ℚ))) * H) * ha -
        (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C (1 / 2 : ℚ)))) ^ 2 * hH
  · linear_combination (-Xc * H) * ha -
      Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C (1 / 2 : ℚ))) * Xc * hH
  · rintro ⟨z, hz⟩
    exact sec9_mixed_no_integral z hz

section Sec9MixedTwo

/-- Evaluation `ℤ[X] → ZMod 4`, `X ↦ 1`. -/
private def sec9_evOne : Polynomial ℤ →+* ZMod 4 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 1

/-- The reduction `ℤ[X]^∧_2 → ZMod 4`: modulo `4`, then `X ↦ 1`. -/
private def sec9_redFour :
    AdicCompletion (Ideal.span {(2 : Polynomial ℤ)}) (Polynomial ℤ) →+* ZMod 4 :=
  (Ideal.Quotient.lift _ sec9_evOne (fun a ha => by
    rw [Ideal.span_singleton_pow] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_pow, map_ofNat]
    have h4 : ((2 : ZMod 4)) ^ 2 = 0 := by decide
    rw [h4, mul_zero])).comp
    (AdicCompletion.evalₐ (Ideal.span {(2 : Polynomial ℤ)}) 2).toRingHom

private theorem sec9_redFour_X :
    sec9_redFour (algebraMap (Polynomial ℤ)
      (AdicCompletion (Ideal.span {(2 : Polynomial ℤ)}) (Polynomial ℤ)) Polynomial.X) = 1 := by
  simp only [sec9_redFour, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk,
    sec9_evOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The evaluation `ℤ[X]^∧_2 [h]/h² → ZMod 4`, `X ↦ 1`, `h ↦ 2`. -/
private def sec9_evalFour :
    (Polynomial (AdicCompletion (Ideal.span {(2 : Polynomial ℤ)}) (Polynomial ℤ)) ⧸
      Ideal.span {(Polynomial.X :
        Polynomial (AdicCompletion (Ideal.span {(2 : Polynomial ℤ)}) (Polynomial ℤ))) ^ 2}) →+*
      ZMod 4 :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom sec9_redFour 2) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have h4 : ((2 : ZMod 4)) ^ 2 = 0 := by decide
    rw [h4, mul_zero])

private theorem sec9_evalFour_H :
    sec9_evalFour (Ideal.Quotient.mk _ Polynomial.X) = 2 := by
  simp only [sec9_evalFour, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]

private theorem sec9_evalFour_Xc :
    sec9_evalFour (Ideal.Quotient.mk _ (Polynomial.C (algebraMap (Polynomial ℤ)
      (AdicCompletion (Ideal.span {(2 : Polynomial ℤ)}) (Polynomial ℤ)) Polynomial.X))) = 1 := by
  simp only [sec9_evalFour, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, sec9_redFour_X]

end Sec9MixedTwo

/-- Paper: Complete Example I.3.5.7.2, p. 113. The denominator of `mixed_denominator` is a denominator
at the prime 2 in the completed lattice: over `T = ℤ[X]^∧_2 [h]/h²` there is no `z` with
`(2 + h) z = (X+1)² - X² - 1`. Evaluating `X ↦ 1`, `h ↦ 2` modulo 4 factors through
the 2-adic completion and kills `h²`; it sends `2 + h` to `0` and the right-hand side
to `2`. Since the completion is 2-torsion-free, this excludes an integral representative
of the rational quotient (unlike the test over `ℤ[X]`, which also fails for `X/3`). -/
theorem mixed_denominator_at_two :
    let P := Polynomial ℤ
    let Rp := AdicCompletion (Ideal.span {(2 : P)}) P
    let T := Polynomial Rp ⧸ Ideal.span {(Polynomial.X : Polynomial Rp) ^ 2}
    let H : T := Ideal.Quotient.mk _ Polynomial.X
    let Xc : T := Ideal.Quotient.mk _ (Polynomial.C (algebraMap P Rp Polynomial.X))
    ¬ ∃ z : T, (2 + H) * z = (Xc + 1)^2 - Xc^2 - 1 := by
  intro P Rp T H Xc
  rintro ⟨z, hz⟩
  have h1 := congrArg sec9_evalFour hz
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat] at h1
  rw [show sec9_evalFour H = 2 from sec9_evalFour_H,
    show sec9_evalFour Xc = 1 from sec9_evalFour_Xc] at h1
  have h4 : ((2 : ZMod 4) + 2) = 0 := by decide
  rw [h4, zero_mul] at h1
  revert h1
  decide

/-! ### Lemma 9.5.2: operator identities -/

/-- Paper: Complete proof of Lemma I.3.5.7.3, p. 113. `u^j ∇^j = ∏_{r=0}^{j-1} (u∇ - r)` whenever
`∇u = u∇ + 1`; this converts the Taylor series `∑ (hu)^j ∇^j / j!` into
`exp(λ u ∇)`. -/
theorem weyl_falling {W : Type} [Ring W] (u D : W) (_ : D * u = u * D + 1) (j : ℕ) :
    u ^ j * D ^ j = ((List.range j).map fun r : ℕ => u * D - (r : W)).prod := by
  rename_i hD
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ← ih, List.map_singleton,
      List.prod_singleton, mul_assoc, ← sec9_weyl_comm u D hD j, pow_succ, pow_succ']
    noncomm_ring

section Sec9Jackson

private theorem sec9_qInt_mul (k : ℕ) :
    (Polynomial.X - 1 : S) * qInt k = Polynomial.X ^ k - 1 := by
  rw [qInt_eq_sum, mul_geom_sum]

private theorem sec9_dil_prod (n : ℕ) :
    (MvPolynomial.aeval ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, MvPolynomial.X 1] :
        MvPolynomial (Fin 2) S →ₐ[S] MvPolynomial (Fin 2) S)
      (∏ j ∈ Finset.range (n + 1),
        (MvPolynomial.X 0 - MvPolynomial.C (Polynomial.X ^ j) * MvPolynomial.X 1)) =
    (MvPolynomial.C Polynomial.X * MvPolynomial.X 0 - MvPolynomial.X 1) *
      MvPolynomial.C (Polynomial.X ^ n) *
      ∏ j ∈ Finset.range n,
        (MvPolynomial.X 0 - MvPolynomial.C (Polynomial.X ^ j) * MvPolynomial.X 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.prod_range_one, pow_zero, map_one, one_mul, mul_one,
      Finset.range_zero, Finset.prod_empty, map_sub, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, map_mul, ih, Finset.prod_range_succ (n := n)]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end Sec9Jackson

/-- Paper: Complete proof of Lemma I.3.5.7.3, p. 113. One Jackson derivative in `w` of
`∏_{j<k} (w - q^j u)` is `[k]_q` times the product of length `k - 1`:
`P_k(qw) - P_k(w) = (q - 1) w [k]_q P_{k-1}(w)`, so the dual Jackson basis element of
index `k` is `P_k/[k]_q!`. Here `w = X 0`, `u = X 1` over `S = ℤ[q]`. -/
theorem jackson_dual_basis (k : ℕ) (_ : 1 ≤ k) :
    let P : ℕ → MvPolynomial (Fin 2) S := fun n =>
      ∏ j ∈ Finset.range n, (MvPolynomial.X 0 - MvPolynomial.C (Polynomial.X ^ j) * MvPolynomial.X 1)
    let dil : MvPolynomial (Fin 2) S →ₐ[S] MvPolynomial (Fin 2) S :=
      MvPolynomial.aeval ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, MvPolynomial.X 1]
    dil (P k) - P k =
      MvPolynomial.C (Polynomial.X - 1) * MvPolynomial.X 0 * MvPolynomial.C (qInt k) * P (k - 1) := by
  intro P dil
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h1 : dil (P (n + 1)) = (MvPolynomial.C Polynomial.X * MvPolynomial.X 0 - MvPolynomial.X 1) *
      MvPolynomial.C (Polynomial.X ^ n) * P n := sec9_dil_prod n
  have hP : P (n + 1) = P n *
      (MvPolynomial.X 0 - MvPolynomial.C (Polynomial.X ^ n) * MvPolynomial.X 1) :=
    Finset.prod_range_succ _ _
  have h3 : (MvPolynomial.C (Polynomial.X - 1) : MvPolynomial (Fin 2) S) *
      MvPolynomial.C (qInt (n + 1)) = MvPolynomial.C Polynomial.X ^ (n + 1) - 1 := by
    rw [← map_mul, sec9_qInt_mul, map_sub, map_one, map_pow]
  rw [Nat.add_sub_cancel, h1, hP, map_pow]
  linear_combination (-(MvPolynomial.X 0 * P n)) * h3

-- TODO(later): Lemma 9.5.2 (p. 30): for a `p`-complete crystal as in Lemma 9.4.3, the
-- mixed diagonal evaluation `b_{ab} : M_b → M_a` over `R_p[1/p][h]/h^m`, horizontal for
-- the ordinary connections of Lemma 9.4.2, multiplicative in the frames, compatible
-- with `m`, and integral for `p > m + 1`. Needs `q`-crystals and the mixed envelopes.

/-! ### Proof of Theorem 9.4.1: arithmetic steps -/

section Sec9FactorialRegular

/-- In `ℤ[q]`, a nonzero integer is regular modulo `h^m`. -/
private theorem sec9_h_pow_colon (N : ℕ) (hN : N ≠ 0) (m : ℕ) (x : S)
    (hx : h ^ m ∣ (N : S) * x) : h ^ m ∣ x := by
  have hh : h = Polynomial.X - Polynomial.C (1 : ℤ) := by
    simp only [h, map_one]
  have hp : Prime h := hh ▸ Polynomial.prime_X_sub_C (1 : ℤ)
  refine hp.pow_dvd_of_dvd_mul_left m ?_ hx
  intro hd
  rw [hh, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_natCast] at hd
  exact hN (by exact_mod_cast hd)

/-- A nonzero integer is regular modulo `h^m` on every flat `ℤ[q]`-algebra. -/
private theorem sec9_flat_colon {A : Type} [CommRing A] [Algebra S A] [Module.Flat S A]
    (N : ℕ) (hN : N ≠ 0) (m : ℕ) (x : A)
    (hx : (N : A) * x ∈ (Ideal.span {algebraMap S A h}) ^ m) :
    x ∈ (Ideal.span {algebraMap S A h}) ^ m := by
  have hh : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hS : RingTheory.Sequence.IsWeaklyRegular S [h ^ m, (N : S)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨(IsRegular.of_ne_zero (pow_ne_zero m hh)).isSMulRegular, ?_⟩
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy ⊢
    obtain ⟨z, -, hz⟩ := hy
    obtain ⟨w, hw⟩ := sec9_h_pow_colon N hN m y ⟨z, by simpa only [smul_eq_mul] using hz.symm⟩
    exact ⟨w, Submodule.mem_top, hw.symm⟩
  have hA : RingTheory.Sequence.IsWeaklyRegular A ([h ^ m, (N : S)].map (algebraMap S A)) :=
    hS.of_flat
  rw [List.map_cons, List.map_singleton, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hA
  have h2 := (isSMulRegular_quotient_iff_mem_of_smul_mem ..).mp hA.2 x
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
  rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists] at h2
  obtain ⟨c, hc⟩ := hx
  obtain ⟨b, -, hb⟩ := h2 ⟨c, Submodule.mem_top, by
    rw [smul_eq_mul, smul_eq_mul, map_natCast, map_pow, ← hc]⟩
  exact ⟨b, by rw [← hb, smul_eq_mul, map_pow]⟩

/-- Regularity of a natural number on a quotient ring from the colon condition. -/
private theorem sec9_quot_regular {A : Type} [CommRing A] (J : Ideal A) (c : ℕ)
    (hc : ∀ x : A, (c : A) * x ∈ J → x ∈ J) : IsSMulRegular (A ⧸ J) ((c : ℕ) : A ⧸ J) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxy' : Ideal.Quotient.mk J ((c : A) * a) = Ideal.Quotient.mk J ((c : A) * b) := by
    rw [map_mul, map_mul, map_natCast]
    exact hxy
  rw [Ideal.Quotient.eq] at hxy' ⊢
  rw [← mul_sub] at hxy'
  exact hc _ hxy'

/-- The completed constant lift of an étale frame over `ℤ` is flat over `ℤ[q]`. -/
private theorem sec9_flat_hat {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    Module.Flat S Ah(R) := by
  have hR : Module.Flat ℤ R := by
    let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
    exact Module.Flat.trans ℤ (MvPolynomial (Fin d) ℤ) R
  have hSR : Module.Flat S (S ⊗[ℤ] R) := inferInstance
  have hno : IsNoetherianRing (S ⊗[ℤ] R) := by
    let : Algebra (MvPolynomial (Fin d) S) (S ⊗[ℤ] R) := F.lift.g.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin d) S) (S ⊗[ℤ] R) := F.lift.etale
    exact Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin d) S) _
  have hc : Module.Flat (S ⊗[ℤ] R) Ah(R) := AdicCompletion.flat_of_isNoetherian _
  exact Module.Flat.trans S (S ⊗[ℤ] R) Ah(R)

end Sec9FactorialRegular

/-- Paper: Complete proof of Theorem I.3.5.6.1, p. 110. The element `N = (m+1)!` is regular on
`A_m = R[h]/h^m`, because `R` is flat over `ℤ` (it is étale over `ℤ[x]`). -/
theorem factorial_regular {d : ℕ} {R : Type} [CommRing R] (_ : ZFrame d R) (m : ℕ) :
    IsSMulRegular Am(R, m) (((m + 1).factorial : ℕ) : Am(R, m)) := by
  rename_i F
  have hflat : Module.Flat S Ah(R) := sec9_flat_hat F
  exact sec9_quot_regular _ _ fun x hx =>
    sec9_flat_colon (m + 1).factorial (Nat.factorial_ne_zero _) m x hx

/-- Paper: Complete proof of Theorem I.3.5.6.1, p. 110. A prime dividing `(m+2)!` for the first time
satisfies `p > m + 1`, so the good-prime assertion of Lemma 9.5.2 applies to it. -/
theorem new_prime_large (p m : ℕ) (_ : p.Prime) (_ : p ∣ (m + 2).factorial)
    (_ : ¬ p ∣ (m + 1).factorial) : m + 1 < p := by
  rename_i hp h1 h2
  by_contra hlt
  rw [Nat.factorial_succ] at h1
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h3 | h3
  · have := Nat.le_of_dvd (Nat.succ_pos _) h3
    exact h2 (Nat.dvd_factorial hp.pos (by omega))
  · exact h2 h3

section Sec9FactorialMultiple

private theorem sec9_multiple_of_primewise {M : Type} [AddCommGroup M] (N : ℕ) :
    N ≠ 0 → ∀ x : M, (∀ p : ℕ, p.Prime → p ∣ N →
      ∃ y : M, ((p ^ (N.factorization p) : ℕ) : ℤ) • y = x) → ∃ y : M, (N : ℤ) • y = x := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ N
  · intro p n hp hn _ x hx
    obtain ⟨y, hy⟩ := hx p hp (dvd_pow_self p hn.ne')
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hy
    exact ⟨y, hy⟩
  · intro h
    exact absurd rfl h
  · intro _ x _
    exact ⟨x, by rw [Nat.cast_one, one_smul]⟩
  · intro a b ha hb hab iha ihb _ x hx
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    obtain ⟨ya, hya⟩ := iha ha0 x (fun p hp hpa => by
      obtain ⟨y, hy⟩ := hx p hp (hpa.mul_right b)
      have hpb : ¬ p ∣ b := fun hpb =>
        hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
      rw [Nat.factorization_mul_of_coprime hab, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpb, add_zero] at hy
      exact ⟨y, hy⟩)
    obtain ⟨yb, hyb⟩ := ihb hb0 x (fun p hp hpb => by
      obtain ⟨y, hy⟩ := hx p hp (hpb.mul_left a)
      have hpa : ¬ p ∣ a := fun hpa =>
        hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
      rw [Nat.factorization_mul_of_coprime hab, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpa, zero_add] at hy
      exact ⟨y, hy⟩)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    refine ⟨u • yb + v • ya, ?_⟩
    calc ((a * b : ℕ) : ℤ) • (u • yb + v • ya)
        = (u * (a : ℤ)) • ((b : ℤ) • yb) + (v * (b : ℤ)) • ((a : ℤ) • ya) := by
          rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, Nat.cast_mul]
          congr 2 <;> ring
      _ = x := by rw [hyb, hya, ← add_smul, huv, one_smul]

end Sec9FactorialMultiple

/-- Paper: Complete proof of Theorem I.3.5.6.1, p. 110. Membership in `n! M₀` can be tested modulo
`p^{v_p(n!)}` at the finitely many primes `p ∣ n!`. -/
theorem factorial_multiple_iff {M : Type} [AddCommGroup M] (n : ℕ) (x : M) :
    (∃ y : M, (n.factorial : ℤ) • y = x) ↔
      ∀ p : ℕ, p.Prime → p ∣ n.factorial →
        ∃ y : M, ((p ^ (n.factorial.factorization p) : ℕ) : ℤ) • y = x := by
  constructor
  · rintro ⟨y, rfl⟩ p _ _
    obtain ⟨c, hc⟩ := Nat.ordProj_dvd n.factorial p
    refine ⟨(c : ℤ) • y, ?_⟩
    rw [smul_smul, ← Nat.cast_mul, ← hc]
  · exact sec9_multiple_of_primewise n.factorial (Nat.factorial_ne_zero n) x

-- TODO(later): proof of Theorem 9.4.1 (p. 31): the Beauville–Laszlo gluing of finite
-- projective `A_m`-modules along `A_m → A_m[1/N]` and `A_m → ∏_{p ∣ N} R_p[h]/h^m`
-- ([BL], Stacks 0BP2, 0BP6), the gluing of the open and completed components, and the
-- passage to the inverse limit over `m`.

/-! ### Example 9.5.2 -/

section ScopeExample

variable {R : Type} [CommRing R]

/-- Paper: Complete Example I.3.5.7.4, p. 115. The operator `D(fe) = ∂_q(f)e + γ(f)e` on `M = R⟦h⟧e`,
i.e. `D(e) = e`, satisfies the twisted Leibniz rule. The manuscript takes `R = ℤ[x]`;
the construction works for any one-variable frame. -/
theorem expConnection_leibniz (F : ZFrame 1 R) (i : Fin 1) (f v : Ah(R)) :
    (F.lift.partialOp i).toAddMonoidHom (f • v) + (F.lift.shift i).toRingHom.toAddMonoidHom (f • v) =
      F.lift.partialOp i f • v + F.lift.shift i f •
        ((F.lift.partialOp i).toAddMonoidHom v + (F.lift.shift i).toRingHom.toAddMonoidHom v) := by
  have h1 := unit_leibniz F i f v
  have h2 : F.lift.shift i (f • v) = F.lift.shift i f • F.lift.shift i v := by
    rw [smul_eq_mul, smul_eq_mul, map_mul]
  change F.lift.partialOp i (f • v) + F.lift.shift i (f • v) =
    F.lift.partialOp i f • v + F.lift.shift i f • (F.lift.partialOp i v + F.lift.shift i v)
  rw [h1, h2, smul_add, add_assoc]

/-- Paper: Complete Example I.3.5.7.4, p. 115. The rank-one `q`-connection on `R⟦h⟧e` with
`D(e) = e`; in one variable integrability is automatic. -/
@[expose] def expConnection (F : ZFrame 1 R) : QConnection F Ah(R) where
  D i := (F.lift.partialOp i).toAddMonoidHom + (F.lift.shift i).toRingHom.toAddMonoidHom
  comm i j _ := by rw [Subsingleton.elim i j]
  leibniz := expConnection_leibniz F

/-- Paper: Complete Example I.3.5.7.4, p. 115. `D(e) = e`, so `D̄ᵏ(e) = e` for every `k`. -/
theorem expConnection_one (F : ZFrame 1 R) : (expConnection F).D 0 1 = 1 := by
  have h1 := unit_leibniz F 0 1 1
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, map_one (F.lift.shift 0), one_mul,
    left_eq_add] at h1
  change F.lift.partialOp 0 1 + F.lift.shift 0 1 = 1
  rw [h1, map_one, zero_add]

section Sec9ModHelpers

/-- The polynomial augmentation `S ⊗ R → R`, `q ↦ 1`. -/
private def sec9_augPoly (R : Type) [CommRing R] : S ⊗[ℤ] R →+* R :=
  (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
    (fun _ _ => Commute.all _ _)).toRingHom

private theorem sec9_augPoly_tmul (R : Type) [CommRing R] (s : S) (r : R) :
    sec9_augPoly R (s ⊗ₜ[ℤ] r) = Polynomial.aeval (1 : R) s * r := by
  simp only [sec9_augPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul, AlgHom.coe_id, id_eq]

private theorem sec9_augPoly_h (R : Type) [CommRing R] :
    sec9_augPoly R (algebraMap S (S ⊗[ℤ] R) h) = 0 := by
  rw [Algebra.TensorProduct.algebraMap_apply, sec9_augPoly_tmul]
  simp only [h, Algebra.algebraMap_self, RingHom.id_apply, map_sub, Polynomial.aeval_X, map_one,
    sub_self, zero_mul]

/-- The augmentation on the special fibre `(S ⊗ R)/h → R`. -/
private def sec9_augRed (R : Type) [CommRing R] : (S ⊗[ℤ] R) ⧸ hIdeal(S ⊗[ℤ] R) →+* R :=
  Ideal.Quotient.lift _ (sec9_augPoly R) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, sec9_augPoly_h, mul_zero])

private theorem sec9_augRed_mk (R : Type) [CommRing R] (a : S ⊗[ℤ] R) :
    sec9_augRed R (Ideal.Quotient.mk _ a) = sec9_augPoly R a :=
  Ideal.Quotient.lift_mk _ _ _

/-- The augmentation `hat(S ⊗ R) → R`: reduction modulo `h`, then `q ↦ 1`. -/
private def sec9_aug (R : Type) [CommRing R] : Ah(R) →+* R :=
  (sec9_augRed R).comp (AdicCompletion.evalOneₐ _).toRingHom

private theorem sec9_aug_apply (R : Type) [CommRing R] (a : Ah(R)) :
    sec9_aug R a = sec9_augRed R (AdicCompletion.evalOneₐ _ a) := rfl

private theorem sec9_evalOne_of (R : Type) [CommRing R] (a : S ⊗[ℤ] R) :
    AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) (algebraMap (S ⊗[ℤ] R) Ah(R) a) =
      Ideal.Quotient.mk _ a :=
  AdicCompletion.evalOneₐ_of _ a

private theorem sec9_aug_of (R : Type) [CommRing R] (a : S ⊗[ℤ] R) :
    sec9_aug R (algebraMap (S ⊗[ℤ] R) Ah(R) a) = sec9_augPoly R a := by
  rw [sec9_aug_apply, sec9_evalOne_of, sec9_augRed_mk]

private theorem sec9_aug_h (R : Type) [CommRing R] :
    sec9_aug R (algebraMap S Ah(R) h) = 0 := by
  rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R), sec9_aug_of, sec9_augPoly_h]

/-- Every element of `S ⊗ R` is congruent modulo `h` to `1 ⊗ r`, `r` its augmentation. -/
private theorem sec9_sub_augPoly_mem (R : Type) [CommRing R] (a : S ⊗[ℤ] R) :
    a - (1 : S) ⊗ₜ[ℤ] sec9_augPoly R a ∈ hIdeal(S ⊗[ℤ] R) := by
  induction a using TensorProduct.inductionOn with
  | tmul s r =>
    obtain ⟨g, hg⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := s)
    have h1 : Polynomial.aeval (1 : R) s = ((Polynomial.eval 1 s : ℤ) : R) := by
      have := Polynomial.aeval_algebraMap_apply (A := ℤ) R (1 : ℤ) s
      rw [map_one] at this
      rw [this, Polynomial.coe_aeval_eq_eval]
      rfl
    have h2 : (Polynomial.C (Polynomial.eval 1 s) : S) ⊗ₜ[ℤ] r =
        (1 : S) ⊗ₜ[ℤ] (((Polynomial.eval 1 s : ℤ) : R) * r) := by
      rw [← zsmul_eq_mul, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one,
        eq_intCast (Polynomial.C : ℤ →+* S)]
    have h3 : s ⊗ₜ[ℤ] r - (1 : S) ⊗ₜ[ℤ] sec9_augPoly R (s ⊗ₜ[ℤ] r) =
        algebraMap S (S ⊗[ℤ] R) h * (g ⊗ₜ[ℤ] r) := by
      rw [sec9_augPoly_tmul, h1, ← h2, ← TensorProduct.sub_tmul, hg,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [h, map_one, Algebra.algebraMap_self, RingHom.id_apply]
    rw [h3]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  | add a b ha hb =>
    have : a + b - (1 : S) ⊗ₜ[ℤ] sec9_augPoly R (a + b) =
        (a - (1 : S) ⊗ₜ[ℤ] sec9_augPoly R a) + (b - (1 : S) ⊗ₜ[ℤ] sec9_augPoly R b) := by
      rw [map_add, TensorProduct.tmul_add]
      abel
    rw [this]
    exact Ideal.add_mem _ ha hb

/-- Every element of `hat(S ⊗ R)` is its augmentation plus a multiple of `h`. -/
private theorem sec9_aug_decomp (R : Type) [CommRing R] (a : Ah(R)) :
    ∃ b : Ah(R), a = algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] sec9_aug R a) +
      algebraMap S Ah(R) h * b := by
  obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) a)
  have haug : sec9_aug R a = sec9_augPoly R a0 := by
    rw [sec9_aug_apply, ← ha0, sec9_augRed_mk]
  have hker : a - algebraMap (S ⊗[ℤ] R) Ah(R) a0 ∈
      RingHom.ker (AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R))).toRingHom := by
    rw [RingHom.mem_ker]
    change AdicCompletion.evalOneₐ _ (a - algebraMap (S ⊗[ℤ] R) Ah(R) a0) = 0
    rw [map_sub, sec9_evalOne_of, ha0, sub_self]
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _), Ideal.map_span,
    Set.image_singleton, ← IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R)] at hker
  obtain ⟨b1, hb1⟩ := Ideal.mem_span_singleton'.mp hker
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (sec9_sub_augPoly_mem R a0)
  refine ⟨algebraMap (S ⊗[ℤ] R) Ah(R) c + b1, ?_⟩
  have e1 : a = algebraMap (S ⊗[ℤ] R) Ah(R) a0 + b1 * algebraMap S Ah(R) h := by
    rw [hb1]; ring
  have e2 : a0 = (1 : S) ⊗ₜ[ℤ] sec9_augPoly R a0 + c * algebraMap S (S ⊗[ℤ] R) h := by
    rw [hc]; ring
  rw [haug, e1]
  conv_lhs => rw [e2]
  rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R)]
  ring

/-- A derivation of a quotient of `ℤ[x]` with `D x = 1` reduces to the derivative. -/
private theorem sec9_deriv_transport {Q : Type} [CommRing Q] (p : ℕ)
    (D : Derivation ℤ Q Q) (θ : Q →+* Polynomial (ZMod p))
    (χ : MvPolynomial (Fin 1) ℤ →+* Q) (hχ : Function.Surjective χ)
    (hD : D (χ (MvPolynomial.X 0)) = 1) (hθ : θ (χ (MvPolynomial.X 0)) = Polynomial.X) (y : Q) :
    θ (D y) = Polynomial.derivative (θ y) := by
  obtain ⟨q, rfl⟩ := hχ y
  induction q using MvPolynomial.induction_on with
  | C n =>
    have h1 : χ (MvPolynomial.C n) = (n : Q) := eq_intCast (χ.comp MvPolynomial.C) n
    have h2 : D (n : Q) = 0 := by
      have := D.map_algebraMap n
      rwa [eq_intCast] at this
    rw [h1, h2, map_zero, map_intCast θ, Polynomial.derivative_intCast]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ih =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hD, hθ, ih, Polynomial.derivative_X, map_one]
    ring

/-- Generic form of the reduction of the exponential connection modulo `(p, h)`. -/
private theorem sec9_expConnection_mod_gen {R : Type} [CommRing R] (F : ZFrame 1 R)
    (p : ℕ) (φ : R →+* Polynomial (ZMod p)) (hs : Function.Surjective φ)
    (hp : φ (p : R) = 0)
    (hk : ∀ r, φ r = 0 → ∃ r', r = (p : R) * r')
    (hx : φ (F.x (MvPolynomial.X 0)) = Polynomial.X) (hF : Function.Surjective F.x) :
    ∃ ρ : Ah(R) →+* Polynomial (ZMod p), Function.Surjective ρ ∧
      RingHom.ker ρ = Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} ∧
      ρ (F.lift.t 0) = Polynomial.X ∧
      ∀ v, ρ ((expConnection F).D 0 v) = Polynomial.derivative (ρ v) + ρ v := by
  have hρ (a : Ah(R)) : (φ.comp (sec9_aug R)) a = φ (sec9_aug R a) := rfl
  have ht : sec9_aug R (F.lift.t 0) = F.x (MvPolynomial.X 0) := by
    change sec9_aug _ (algebraMap _ _ (F.lift.g (MvPolynomial.X 0))) = _
    rw [ZFrame.lift_g_X, sec9_aug_of, sec9_augPoly_tmul, map_one, one_mul]
  have hinc (r : R) : sec9_aug R (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r)) = r := by
    rw [sec9_aug_of, sec9_augPoly_tmul, map_one, one_mul]
  refine ⟨φ.comp (sec9_aug R), ?_, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨r, rfl⟩ := hs f
    exact ⟨algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r), by rw [hρ, hinc]⟩
  · apply le_antisymm
    · intro a ha
      rw [RingHom.mem_ker, hρ] at ha
      obtain ⟨r', hr'⟩ := hk _ ha
      obtain ⟨b, hb⟩ := sec9_aug_decomp R a
      have e : algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] sec9_aug R a) =
          (p : Ah(R)) * algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r') := by
        rw [hr', ← nsmul_eq_mul, TensorProduct.tmul_smul, map_nsmul, nsmul_eq_mul]
      rw [hb, e]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl
      · change (φ.comp (sec9_aug R)) (p : Ah(R)) = 0
        rw [hρ, map_natCast, hp]
      · change (φ.comp (sec9_aug R)) (algebraMap S Ah(R) h) = 0
        rw [hρ, sec9_aug_h, map_zero]
  · rw [hρ, ht, hx]
  · intro v
    obtain ⟨D, hD, hDt⟩ := F.lift.reduced_partial 0
    have hval : (expConnection F).D 0 v = F.lift.partialOp 0 v + F.lift.shift 0 v := rfl
    let χ : MvPolynomial (Fin 1) ℤ →+* (S ⊗[ℤ] R) ⧸ hIdeal(S ⊗[ℤ] R) :=
      ((Ideal.Quotient.mk _).comp
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := S) (B := R)).toRingHom).comp
        F.x.toRingHom
    have hχ_apply (q : MvPolynomial (Fin 1) ℤ) :
        χ q = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[ℤ] F.x q) := rfl
    have hχ : Function.Surjective χ := by
      intro y
      obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨q, hq⟩ := hF (sec9_augPoly R a0)
      refine ⟨q, ?_⟩
      rw [hχ_apply, hq]
      exact (Ideal.Quotient.eq.mpr (sec9_sub_augPoly_mem R a0)).symm
    have hχX : χ (MvPolynomial.X 0) =
        AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) (F.lift.t 0) := by
      change _ = AdicCompletion.evalOneₐ _ (algebraMap _ _ (F.lift.g (MvPolynomial.X 0)))
      rw [ZFrame.lift_g_X, sec9_evalOne_of, hχ_apply]
    have hDχ : D (χ (MvPolynomial.X 0)) = 1 := by
      rw [hχX, hDt 0, ite_eq_left rfl]
    have hθχ : (φ.comp (sec9_augRed R)) (χ (MvPolynomial.X 0)) = Polynomial.X := by
      rw [hχ_apply]
      change φ (sec9_augRed R (Ideal.Quotient.mk _ _)) = _
      rw [sec9_augRed_mk, sec9_augPoly_tmul, map_one, one_mul, hx]
    have key := sec9_deriv_transport p D (φ.comp (sec9_augRed R)) χ hχ hDχ hθχ
      (AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) v)
    have e1 : (φ.comp (sec9_aug R)) (F.lift.partialOp 0 v) =
        Polynomial.derivative ((φ.comp (sec9_aug R)) v) := by
      rw [hρ, hρ, sec9_aug_apply, sec9_aug_apply, ← hD]
      exact key
    have e2 : (φ.comp (sec9_aug R)) (F.lift.shift 0 v) = (φ.comp (sec9_aug R)) v := by
      rw [hρ, hρ, sec9_aug_apply, sec9_aug_apply, F.lift.shift_mod_h]
    rw [hval, map_add, e1, e2]

/-- The identification `𝔽_p[x₀] ≃ 𝔽_p[x]`. -/
private def sec9_polyEquiv (p : ℕ) : MvPolynomial (Fin 1) (ZMod p) ≃ₐ[ZMod p] Polynomial (ZMod p) :=
  (MvPolynomial.finSuccEquiv (ZMod p) 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv (ZMod p) (Fin 0)))

private theorem sec9_polyEquiv_X (p : ℕ) :
    sec9_polyEquiv p (MvPolynomial.X 0) = Polynomial.X := by
  simp only [sec9_polyEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact Polynomial.map_X _

/-- The reduction `ℤ[x] → 𝔽_p[x]` on the one-variable polynomial frame. -/
private def sec9_redPoly (p : ℕ) : MvPolynomial (Fin 1) ℤ →+* Polynomial (ZMod p) :=
  (sec9_polyEquiv p).toRingEquiv.toRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p)))

private theorem sec9_redPoly_apply (p : ℕ) (q : MvPolynomial (Fin 1) ℤ) :
    sec9_redPoly p q = sec9_polyEquiv p (MvPolynomial.map (Int.castRingHom (ZMod p)) q) := rfl

private theorem sec9_redPoly_X (p : ℕ) :
    sec9_redPoly p (MvPolynomial.X 0) = Polynomial.X := by
  rw [sec9_redPoly_apply, MvPolynomial.map_X, sec9_polyEquiv_X]

private theorem sec9_redPoly_surjective (p : ℕ) : Function.Surjective (sec9_redPoly p) := by
  intro f
  obtain ⟨g, rfl⟩ := (sec9_polyEquiv p).surjective f
  obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
    (ZMod.intCast_surjective) g
  exact ⟨q, rfl⟩

private theorem sec9_redPoly_ker (p : ℕ) (r : MvPolynomial (Fin 1) ℤ)
    (hr : sec9_redPoly p r = 0) : ∃ r', r = (p : MvPolynomial (Fin 1) ℤ) * r' := by
  rw [sec9_redPoly_apply, EmbeddingLike.map_eq_zero_iff] at hr
  have hmem : r ∈ RingHom.ker (MvPolynomial.map (σ := Fin 1) (Int.castRingHom (ZMod p))) := hr
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  rw [← hc, mul_comm, map_natCast]

end Sec9ModHelpers

section Sec9ScopeHelpers

/-- A ring map to a nonzero ring killing `c` and `e` shows `1 ∉ (c, e) • ⊤`. -/
private theorem sec9_one_not_mem {A K : Type} [CommRing A] [CommRing K] [Nontrivial K]
    (g : A →+* K) (c e : A) (hc : g c = 0) (he : g e = 0) :
    (1 : A) ∉ Ideal.span {c, e} • (⊤ : Submodule A A) := by
  intro hmem
  rw [smul_eq_mul, Ideal.mul_top] at hmem
  have hle : Ideal.span {c, e} ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hc
    · exact he
  have h1 : g 1 = 0 := hle hmem
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Every iterate of `D` on the generator of the exponential connection is the generator. -/
private theorem sec9_exp_iterate_one {R : Type} [CommRing R] (F : ZFrame 1 R) (k : ℕ) :
    (⇑((expConnection F).D 0))^[k] 1 = 1 :=
  Function.iterate_fixed (expConnection_one F) k

/-- The iterates of `D` on the generator avoid `(c, h) • ⊤` whenever `c` dies in a nonzero
quotient of `R` under the augmentation. -/
private theorem sec9_exp_iterate_not_mem {R K : Type} [CommRing R] [CommRing K] [Nontrivial K]
    (F : ZFrame 1 R) (φ : R →+* K) (c : Ah(R)) (hc : φ (sec9_aug R c) = 0) (k : ℕ) :
    (⇑((expConnection F).D 0))^[k] 1 ∉
      Ideal.span {c, algebraMap S Ah(R) h} • (⊤ : Submodule Ah(R) Ah(R)) := by
  rw [sec9_exp_iterate_one]
  refine sec9_one_not_mem (φ.comp (sec9_aug R)) c _ hc ?_
  rw [RingHom.comp_apply, sec9_aug_h, map_zero]

/-- Natural-number version: `(n, h) • ⊤` is avoided when `n` dies in a nonzero quotient. -/
private theorem sec9_exp_iterate_not_mem_nat {R K : Type} [CommRing R] [CommRing K] [Nontrivial K]
    (F : ZFrame 1 R) (φ : R →+* K) (n : ℕ) (hn : (n : K) = 0) (k : ℕ) :
    (⇑((expConnection F).D 0))^[k] 1 ∉
      Ideal.span {((n : ℕ) : Ah(R)), algebraMap S Ah(R) h} • (⊤ : Submodule Ah(R) Ah(R)) := by
  refine sec9_exp_iterate_not_mem F φ _ ?_ k
  rw [map_natCast, map_natCast]
  exact hn

/-- Numeral version at `2`. -/
private theorem sec9_exp_iterate_not_mem_two {R K : Type} [CommRing R] [CommRing K] [Nontrivial K]
    (F : ZFrame 1 R) (φ : R →+* K) (h2 : (2 : K) = 0) (k : ℕ) :
    (⇑((expConnection F).D 0))^[k] 1 ∉
      Ideal.span {(2 : Ah(R)), algebraMap S Ah(R) h} • (⊤ : Submodule Ah(R) Ah(R)) := by
  refine sec9_exp_iterate_not_mem F φ _ ?_ k
  rw [map_ofNat, map_ofNat]
  exact h2

/-- Reduction `ℤ[x] → 𝔽₂`, `x ↦ 0`. -/
private def sec9_modTwo : MvPolynomial (Fin 1) ℤ →+* ZMod 2 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) (fun _ => 0)

end Sec9ScopeHelpers

/-- Paper: Complete Example I.3.5.7.4, p. 115. On `R = ℤ[x]` the module `R⟦h⟧e` with `D(e) = e`
fails (9.4.1) already for `n = 2`; it lies in Scholze's original Conjecture 7.5 but
outside `𝒬_x(R)`. -/
theorem expConnection_not_quasiNilpotent :
    ¬ (expConnection (ZFrame.polynomial 1)).QuasiNilpotent := by
  intro hq
  obtain ⟨K, hK⟩ := hq 1 0 2 one_le_two
  exact sec9_exp_iterate_not_mem_nat (ZFrame.polynomial 1) sec9_modTwo (Nat.factorial 2)
    (by decide) K (hK K le_rfl)

/-- Paper: Complete Example I.3.5.7.4, p. 115. The restricted power of `∂_x` on `𝔽_p[x]` vanishes:
every product of `p` successive integers is divisible by `p`. -/
theorem derivative_pow_char (p : ℕ) [Fact p.Prime] :
    (Polynomial.derivative : Module.End (ZMod p) (Polynomial (ZMod p))) ^ p = 0 := by
  refine LinearMap.ext fun f => ?_
  rw [pow_apply_eq_iterate, ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    LinearMap.zero_apply]
  have h0 : ((p.factorial : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), h0, zero_smul]

/-- Paper: Complete Example I.3.5.7.4, p. 115. The `p`-curvature of the reduced connection
`∂_x + 1` on `𝔽_p[x]e` is the identity: `ψ_p(∂_x) = (∂_x + 1)^p - ∇_{∂_x^{[p]}} = id`,
with `∂_x^{[p]} = 0`. -/
theorem pCurvature_exp (p : ℕ) [Fact p.Prime] :
    ((Polynomial.derivative : Module.End (ZMod p) (Polynomial (ZMod p))) + 1) ^ p = 1 := by
  have := sec9_charP_end p
  rw [add_pow_char_of_commute (p := p) (h := Commute.one_right _), derivative_pow_char, one_pow, zero_add]

end ScopeExample

/-- Paper: Complete Example I.3.5.7.4, p. 115 (`n = 2`). For the connection `D(e) = e` on the
polynomial frame of `ℤ[x]`, every iterate `Dᵏ(1)` is `1`, which is not in
`(2, h) Ah(R)`; so (9.4.1) fails at `n = 2` for this very connection. -/
theorem expConnection_two :
    let R := MvPolynomial (Fin 1) ℤ
    let C := expConnection (ZFrame.polynomial 1)
    ∀ k : ℕ, (⇑(C.D 0))^[k] 1 ∉
      Ideal.span {(2 : Ah(R)), algebraMap S Ah(R) h} • (⊤ : Submodule Ah(R) Ah(R)) := by
  intro R C k
  exact sec9_exp_iterate_not_mem_two (ZFrame.polynomial 1) sec9_modTwo (by decide) k

/-- Paper: Complete Example I.3.5.7.4, p. 115. The reduction of `R⟦h⟧` modulo `(p, h)` for
`R = ℤ[x]` is `𝔽_p[x]`, with `x ↦ x`; under it `γ` becomes the identity and `∂_q`
becomes `∂_x`, so the connection `D(e) = e` of `expConnection` reduces to `∂_x + 1`
(whose `p`-curvature is computed by `derivative_pow_char` and `pCurvature_exp`). -/
theorem expConnection_mod (p : ℕ) [Fact p.Prime] :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    ∃ ρ : Ah(R) →+* Polynomial (ZMod p), Function.Surjective ρ ∧
      RingHom.ker ρ = Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} ∧
      ρ (F.lift.t 0) = Polynomial.X ∧
      ∀ v, ρ ((expConnection F).D 0 v) = Polynomial.derivative (ρ v) + ρ v := by
  intro R F
  refine sec9_expConnection_mod_gen (ZFrame.polynomial 1) p (sec9_redPoly p)
    (sec9_redPoly_surjective p) ?_ (sec9_redPoly_ker p) (sec9_redPoly_X p)
    (fun y => ⟨y, rfl⟩)
  rw [map_natCast]
  exact CharP.cast_eq_zero _ p

end Masullo.ADII.Scholze
