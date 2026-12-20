module

public import Masullo.AppendixA.CanonicalFunctor.TranslationBasis
import Masullo.AppendixA.CanonicalFunctor.GraphOperations_Imports

/-! Complete, Appendix A.

ADI v1, §7.2 "Frobenius, change of parameter and the Tate generator", pp. 88–89 (TeX lines
6243–6332): Definition 7.2.1 (`def:i7-semilinear`), Lemma 7.2.2 (`lem:i7-graph-frobenius`) and
Lemma 7.2.3 (`lem:i7-graph-parameter`) with its proof (display (7.2.4)). Proposition 7.2.4,
Definition 7.2.5 and Lemmas 7.2.6–7.2.7 are in `Sec7c2`. Conventions are in the header of `Sec7a`.

Displays: (7.2.1) `eq:i7-substitutions`, (7.2.2) `eq:i7-graph-frobenius`, (7.2.3)
`eq:i7-graph-parameter`, (7.2.4) `eq:i7-parameter-unit`.

Conventions (whole file).
* The constant graphs of Lemmas 7.2.2 and 7.2.3 are the primewise entries of the presentations
  `ZPres` of `Sec7a` (equations independent of `q`). The Frobenius `φ(b) = bᵖ + pδb` on
  `E_{p,m}(P, I)` and the substitution `s_a` on `E_p(P, I)` are characterized residue by residue,
  respectively by their values on `q` and the variables (`param_spec`).
* Lemma 7.2.3 is stated on the complete entries `E_p(P, I)` (`completeComplex`), with the maps of
  presentations `completeMap` (signed minors, as `primeMap`) and the external products `completeExt`
  (as `primeExt`), and descends to every precision `hᵐ` (`envParam_prec`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame qPow)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### Definition 7.2.1: the substitutions -/

section Substitutions

/-- Paper: Complete Definition A.7.2.1, p. 573, display (A.7.2.1). The Laurent polynomial
`[a]_u = (uᵃ − 1)/(u − 1)` in an invertible variable `u`: `1 + u + ⋯ + u^{a−1}` for `a ≥ 0` and
`−(u^{−1} + ⋯ + u^{a})` for `a < 0`. -/
@[expose] def qIntLaurent (a : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ a then ∑ k ∈ Finset.range a.toNat, LaurentPolynomial.T (k : ℤ)
  else -∑ k ∈ Finset.range (-a).toNat, LaurentPolynomial.T (-((k : ℤ) + 1))

/-- Paper: Complete Definition A.7.2.1, p. 573, display (A.7.2.1). Characterizing identity
`(u − 1) [a]_u = uᵃ − 1`. -/
theorem qIntLaurent_spec (a : ℤ) :
    (LaurentPolynomial.T 1 - 1) * qIntLaurent a = LaurentPolynomial.T a - 1 := by
  unfold qIntLaurent
  split_ifs with ha
  · rw [Finset.mul_sum]
    have hterm (k : ℕ) :
        (LaurentPolynomial.T (R := ℤ) 1 - 1) * LaurentPolynomial.T (k : ℤ) =
          LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) - LaurentPolynomial.T (k : ℤ) := by
      rw [sub_mul, one_mul, ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one, add_comm]
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ LaurentPolynomial.T (R := ℤ) (k : ℤ)),
      Nat.cast_zero, LaurentPolynomial.T_zero, Int.toNat_of_nonneg ha]
  · rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hterm (k : ℕ) :
        -((LaurentPolynomial.T (R := ℤ) 1 - 1) * LaurentPolynomial.T (-((k : ℤ) + 1))) =
          LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)) - LaurentPolynomial.T (-(k : ℤ)) := by
      rw [sub_mul, one_mul, ← LaurentPolynomial.T_add, neg_sub]
      congr 2; ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ LaurentPolynomial.T (R := ℤ) (-(k : ℤ))),
      Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero]
    have hna : -((-a).toNat : ℤ) = a := by
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
    rw [hna]

/-- Paper: Complete Definition A.7.2.1, p. 573, display (A.7.2.1). The evaluation of `[a]_u` at a unit `u` of a
ring (in particular at an invertible operator). -/
@[expose] def qIntOp {M : Type*} [Ring M] (a : ℤ) (u : Mˣ) : M :=
  if 0 ≤ a then ∑ k ∈ Finset.range a.toNat, ((u ^ k : Mˣ) : M)
  else -∑ k ∈ Finset.range (-a).toNat, ((u ^ (-((k : ℤ) + 1)) : Mˣ) : M)

/-- Paper: Complete Definition A.7.2.1, p. 573, display (A.7.2.1). The Frobenius substitution on the parameters
of a constant graph over `S`: `φ(q) = qᵖ`, `φ(xᵢ) = xᵢᵖ`. -/
@[expose] def frobSubst (p e : ℕ) : P[e] →+* P[e] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.expand ℤ p).toRingHom)
    fun i ↦ MvPolynomial.X i ^ p

/-- Paper: Complete Definition A.7.2.1, p. 573, display (A.7.2.1). The change of parameter `s_a(q) = qᵃ`,
`s_a(xᵢ) = xᵢ` on the parameters of a constant graph over `S`, for `a ≥ 1`. For negative `a` the
substitution is taken on completions, where `q = 1 + h` is a unit (`qPow` on `Ŝ`, and
`exists_envParam` on `E_p`). -/
@[expose] def paramSubst (a e : ℕ) : P[e] →+* P[e] :=
  MvPolynomial.map (Polynomial.expand ℤ a).toRingHom

/-- Paper: Complete Definition A.7.2.1, p. 573. The two substitutions on the parameters: `φ(q) = qᵖ`,
`φ(xᵢ) = xᵢᵖ`, `s_a(q) = qᵃ`, `s_a(xᵢ) = xᵢ`. -/
theorem substitutions_spec (p a e : ℕ) (i : Fin e) :
    frobSubst p e (MvPolynomial.C Polynomial.X) = MvPolynomial.C (Polynomial.X ^ p) ∧
      frobSubst p e (MvPolynomial.X i) = MvPolynomial.X i ^ p ∧
      paramSubst a e (MvPolynomial.C Polynomial.X) = MvPolynomial.C (Polynomial.X ^ a) ∧
      paramSubst a e (MvPolynomial.X i) = MvPolynomial.X i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [frobSubst, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.expand_X]
  · simp only [frobSubst, MvPolynomial.eval₂Hom_X']
  · simp only [paramSubst, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.expand_X]
  · simp only [paramSubst, MvPolynomial.map_X]

/-- Paper: Complete Definition A.7.2.1, p. 573 ("For `p ∤ a` the expressions below are taken on the
`(p, h)`-completed graph. The negative powers of `q` are defined there since `q = 1 + h` is a
unit"). On `Ŝ` the change of parameter for any integer `a` is `qPow a` (`q ↦ qᵃ`), and it is the
polynomial substitution for `a ≥ 0`. -/
theorem qPow_paramSubst (a : ℕ) (s : S) :
    qPow (a : ℤ) (algebraMap S Sh s) = algebraMap S Sh (Polynomial.expand ℤ a s) := by
  have hhom : (qPow (a : ℤ)).comp (algebraMap S Sh) =
      (algebraMap S Sh).comp (Polynomial.expand ℤ a).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro n
      have hC : (Polynomial.C n : S) = (n : S) := eq_intCast Polynomial.C n
      simp only [hC, map_intCast]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.expand_X, map_pow]
      obtain ⟨hq, hqX⟩ := Masullo.ADII.Scholze.qPow_X (a : ℤ)
      rw [hqX, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  exact RingHom.congr_fun hhom s

end Substitutions

/-! ### Lemma 7.2.2: Frobenius on the primewise complex -/

section Frobenius

variable (p : Nat.Primes) (m : ℕ)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)
local notation "Ploc[" e "]" => Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)

section Sec7cFrobHelpers

private theorem sec7c_locFrob_eq (p : Nat.Primes) (e : ℕ) (x : Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) :
    (toricAmbient p e).localizationFrobenius p x =
      x ^ (p : ℕ) + (p : Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) *
        ((toricAmbient p e).localizationDelta p).delta x := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let := (toricAmbient p e).localizationDelta p
  have h1 := TauCeti.DeltaRing.frobenius_sub_pow (p := (p : ℕ)) x
  have h2 : TauCeti.DeltaRing.frobenius (p : ℕ)
      (Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) =
      (toricAmbient p e).localizationFrobenius p :=
    TauCeti.DeltaRing.frobenius_ofFrobeniusLift _ _ _
  rw [h2] at h1
  linear_combination h1

private theorem sec7c_locFrob_mem (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    (x : Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p))
    (hx : x ∈ envelopeAlg p I) :
    (toricAmbient p e).localizationFrobenius p x ∈ envelopeAlg p I := by
  rw [sec7c_locFrob_eq]
  exact Subalgebra.add_mem _ (Subalgebra.pow_mem _ hx _)
    (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (delta_mem_envelopeAlg p I x hx))

private def sec7c_frobAlg (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p))) :
    envelopeAlg p I →+* envelopeAlg p I :=
  ((toricAmbient p e).localizationFrobenius p).restrict
    (envelopeAlg p I).toSubring (envelopeAlg p I).toSubring (sec7c_locFrob_mem p I)

private theorem sec7c_frobAlg_coe (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (y : envelopeAlg p I) :
    ((sec7c_frobAlg p I y : envelopeAlg p I) :
        Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) =
      (y : Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) ^ (p : ℕ) +
        (p : Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) *
          ((toricAmbient p e).localizationDelta p).delta (y : _) :=
  sec7c_locFrob_eq p e (y : _)

private theorem sec7c_locFrob_algebraMap (p : Nat.Primes) (e : ℕ) (a : MvPolynomial (Fin e) (Sp p)) :
    (toricAmbient p e).localizationFrobenius p (algebraMap (MvPolynomial (Fin e) (Sp p)) _ a) =
      algebraMap (MvPolynomial (Fin e) (Sp p)) _ ((toricAmbient p e).lambda.adams (p : ℕ) a) := by
  rw [ADII.Ambient.localizationFrobenius]
  erw [IsLocalization.map_eq]
  rw [ADII.Ambient.frobenius_deltaRing]

private theorem sec7c_frobAlg_algebraMap_P (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (a : MvPolynomial (Fin e) (Sp p)) :
    sec7c_frobAlg p I (algebraMap _ (envelopeAlg p I) a) =
      algebraMap _ (envelopeAlg p I) ((toricAmbient p e).lambda.adams (p : ℕ) a) :=
  Subtype.ext (sec7c_locFrob_algebraMap p e a)

private theorem sec7c_frobAlg_algebraMap_S (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (s : S) :
    sec7c_frobAlg p I (algebraMap S (envelopeAlg p I) s) =
      algebraMap S (envelopeAlg p I) (Polynomial.expand ℤ (p : ℕ) s) := by
  have hhom : (sec7c_frobAlg p I).comp (algebraMap S (envelopeAlg p I)) =
      (algebraMap S (envelopeAlg p I)).comp (Polynomial.expand ℤ (p : ℕ)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro n
      have hC : (Polynomial.C n : S) = (n : S) := eq_intCast Polynomial.C n
      simp only [hC, map_intCast]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.expand_X, map_pow]
      rw [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I),
        sec7c_frobAlg_algebraMap_P, (toricAmbient p e).adams_q (p : ℕ) p.property.ne_zero,
        map_pow]
  exact RingHom.congr_fun hhom s

private theorem sec7c_frobAlg_X (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) :
    sec7c_frobAlg p I (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) ^ (p : ℕ) := by
  rw [sec7c_frobAlg_algebraMap_P, (toricAmbient_isLine p e i).adams_eq_pow p.property.ne_zero, map_pow]

private theorem sec7c_expand_h (p : Nat.Primes) :
    Polynomial.expand ℤ (p : ℕ) h = h * qInt (p : ℕ) := by
  have h1 : Polynomial.expand ℤ (p : ℕ) h = Polynomial.X ^ (p : ℕ) - 1 := by
    simp only [ADII.h, map_sub, Polynomial.expand_X, map_one]
  rw [h1, h_mul_qInt p, ADII.h, add_sub_cancel]

private theorem sec7c_frobAlg_h (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) :
    sec7c_frobAlg p I (algebraMap S (envelopeAlg p I) h) =
      algebraMap S (envelopeAlg p I) h * algebraMap S (envelopeAlg p I) (qInt (p : ℕ)) := by
  rw [sec7c_frobAlg_algebraMap_S, sec7c_expand_h, map_mul]

private theorem sec7c_frobAlg_rect (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (a m : ℕ) :
    rectIdeal p (envelopeAlg p I) a m ≤
      (rectIdeal p (envelopeAlg p I) a m).comap (sec7c_frobAlg p I) := by
  rw [rectIdeal, Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · simp only [SetLike.mem_coe, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · simp only [SetLike.mem_coe, Ideal.mem_comap, map_pow, sec7c_frobAlg_h, mul_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

end Sec7cFrobHelpers

/-- Paper: Complete proof of Lemma A.7.2.2, p. 573 ("we use the endomorphism `φ(b) = bᵖ + pδb` of the algebra
in §4.1"). The Frobenius of `E_{p,m}(P, I)`: the unique ring endomorphism acting on every residue
`E^{a,m}` by `φ(b) = bᵖ + pδb` (it preserves `(pᵃ, hᵐ)` since `φ(h) = h [p]_q`). -/
theorem exists_envFrob {e : ℕ} (I : Ideal Pₚ[e]) :
    ∃! φ : envelopeHPrec p I m →+* envelopeHPrec p I m,
      ∀ (x : envelopeHPrec p I m) (a : ℕ) (y z : envelopeAlg p I),
        x.val a = Ideal.Quotient.mk _ y →
        (z : Ploc[e]) = (y : Ploc[e]) ^ (p : ℕ) +
          (p : Ploc[e]) * ((toricAmbient p e).localizationDelta p).delta (y : Ploc[e]) →
        (φ x).val a = Ideal.Quotient.mk _ z := by
  let φ : envelopeHPrec p I m →+* envelopeHPrec p I m :=
    (rectSystem p (envelopeAlg p I) m).map (rectSystem p (envelopeAlg p I) m) (sec7c_frobAlg p I)
      id monotone_id (fun a ↦ sec7c_frobAlg_rect p I a m)
  have hφ : ∀ (x : envelopeHPrec p I m) (a : ℕ) (y z : envelopeAlg p I),
      x.val a = Ideal.Quotient.mk _ y →
      (z : Ploc[e]) = (y : Ploc[e]) ^ (p : ℕ) +
        (p : Ploc[e]) * ((toricAmbient p e).localizationDelta p).delta (y : Ploc[e]) →
      (φ x).val a = Ideal.Quotient.mk _ z := by
    intro x a y z hy hz
    have hzy : z = sec7c_frobAlg p I y := Subtype.ext (hz.trans (sec7c_frobAlg_coe p I y).symm)
    subst hzy
    show Ideal.quotientMap _ (sec7c_frobAlg p I) _ (x.val a) = _
    rw [hy]
    rfl
  refine ⟨φ, hφ, fun φ' hφ' ↦ RingHom.ext fun x ↦ Subtype.ext (funext fun a ↦ ?_)⟩
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  exact (hφ' x a y (sec7c_frobAlg p I y) hy.symm (sec7c_frobAlg_coe p I y)).trans
    (hφ x a y (sec7c_frobAlg p I y) hy.symm (sec7c_frobAlg_coe p I y)).symm

/-- Paper: Complete Lemma A.7.2.2, p. 573. The Frobenius `φ` of `E_{p,m}(P, I)`. -/
def envFrob {e : ℕ} (I : Ideal Pₚ[e]) : envelopeHPrec p I m →+* envelopeHPrec p I m :=
  (exists_envFrob p m I).exists.choose

/-- Paper: Complete Lemma A.7.2.2, p. 573. `envFrob` acts residue by residue by `bᵖ + pδb`. -/
theorem envFrob_spec {e : ℕ} (I : Ideal Pₚ[e]) (x : envelopeHPrec p I m) (a : ℕ)
    (y z : envelopeAlg p I) (hy : x.val a = Ideal.Quotient.mk _ y)
    (hz : (z : Ploc[e]) = (y : Ploc[e]) ^ (p : ℕ) +
      (p : Ploc[e]) * ((toricAmbient p e).localizationDelta p).delta (y : Ploc[e])) :
    (envFrob p m I x).val a = Ideal.Quotient.mk _ z :=
  (exists_envFrob p m I).exists.choose_spec x a y z hy hz

/-- Paper: Complete Lemma A.7.2.2, p. 573. The image of the variable `x_j` in `E_{p,m}(P, I)`. -/
@[expose] def envX {e : ℕ} (I : Ideal Pₚ[e]) (j : Fin e) : envelopeHPrec p I m :=
  (rectSystem p (envelopeAlg p I) m).of (algebraMap Pₚ[e] (envelopeAlg p I) (MvPolynomial.X j))

/-- Paper: Complete Lemma A.7.2.2, p. 573, display (A.7.2.2). The coefficient `d_p^{|J|} ∏_{j ∈ J} x_j^{p−1}` of the
Frobenius on the symbol `dx_J`, `d_p = [p]_q`. -/
@[expose] def frobCoeff (P : ZPres) (r : ℕ) (J : Fin r ↪o Fin P.n) : envelopeHPrec p (P.idealAt p) m :=
  algebraMap S _ (qInt (p : ℕ)) ^ r * ∏ k : Fin r, envX p m (P.idealAt p) (J k) ^ ((p : ℕ) - 1)

/-- Paper: Complete Lemma A.7.2.2, p. 573, display (A.7.2.2). The Frobenius on the degree-`r` term of the primewise
entry of a constant presentation,
`b dx_J ↦ d_p^{|J|} (∏_{j ∈ J} x_j^{p−1}) φ(b) dx_J`, `d_p = [p]_q`. -/
@[expose] def graphFrob (P : ZPres) (r : ℕ) :
    ((Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) →+
      ((Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) :=
  AddMonoidHom.mk' (fun ω J ↦ frobCoeff p m P r J * envFrob p m (P.idealAt p) (ω J))
    fun ω ω' ↦ funext fun J ↦
      (congrArg (fun t ↦ frobCoeff p m P r J * t)
        ((envFrob p m (P.idealAt p)).map_add (ω J) (ω' J))).trans (mul_add _ _ _)

section Sec7cGraphFrobHelpers

private theorem sec7c_envFrob_of (p : Nat.Primes) (m : ℕ) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (y : envelopeAlg p I) :
    envFrob p m I ((rectSystem p (envelopeAlg p I) m).of y) =
      (rectSystem p (envelopeAlg p I) m).of (sec7c_frobAlg p I y) :=
  Subtype.ext (funext fun a ↦
    envFrob_spec p m I _ a y (sec7c_frobAlg p I y) rfl (sec7c_frobAlg_coe p I y))

private theorem sec7c_envFrob_algebraMap_S (p : Nat.Primes) (m : ℕ) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (s : S) :
    envFrob p m I (algebraMap S (envelopeHPrec p I m) s) =
      algebraMap S (envelopeHPrec p I m) (Polynomial.expand ℤ (p : ℕ) s) := by
  change envFrob p m I ((rectSystem p (envelopeAlg p I) m).of (algebraMap S _ s)) =
    (rectSystem p (envelopeAlg p I) m).of (algebraMap S _ (Polynomial.expand ℤ (p : ℕ) s))
  rw [sec7c_envFrob_of, sec7c_frobAlg_algebraMap_S]

private theorem sec7c_primeToDenoms_le (p : Nat.Primes) : primeToDenoms p ≤ nonZeroDivisors S := by
  rw [primeToDenoms, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
  intro n hn
  refine mem_nonZeroDivisors_of_ne_zero ?_
  simp only [Int.coe_castRingHom, ne_eq, Int.cast_eq_zero]
  rintro rfl
  exact hn (dvd_zero _)

private theorem sec7c_isDomain_Sp (p : Nat.Primes) : IsDomain (Sp p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := primeToDenoms p) (Sp p)
    (sec7c_primeToDenoms_le p)

private theorem sec7c_ploc_cancel_hX (p : Nat.Primes) {e : ℕ} (i : Fin e)
    {x y : Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)}
    (hxy : algebraMap (MvPolynomial (Fin e) (Sp p)) _
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i) * x =
      algebraMap (MvPolynomial (Fin e) (Sp p)) _
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i) * y) : x = y := by
  have : IsDomain (Sp p) := sec7c_isDomain_Sp p
  have hne : algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i ≠ 0 := by
    refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero i)
    rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
      map_eq_zero_iff _ (IsLocalization.injective _ (sec7c_primeToDenoms_le p))]
    simpa [ADII.h] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  by_cases h0 : (0 : MvPolynomial (Fin e) (Sp p)) ∈ (toricAmbient p e).denoms p
  · have : Unique (Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) :=
      IsLocalization.uniqueOfZeroMem h0
    exact Subsingleton.elim _ _
  · have hM : (toricAmbient p e).denoms p ≤ nonZeroDivisors (MvPolynomial (Fin e) (Sp p)) :=
      fun m hm ↦ mem_nonZeroDivisors_of_ne_zero (fun h ↦ h0 (h ▸ hm))
    have := IsLocalization.isDomain_localization hM
    have hne' : algebraMap (MvPolynomial (Fin e) (Sp p))
        (Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p))
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i) ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective _ hM)).mpr hne
    exact mul_left_cancel₀ hne' hxy

private theorem sec7c_adamsHom_algebraMap_S (p : Nat.Primes) {e : ℕ} (t : S) :
    (toricAmbient p e).special.adamsRingHom p.property.ne_zero (algebraMap S _ t) =
      algebraMap S (MvPolynomial (Fin e) (Sp p)) (Polynomial.expand ℤ (p : ℕ) t) := by
  have hhom : ((toricAmbient p e).special.adamsRingHom p.property.ne_zero).comp
      (algebraMap S (MvPolynomial (Fin e) (Sp p))) =
      (algebraMap S (MvPolynomial (Fin e) (Sp p))).comp (Polynomial.expand ℤ (p : ℕ)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro n
      have hC : (Polynomial.C n : S) = (n : S) := eq_intCast Polynomial.C n
      simp only [hC, map_intCast]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.expand_X, map_pow, (toricAmbient p e).special.coe_adamsRingHom,
        (toricAmbient p e).adams_q (p : ℕ) p.property.ne_zero]
  exact RingHom.congr_fun hhom t

private theorem sec7c_locScaling_algebraMap (p : Nat.Primes) {e : ℕ} (i : Fin e)
    (b : MvPolynomial (Fin e) (Sp p)) :
    locScaling p i (algebraMap (MvPolynomial (Fin e) (Sp p))
        (Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) b) =
      algebraMap (MvPolynomial (Fin e) (Sp p))
        (Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) (scaling p i b) :=
  IsLocalization.map_eq _ _

private theorem sec7c_locScaling_frob (p : Nat.Primes) {e : ℕ} (i : Fin e)
    (x : Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) :
    locScaling p i ((toricAmbient p e).localizationFrobenius p x) =
      (toricAmbient p e).localizationFrobenius p (locScaling p i x) := by
  have hadams : RingHom.comp (scaling p i).toRingHom
        ((toricAmbient p e).special.adamsRingHom p.property.ne_zero) =
      RingHom.comp ((toricAmbient p e).special.adamsRingHom p.property.ne_zero)
        (scaling p i).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · have hF : (RingHom.comp (scaling p i).toRingHom
            ((toricAmbient p e).special.adamsRingHom p.property.ne_zero)).comp MvPolynomial.C =
          (RingHom.comp ((toricAmbient p e).special.adamsRingHom p.property.ne_zero)
            (scaling p i).toRingHom).comp MvPolynomial.C := by
        refine IsLocalization.ringHom_ext (primeToDenoms p) (RingHom.ext fun t ↦ ?_)
        have hsc (u : S) : scaling p i (algebraMap S (MvPolynomial (Fin e) (Sp p)) u) =
            algebraMap S (MvPolynomial (Fin e) (Sp p)) u := by
          rw [IsScalarTower.algebraMap_apply S (Sp p), AlgHom.commutes]
        change scaling p i ((toricAmbient p e).special.adamsRingHom p.property.ne_zero
            (algebraMap S _ t)) =
          (toricAmbient p e).special.adamsRingHom p.property.ne_zero
            (scaling p i (algebraMap S _ t))
        rw [sec7c_adamsHom_algebraMap_S, hsc, hsc, sec7c_adamsHom_algebraMap_S]
      exact RingHom.congr_fun hF r
    · have hX (k : Fin e) : (toricAmbient p e).special.adamsRingHom p.property.ne_zero
          (MvPolynomial.X k) = MvPolynomial.X k ^ (p : ℕ) := by
        rw [(toricAmbient p e).special.coe_adamsRingHom]
        exact (toricAmbient_isLine p e k).adams_eq_pow p.property.ne_zero
      change scaling p i ((toricAmbient p e).special.adamsRingHom p.property.ne_zero
          (MvPolynomial.X j)) =
        (toricAmbient p e).special.adamsRingHom p.property.ne_zero
          (scaling p i (MvPolynomial.X j))
      rw [hX j, map_pow, scaling, MvPolynomial.aeval_X]
      split_ifs
      · rw [map_mul, sec7c_adamsHom_algebraMap_S, Polynomial.expand_X, map_pow, hX j, mul_pow]
      · rw [hX j]
  have hloc : (locScaling p i).comp ((toricAmbient p e).localizationFrobenius p) =
      ((toricAmbient p e).localizationFrobenius p).comp (locScaling p i) := by
    refine IsLocalization.ringHom_ext ((toricAmbient p e).denoms p) (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, sec7c_locScaling_algebraMap, sec7c_locFrob_algebraMap,
      ← (toricAmbient p e).special.coe_adamsRingHom p.property.ne_zero]
    exact congrArg (algebraMap _ _) (RingHom.congr_fun hadams a)
  exact RingHom.congr_fun hloc x

private theorem sec7c_jackson_frobAlg (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (b : envelopeAlg p I) :
    jackson p I i (sec7c_frobAlg p I b) =
      algebraMap S (envelopeAlg p I) (qInt (p : ℕ)) *
        algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) ^ ((p : ℕ) - 1) *
        sec7c_frobAlg p I (jackson p I i b) := by
  apply Subtype.ext
  apply sec7c_ploc_cancel_hX p i
  rw [jackson_spec]
  have hcoe (y : envelopeAlg p I) :
      ((sec7c_frobAlg p I y : envelopeAlg p I) :
        Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) =
      (toricAmbient p e).localizationFrobenius p (y : _) := rfl
  rw [hcoe b, sec7c_locScaling_frob, ← map_sub, ← jackson_spec p I i b, map_mul]
  have hfa : (toricAmbient p e).localizationFrobenius p
      (algebraMap (MvPolynomial (Fin e) (Sp p)) _ (algebraMap S (MvPolynomial (Fin e) (Sp p)) h)) =
      algebraMap (MvPolynomial (Fin e) (Sp p)) _ (algebraMap S _ h) *
      algebraMap (MvPolynomial (Fin e) (Sp p)) _ (algebraMap S _ (qInt (p : ℕ))) := by
    rw [sec7c_locFrob_algebraMap, ← (toricAmbient p e).special.coe_adamsRingHom p.property.ne_zero,
      sec7c_adamsHom_algebraMap_S, sec7c_expand_h, map_mul, map_mul]
  have hfb : (toricAmbient p e).localizationFrobenius p
      (algebraMap (MvPolynomial (Fin e) (Sp p)) _ (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin e) (Sp p)) _ (MvPolynomial.X i) ^ (p : ℕ) := by
    rw [sec7c_locFrob_algebraMap, (toricAmbient_isLine p e i).adams_eq_pow p.property.ne_zero, map_pow]
  have h1 : (toricAmbient p e).localizationFrobenius p
      (algebraMap (MvPolynomial (Fin e) (Sp p)) _
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin e) (Sp p)) _
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i) *
      (algebraMap (MvPolynomial (Fin e) (Sp p)) _
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt (p : ℕ))) *
       algebraMap (MvPolynomial (Fin e) (Sp p)) _ (MvPolynomial.X i) ^ ((p : ℕ) - 1)) := by
    have hp : (p : ℕ) - 1 + 1 = (p : ℕ) := Nat.sub_add_cancel p.property.one_le
    have hpow : (algebraMap (MvPolynomial (Fin e) (Sp p))
        (Localization (Masullo.ADII.Ambient.denoms (toricAmbient p e) p)) (MvPolynomial.X i)) ^ (p : ℕ) =
        algebraMap (MvPolynomial (Fin e) (Sp p)) _ (MvPolynomial.X i) *
        algebraMap (MvPolynomial (Fin e) (Sp p)) _ (MvPolynomial.X i) ^ ((p : ℕ) - 1) := by
      rw [← pow_succ', hp]
    rw [map_mul, map_mul, hfa, hfb, hpow, mul_mul_mul_comm]
  rw [h1, mul_assoc]
  rfl

private theorem sec7c_jacksonHPrec_envFrob (p : Nat.Primes) (m : ℕ) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (b : envelopeHPrec p I m) :
    jacksonHPrec p I m i (envFrob p m I b) =
      algebraMap S (envelopeHPrec p I m) (qInt (p : ℕ)) * envX p m I i ^ ((p : ℕ) - 1) *
        envFrob p m I (jacksonHPrec p I m i b) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b.val a)
  have hf : (envFrob p m I b).val a = Ideal.Quotient.mk _ (sec7c_frobAlg p I y) :=
    envFrob_spec p m I b a y (sec7c_frobAlg p I y) hy.symm (sec7c_frobAlg_coe p I y)
  have hj : (jacksonHPrec p I m i b).val a = Ideal.Quotient.mk _ (jackson p I i y) :=
    jacksonHPrec_spec p I m i b a y hy.symm
  rw [jacksonHPrec_spec p I m i _ a _ hf, sec7c_jackson_frobAlg]
  have hfj : (envFrob p m I (jacksonHPrec p I m i b)).val a =
      Ideal.Quotient.mk _ (sec7c_frobAlg p I (jackson p I i y)) :=
    envFrob_spec p m I _ a _ _ hj (sec7c_frobAlg_coe p I _)
  show Ideal.Quotient.mk _ _ =
    (algebraMap S (envelopeHPrec p I m) (qInt (p : ℕ))).val a * (envX p m I i).val a ^ ((p : ℕ) - 1) *
      (envFrob p m I (jacksonHPrec p I m i b)).val a
  rw [hfj]
  simp only [map_mul, map_pow]
  rfl

private def sec7c_frobCoeffAlg (p : Nat.Primes) (P : ZPres) (r : ℕ) (J : Fin r ↪o Fin P.n) :
    envelopeAlg p (P.idealAt p) :=
  algebraMap S _ (qInt (p : ℕ)) ^ r *
    ∏ k : Fin r, algebraMap (MvPolynomial (Fin P.n) (Sp p)) _ (MvPolynomial.X (J k)) ^ ((p : ℕ) - 1)

private theorem sec7c_of_frobCoeffAlg (p : Nat.Primes) (m : ℕ) (P : ZPres) (r : ℕ)
    (J : Fin r ↪o Fin P.n) :
    (rectSystem p (envelopeAlg p (P.idealAt p)) m).of (sec7c_frobCoeffAlg p P r J) =
      frobCoeff p m P r J := by
  simp only [sec7c_frobCoeffAlg, frobCoeff, envX, map_mul, map_pow, map_prod]
  rfl

private theorem sec7c_locScaling_frobCoeffAlg (p : Nat.Primes) (P : ZPres) (r : ℕ)
    (J : Fin r ↪o Fin P.n) (i : Fin P.n) (hi : i ∉ Set.range J) :
    locScaling p i (sec7c_frobCoeffAlg p P r J :
        Localization (Masullo.ADII.Ambient.denoms (toricAmbient p P.n) p)) =
      (sec7c_frobCoeffAlg p P r J : _) := by
  have hscS (t : S) : locScaling p i (algebraMap (MvPolynomial (Fin P.n) (Sp p)) _
      (algebraMap S (MvPolynomial (Fin P.n) (Sp p)) t)) =
      algebraMap (MvPolynomial (Fin P.n) (Sp p)) _ (algebraMap S _ t) := by
    rw [sec7c_locScaling_algebraMap]
    congr 1
    rw [IsScalarTower.algebraMap_apply S (Sp p), AlgHom.commutes]
  have hscX (k : Fin r) : locScaling p i (algebraMap (MvPolynomial (Fin P.n) (Sp p)) _
      (MvPolynomial.X (J k))) =
      algebraMap (MvPolynomial (Fin P.n) (Sp p)) _ (MvPolynomial.X (J k)) := by
    rw [sec7c_locScaling_algebraMap]
    congr 1
    have hne : J k ≠ i := fun h ↦ hi ⟨k, h⟩
    simp only [scaling, MvPolynomial.aeval_X, hne, ↓reduceIte]
  have hcoe : (sec7c_frobCoeffAlg p P r J :
      Localization (Masullo.ADII.Ambient.denoms (toricAmbient p P.n) p)) =
      algebraMap (MvPolynomial (Fin P.n) (Sp p)) _ (algebraMap S _ (qInt (p : ℕ))) ^ r *
        ∏ k : Fin r, algebraMap (MvPolynomial (Fin P.n) (Sp p)) _ (MvPolynomial.X (J k)) ^ ((p : ℕ) - 1) := by
    change (envelopeAlg p (P.idealAt p)).val (sec7c_frobCoeffAlg p P r J) = _
    simp only [sec7c_frobCoeffAlg, map_mul, map_pow, map_prod]
    rfl
  rw [hcoe, map_mul, map_pow, hscS, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_pow, hscX]

private theorem sec7c_jacksonHPrec_mul_frobCoeff (p : Nat.Primes) (m : ℕ) (P : ZPres) (r : ℕ)
    (J : Fin r ↪o Fin P.n) (i : Fin P.n) (hi : i ∉ Set.range J)
    (b : envelopeHPrec p (P.idealAt p) m) :
    jacksonHPrec p (P.idealAt p) m i (frobCoeff p m P r J * b) =
      frobCoeff p m P r J * jacksonHPrec p (P.idealAt p) m i b := by
  have halg (y : envelopeAlg p (P.idealAt p)) :
      jackson p (P.idealAt p) i (sec7c_frobCoeffAlg p P r J * y) =
        sec7c_frobCoeffAlg p P r J * jackson p (P.idealAt p) i y := by
    apply Subtype.ext
    apply sec7c_ploc_cancel_hX p i
    rw [jackson_spec, Subalgebra.coe_mul, map_mul, sec7c_locScaling_frobCoeffAlg p P r J i hi,
      ← mul_sub, ← jackson_spec]
    simp only [Subalgebra.coe_mul]
    rw [mul_left_comm]
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b.val a)
  have hfc : (frobCoeff p m P r J).val a = Ideal.Quotient.mk _ (sec7c_frobCoeffAlg p P r J) :=
    congrArg (fun z : envelopeHPrec p (P.idealAt p) m ↦ z.val a) (sec7c_of_frobCoeffAlg p m P r J).symm
  have h1 : (frobCoeff p m P r J * b).val a =
      Ideal.Quotient.mk _ (sec7c_frobCoeffAlg p P r J * y) := by
    change (frobCoeff p m P r J).val a * b.val a = _
    rw [hfc, ← hy, map_mul]
  rw [jacksonHPrec_spec p (P.idealAt p) m i _ a _ h1, halg, map_mul]
  change _ = (frobCoeff p m P r J).val a * (jacksonHPrec p (P.idealAt p) m i b).val a
  rw [hfc, jacksonHPrec_spec p (P.idealAt p) m i b a y hy.symm]

private theorem sec7c_frobCoeff_succAbove (p : Nat.Primes) (m : ℕ) (P : ZPres) (r : ℕ)
    (I : Fin (r + 1) ↪o Fin P.n) (j : Fin (r + 1)) :
    frobCoeff p m P r (j.succAboveOrderEmb.trans I) *
      (algebraMap S _ (qInt (p : ℕ)) * envX p m (P.idealAt p) (I j) ^ ((p : ℕ) - 1)) =
      frobCoeff p m P (r + 1) I := by
  simp only [frobCoeff]
  have hprod := Fin.prod_univ_succAbove
    (fun k : Fin (r + 1) ↦ envX p m (P.idealAt p) (I k) ^ ((p : ℕ) - 1)) j
  simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply]
  rw [pow_succ, mul_mul_mul_comm, mul_comm _ (envX p m (P.idealAt p) (I j) ^ ((p : ℕ) - 1)), hprod]

private theorem sec7c_envelopeAlgMap_frobAlg (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p)))
    (y : envelopeAlg p I) :
    envelopeAlgMap p I ι I' hI (sec7c_frobAlg p I y) =
      sec7c_frobAlg p I' (envelopeAlgMap p I ι I' hI y) := by
  apply Subtype.ext
  have h1 := (envelopeAlgMap_delta p I ι I' hI (sec7c_frobAlg p I y)).1
  have h2 := envelopeAlgMap_delta p I ι I' hI y
  rw [h1, sec7c_frobAlg_coe, sec7c_frobAlg_coe, map_add, map_pow, map_mul, map_natCast, h2.1, h2.2]

private theorem sec7c_envelopeHPrecMap_envFrob (p : Nat.Primes) (m : ℕ) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p)))
    (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I' hI m (envFrob p m I x) =
      envFrob p m I' (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  have hf : (envFrob p m I x).val a = Ideal.Quotient.mk _ (sec7c_frobAlg p I y) :=
    envFrob_spec p m I x a y (sec7c_frobAlg p I y) hy.symm (sec7c_frobAlg_coe p I y)
  have hm : (envelopeHPrecMap p I ι I' hI m x).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
    show Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _ (x.val a) = _
    rw [← hy]
    rfl
  have hfm : (envelopeHPrecMap p I ι I' hI m (envFrob p m I x)).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI (sec7c_frobAlg p I y)) := by
    show Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _ ((envFrob p m I x).val a) = _
    rw [hf]
    rfl
  rw [hfm, envFrob_spec p m I' _ a _ _ hm (sec7c_frobAlg_coe p I' _),
    sec7c_envelopeAlgMap_frobAlg]

private theorem sec7c_envelopeHPrecMap_envX (p : Nat.Primes) (m : ℕ) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p)))
    (j : Fin e) :
    envelopeHPrecMap p I ι I' hI m (envX p m I j) = envX p m I' (ι j) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  have h1 : (envelopeHPrecMap p I ι I' hI m (envX p m I j)).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI
        (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X j))) := rfl
  rw [h1, envelopeAlgMap_algebraMap, MvPolynomial.rename_X]
  rfl

private theorem sec7c_envelopeHPrecMap_algebraMap_S (p : Nat.Primes) (m : ℕ) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p)))
    (s : S) :
    envelopeHPrecMap p I ι I' hI m (algebraMap S _ s) = algebraMap S _ s := by
  refine Subtype.ext (funext fun a ↦ ?_)
  have h1 : (envelopeHPrecMap p I ι I' hI m (algebraMap S _ s)).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI (algebraMap S (envelopeAlg p I) s)) := rfl
  have hS : envelopeAlgMap p I ι I' hI (algebraMap S (envelopeAlg p I) s) =
      algebraMap S (envelopeAlg p I') s := by
    rw [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)),
      envelopeAlgMap_algebraMap, MvPolynomial.algebraMap_apply, MvPolynomial.rename_C,
      ← MvPolynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e') (Sp p))]
  rw [h1, hS]
  rfl

private theorem sec7c_det_intCast {r n n' : ℕ} (v : Fin n ↪ Fin n')
    (J : Fin r ↪o Fin n) (K : Fin r ↪o Fin n') :
    ∃ d : ℤ, (Matrix.of fun i j : Fin r ↦ if K i = v (J j) then (1 : S) else 0).det = (d : S) := by
  refine ⟨(Matrix.of fun i j : Fin r ↦ if K i = v (J j) then (1 : ℤ) else 0).det, ?_⟩
  change _ = Int.castRingHom S _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp only [map_one, map_zero]

private theorem sec7c_exists_perm_of_det_ne_zero {r n n' : ℕ} (v : Fin n ↪ Fin n')
    (J : Fin r ↪o Fin n) (K : Fin r ↪o Fin n')
    (hd : (Matrix.of fun i j : Fin r ↦ if K i = v (J j) then (1 : S) else 0).det ≠ 0) :
    ∃ σ : Fin r ≃ Fin r, ∀ k : Fin r, v (J k) = K (σ k) := by
  have hex : ∀ k : Fin r, ∃ i : Fin r, K i = v (J k) := by
    intro k
    by_contra h
    exact hd (Matrix.det_eq_zero_of_column_eq_zero k fun i ↦ by
      have hi : K i ≠ v (J k) := fun heq ↦ h ⟨i, heq⟩
      simp only [Matrix.of_apply, hi, ↓reduceIte])
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    exact J.injective (v.injective ((hf a).symm.trans ((congrArg K hab).trans (hf b))))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun k ↦ (hf k).symm⟩

private theorem sec7c_decomp {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (ω : α → M) : ω = ∑ J : α, fun I ↦ if I = J then ω J else 0 := by
  funext I
  rw [Finset.sum_apply, Finset.sum_eq_single I]
  · simp only [↓reduceIte]
  · intro J _ hJI
    simp only [Ne.symm hJI, ↓reduceIte]
  · intro hI
    exact (hI (Finset.mem_univ I)).elim

private theorem sec7c_jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (r : ℕ) (ω : (Fin r ↪o Fin k) → A) (I : Fin (r + 1) ↪o Fin k) :
    ADII.jacksonDifferential D r ω I =
      ∑ j : Fin (r + 1), ((-1 : ℤ) ^ j.val) • D (I j) (ω (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem sec7c_ringHom_map_sum {ι A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (s : Finset ι) (g : ι → A) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, f.map_zero]
  | @insert a s has ih => simp only [Finset.sum_insert has, f.map_add, ih]

private theorem sec7c_addHom_map_sum {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (s : Finset ι) (g : ι → A) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum f g s

end Sec7cGraphFrobHelpers

/-- Paper: Complete Lemma A.7.2.2, p. 573 ("the following map is a natural `φ`-semilinear cochain map"), with its
proof (`∇ᵢφ(b) = d_p xᵢ^{p−1} φ(∇ᵢb)`). The Frobenius (7.2.2) commutes with the Jackson differentials
of the primewise entry. -/
theorem graphFrob_cochain (P : ZPres) (r : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) :
    ADII.jacksonDifferential (jacksonHPrec p (P.idealAt p) m) r (graphFrob p m P r ω) =
      graphFrob p m P (r + 1) (ADII.jacksonDifferential (jacksonHPrec p (P.idealAt p) m) r ω) := by
  funext I
  rw [sec7c_jd_apply]
  change _ = frobCoeff p m P (r + 1) I * envFrob p m (P.idealAt p)
    (ADII.jacksonDifferential (jacksonHPrec p (P.idealAt p) m) r ω I)
  rw [sec7c_jd_apply]
  rw [show envFrob p m (P.idealAt p) _ = ∑ j : Fin (r + 1), envFrob p m (P.idealAt p) _ from
    sec7c_addHom_map_sum (envFrob p m (P.idealAt p)).toAddMonoidHom Finset.univ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : I j ∉ Set.range (j.succAboveOrderEmb.trans I) := by
    rintro ⟨a, ha⟩
    exact Fin.succAbove_ne j a (I.injective ha)
  change ((-1 : ℤ) ^ j.val) • jacksonHPrec p (P.idealAt p) m (I j)
      (frobCoeff p m P r (j.succAboveOrderEmb.trans I) *
        envFrob p m (P.idealAt p) (ω (j.succAboveOrderEmb.trans I))) = _
  rw [sec7c_jacksonHPrec_mul_frobCoeff p m P r (j.succAboveOrderEmb.trans I) (I j) hi,
    sec7c_jacksonHPrec_envFrob, zsmul_eq_mul, zsmul_eq_mul,
    (envFrob p m (P.idealAt p)).map_mul, map_intCast,
    ← mul_assoc (frobCoeff p m P r (j.succAboveOrderEmb.trans I)),
    sec7c_frobCoeff_succAbove p m P r I j, mul_left_comm]

/-- Paper: Complete Lemma A.7.2.2, p. 573. The Frobenius (A.7.2.2) is semilinear for `q ↦ qᵖ`. -/
theorem graphFrob_semilinear (P : ZPres) (r : ℕ) (s : S)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) :
    graphFrob p m P r (s • ω) = Polynomial.expand ℤ (p : ℕ) s • graphFrob p m P r ω := by
  funext J
  change frobCoeff p m P r J * envFrob p m (P.idealAt p) (s • ω J) =
    Polynomial.expand ℤ (p : ℕ) s • (frobCoeff p m P r J * envFrob p m (P.idealAt p) (ω J))
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, sec7c_envFrob_algebraMap_S, mul_left_comm]

/-- Paper: Complete proof of Lemma A.7.2.2, p. 573 ("The formula commutes with every inclusion of graph
factors"). The Frobenius (7.2.2) is natural for the arrows of presentations. -/
theorem graphFrob_natural {P P' : ZPres} (f : P ⟶ P') (r : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) :
    ((primeMap p m f).f r).hom (graphFrob p m P r ω) =
      graphFrob p m P' r (((primeMap p m f).f r).hom ω) := by
  classical
  have hsingle (J : Fin r ↪o Fin P.n) (b : envelopeHPrec p (P.idealAt p) m) :
      ((primeMap p m f).f r).hom (graphFrob p m P r (fun I ↦ if I = J then b else 0)) =
        graphFrob p m P' r (((primeMap p m f).f r).hom (fun I ↦ if I = J then b else 0)) := by
    have hgf : graphFrob p m P r (fun I ↦ if I = J then b else 0) =
        fun I ↦ if I = J then frobCoeff p m P r J * envFrob p m (P.idealAt p) b else 0 := by
      funext I
      simp only [graphFrob, AddMonoidHom.mk'_apply]
      split_ifs with hIJ
      · subst hIJ; rfl
      · rw [map_zero, mul_zero]
    rw [hgf]
    funext K
    rw [primeMap_spec p m f r J K]
    simp only [graphFrob, AddMonoidHom.mk'_apply]
    rw [primeMap_spec p m f r J K]
    set detS : S := (Matrix.of fun i j : Fin r ↦ if K i = f.vars (J j) then (1 : S) else 0).det
    by_cases hdet : detS = 0
    · simp only [hdet, zero_smul, map_zero, mul_zero]
    · obtain ⟨d, hd⟩ := sec7c_det_intCast f.vars J K
      change detS = (d : S) at hd
      obtain ⟨σ, hσ⟩ := sec7c_exists_perm_of_det_ne_zero f.vars J K hdet
      have hcoeff : envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m (frobCoeff p m P r J) =
          frobCoeff p m P' r K := by
        simp only [frobCoeff, map_mul, map_pow, map_prod,
          sec7c_envelopeHPrecMap_algebraMap_S, sec7c_envelopeHPrecMap_envX]
        congr 1
        simp_rw [hσ]
        exact Equiv.prod_comp σ (fun k : Fin r ↦ envX p m (P'.idealAt p) (K k) ^ ((p : ℕ) - 1))
      have hsmul (x : envelopeHPrec p (P'.idealAt p) m) :
          detS • x = (d : envelopeHPrec p (P'.idealAt p) m) * x := by
        rw [Algebra.smul_def, hd, map_intCast]
      rw [map_mul, hcoeff, sec7c_envelopeHPrecMap_envFrob, hsmul, hsmul, map_mul, map_intCast,
        mul_left_comm]
  let φ : ((Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) →+
      ((Fin r ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) :=
    ((primeMap p m f).f r).hom.toAddMonoidHom
  change φ (graphFrob p m P r ω) = graphFrob p m P' r (φ ω)
  conv_lhs => rw [sec7c_decomp ω]
  conv_rhs => rw [sec7c_decomp ω]
  rw [sec7c_addHom_map_sum (graphFrob p m P r), sec7c_addHom_map_sum φ,
    sec7c_addHom_map_sum φ, sec7c_addHom_map_sum (graphFrob p m P' r)]
  refine Finset.sum_congr rfl fun J _ ↦ hsingle J (ω J)

/-- Paper: Complete Lemma A.7.2.2, p. 573 ("and preserves external products"), with its proof ("for two disjoint
lists the coefficients multiply, the exterior symbols concatenate, and the factor
`d_p^{|J|} ∏ x_j^{p−1}` is the product of the corresponding factors"). -/
theorem graphFrob_ext (P P' : ZPres) (r s : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
    (η : (Fin s ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) :
    graphFrob p m (P.tensor P') (r + s) (primeExt p m P P' r s ω η) =
      primeExt p m P P' r s (graphFrob p m P r ω) (graphFrob p m P' s η) := by
  funext W
  let I'' : Ideal (MvPolynomial (Fin (P.n + P'.n)) (Sp p)) := (P.tensor P').idealAt p
  let ι₁ : envelopeHPrec p (P.idealAt p) m →+* envelopeHPrec p I'' m :=
    envelopeHPrecMap p (P.idealAt p) (Fin.castAddEmb P'.n) I'' (idealAt_le_tensor_left p P P') m
  let ι₂ : envelopeHPrec p (P'.idealAt p) m →+* envelopeHPrec p I'' m :=
    envelopeHPrecMap p (P'.idealAt p) (Fin.natAddEmb P.n) I'' (idealAt_le_tensor_right p P P') m
  let W' : Fin (r + s) ↪o Fin (P.n + P'.n) := W
  change (algebraMap S (envelopeHPrec p I'' m) (qInt (p : ℕ)) ^ (r + s) *
      ∏ k : Fin (r + s), envX p m I'' (W' k) ^ ((p : ℕ) - 1)) *
      envFrob p m I'' (extFormFun ι₁ ι₂ ω η W') =
    extFormFun ι₁ ι₂ (graphFrob p m P r ω) (graphFrob p m P' s η) W'
  simp only [extFormFun]
  split_ifs with hW
  · set U := hW.choose.1
    set V := hW.choose.2
    have hUV : concatEmb U V = W' := hW.choose_spec
    have hcoeff :
        (algebraMap S (envelopeHPrec p I'' m) (qInt (p : ℕ)) ^ (r + s) *
          ∏ k : Fin (r + s), envX p m I'' (W' k) ^ ((p : ℕ) - 1)) =
        ι₁ (frobCoeff p m P r U) * ι₂ (frobCoeff p m P' s V) := by
      rw [← hUV]
      simp only [frobCoeff, map_mul, map_pow, map_prod]
      have h1S : ι₁ (algebraMap S _ (qInt (p : ℕ))) = algebraMap S (envelopeHPrec p I'' m) (qInt (p : ℕ)) :=
        sec7c_envelopeHPrecMap_algebraMap_S p m (P.idealAt p) (Fin.castAddEmb P'.n) I''
          (idealAt_le_tensor_left p P P') (qInt (p : ℕ))
      have h2S : ι₂ (algebraMap S _ (qInt (p : ℕ))) = algebraMap S (envelopeHPrec p I'' m) (qInt (p : ℕ)) :=
        sec7c_envelopeHPrecMap_algebraMap_S p m (P'.idealAt p) (Fin.natAddEmb P.n) I''
          (idealAt_le_tensor_right p P P') (qInt (p : ℕ))
      have h1X (k : Fin r) : ι₁ (envX p m (P.idealAt p) (U k)) =
          envX p m I'' (Fin.castAddEmb P'.n (U k)) :=
        sec7c_envelopeHPrecMap_envX p m (P.idealAt p) (Fin.castAddEmb P'.n) I''
          (idealAt_le_tensor_left p P P') (U k)
      have h2X (k : Fin s) : ι₂ (envX p m (P'.idealAt p) (V k)) =
          envX p m I'' (Fin.natAddEmb P.n (V k)) :=
        sec7c_envelopeHPrecMap_envX p m (P'.idealAt p) (Fin.natAddEmb P.n) I''
          (idealAt_le_tensor_right p P P') (V k)
      simp_rw [h1S, h2S, h1X, h2X]
      rw [pow_add, Fin.prod_univ_add]
      have hleft (k : Fin r) :
          (concatEmb U V) (Fin.castAdd s k) = Fin.castAddEmb P'.n (U k) := by
        show Fin.addCases (motive := fun _ ↦ Fin (P.n + P'.n))
          (fun i ↦ Fin.castAdd P'.n (U i)) (fun j ↦ Fin.natAdd P.n (V j)) (Fin.castAdd s k) = _
        rw [Fin.addCases_left]; rfl
      have hright (k : Fin s) :
          (concatEmb U V) (Fin.natAdd r k) = Fin.natAddEmb P.n (V k) := by
        show Fin.addCases (motive := fun _ ↦ Fin (P.n + P'.n))
          (fun i ↦ Fin.castAdd P'.n (U i)) (fun j ↦ Fin.natAdd P.n (V j)) (Fin.natAdd r k) = _
        rw [Fin.addCases_right]; rfl
      simp_rw [hleft, hright]
      exact mul_mul_mul_comm _ _ _ _
    have hf1 : envFrob p m I'' (ι₁ (ω U)) = ι₁ (envFrob p m (P.idealAt p) (ω U)) :=
      (sec7c_envelopeHPrecMap_envFrob p m (P.idealAt p) (Fin.castAddEmb P'.n) I''
        (idealAt_le_tensor_left p P P') (ω U)).symm
    have hf2 : envFrob p m I'' (ι₂ (η V)) = ι₂ (envFrob p m (P'.idealAt p) (η V)) :=
      (sec7c_envelopeHPrecMap_envFrob p m (P'.idealAt p) (Fin.natAddEmb P.n) I''
        (idealAt_le_tensor_right p P P') (η V)).symm
    rw [map_mul, hf1, hf2, hcoeff]
    simp only [graphFrob, AddMonoidHom.mk'_apply, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  · rw [map_zero, mul_zero]

end Frobenius

/-! ### Lemma 7.2.3: change of parameter on a primewise graph -/

section Parameter

variable (p : Nat.Primes)

/-- Paper: Complete Lemma A.7.2.3, p. 574. The image of the variable `x_j` in `E_p(P, I)`. -/
@[expose] def envCX (P : ZPres) (j : Fin P.n) : envelopeComplete p (P.idealAt p) :=
  (diagSystem p (envelopeAlg p (P.idealAt p))).of
    (algebraMap (MvPolynomial (Fin P.n) (Sp p)) (envelopeAlg p (P.idealAt p)) (MvPolynomial.X j))

section Sec7cParamUnitHelpers

private theorem sec7c_isUnit_systemLimit {A : Type*} [CommRing A] (F : System A)
    (x : F.limit) (hx : ∀ n, IsUnit (x.val n)) : IsUnit x := by
  let u : ∀ n, (A ⧸ F.level n)ˣ := fun n ↦ (hx n).unit
  have hu : ∀ n, ((u n : (A ⧸ F.level n)ˣ) : A ⧸ F.level n) = x.val n := fun n ↦ (hx n).unit_spec
  have hcompat : ∀ n, F.step n (((u (n + 1))⁻¹ : (A ⧸ F.level (n + 1))ˣ) : A ⧸ F.level (n + 1)) =
      (((u n)⁻¹ : (A ⧸ F.level n)ˣ) : A ⧸ F.level n) := by
    intro n
    have hstep : F.step n ((u (n + 1) : _) : A ⧸ F.level (n + 1)) = ((u n : _) : A ⧸ F.level n) := by
      rw [hu, hu]
      exact F.compat x (Nat.le_succ n)
    have h1 : F.step n (((u (n + 1))⁻¹ : _) : A ⧸ F.level (n + 1)) * ((u n : _) : A ⧸ F.level n) = 1 := by
      rw [← hstep, ← (F.step n).map_mul, Units.inv_mul, (F.step n).map_one]
    calc F.step n (((u (n + 1))⁻¹ : _) : A ⧸ F.level (n + 1))
        = F.step n (((u (n + 1))⁻¹ : _) : A ⧸ F.level (n + 1)) * ((u n : _) : A ⧸ F.level n) *
            (((u n)⁻¹ : _) : A ⧸ F.level n) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (((u n)⁻¹ : _) : A ⧸ F.level n) := by rw [h1, one_mul]
  let y : F.limit := ⟨fun n ↦ (((u n)⁻¹ : (A ⧸ F.level n)ˣ) : A ⧸ F.level n), by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    exact hcompat⟩
  refine isUnit_iff_exists_inv.mpr ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
  show x.val n * (((u n)⁻¹ : (A ⧸ F.level n)ˣ) : A ⧸ F.level n) = 1
  rw [← hu n, Units.mul_inv]

private theorem sec7c_isNilpotent_h_rect (p : Nat.Primes) {A : Type*} [CommRing A] [Algebra S A]
    (a m : ℕ) : IsNilpotent (Ideal.Quotient.mk (rectIdeal p A a m) (algebraMap S A h)) :=
  ⟨m, by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩

end Sec7cParamUnitHelpers

/-- Paper: Complete Definition A.7.2.1, p. 573 ("`q = 1 + h` is a unit" on the `(p, h)`-completed graph). -/
theorem isUnit_envCq (P : ZPres) :
    IsUnit (algebraMap S (envelopeComplete p (P.idealAt p)) Polynomial.X) := by
  refine sec7c_isUnit_systemLimit (diagSystem p (envelopeAlg p (P.idealAt p))) _ fun n ↦ ?_
  have h1 : (Polynomial.X : S) = h + 1 := by simp only [ADII.h, sub_add_cancel]
  have hX : (algebraMap S (envelopeComplete p (P.idealAt p)) Polynomial.X).val n =
      Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) n n)
        (algebraMap S (envelopeAlg p (P.idealAt p)) h) + 1 := by
    change Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) n n)
        (algebraMap S (envelopeAlg p (P.idealAt p)) Polynomial.X) = _
    rw [h1, (algebraMap S (envelopeAlg p (P.idealAt p))).map_add,
      (algebraMap S (envelopeAlg p (P.idealAt p))).map_one,
      (Ideal.Quotient.mk _).map_add, (Ideal.Quotient.mk _).map_one]
  exact hX ▸ (sec7c_isNilpotent_h_rect p (A := envelopeAlg p (P.idealAt p)) n n).isUnit_add_one

/-- Paper: Complete Lemma A.7.2.3, p. 574 ("For `p ∤ a`, the substitution `s_a` ... acts on `E_p(P, I)`"), with
its proof (display (7.2.4): `s_a(d_p)/d_p = [a]_{q^p}/[a]_q` is a unit of `ℤ_p⟦h⟧`, `paramUnit_identity`).
For a constant presentation and `p ∤ a` there is a ring automorphism of `E_p(P, I_P)` fixing the
variables and sending `q` to `qᵃ`. (That `s_a` commutes with `φ` and `δ` on the generators is a step
of the printed proof and is not part of the statement.) -/
theorem exists_envParam (P : ZPres) (a : ℤ) (_ha : ¬ ((p : ℕ) : ℤ) ∣ a) :
    ∃ σ : envelopeComplete p (P.idealAt p) ≃+* envelopeComplete p (P.idealAt p),
      (∀ j, σ (envCX p P j) = envCX p P j) ∧
      σ (algebraMap S _ Polynomial.X) = (((isUnit_envCq p P).unit ^ a : _ˣ) : _) := by
  exact GraphSubstitution.exists_substitution p P.n (P.idealAt p) a _ha (isUnit_envCq p P)

/-- Paper: Complete Lemma A.7.2.3, p. 574. A choice of the substitution `s_a` on `E_p(P, I_P)` (`p ∤ a`). -/
def envParam (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) :
    envelopeComplete p (P.idealAt p) ≃+* envelopeComplete p (P.idealAt p) :=
  (exists_envParam p P a ha).choose

/-- Paper: Complete Lemma A.7.2.3, p. 574. Characterizing lemma of the chosen substitution: `s_a(x_j) = x_j`
and `s_a(q) = qᵃ`. -/
theorem param_spec (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) :
    (∀ j, envParam p P a ha (envCX p P j) = envCX p P j) ∧
    envParam p P a ha (algebraMap S _ Polynomial.X) = (((isUnit_envCq p P).unit ^ a : _ˣ) : _) :=
  (exists_envParam p P a ha).choose_spec

section Sec7cLaurentPrecHelpers

private def sec7c_evalLaurent {M : Type*} [Ring M] (u : Mˣ) : LaurentPolynomial ℤ →+* M :=
  (AddMonoidAlgebra.lift ℤ M ℤ
    { toFun := fun k : Multiplicative ℤ ↦ ((u ^ (Multiplicative.toAdd k) : Mˣ) : M)
      map_one' := by simp only [toAdd_one, zpow_zero, Units.val_one]
      map_mul' := fun x y ↦ by simp only [toAdd_mul, zpow_add, Units.val_mul] }).toRingHom

private theorem sec7c_evalLaurent_T {M : Type*} [Ring M] (u : Mˣ) (k : ℤ) :
    sec7c_evalLaurent u (LaurentPolynomial.T k) = ((u ^ k : Mˣ) : M) := by
  change (AddMonoidAlgebra.lift ℤ M ℤ _) (AddMonoidAlgebra.single k (1 : ℤ)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

private theorem sec7c_evalLaurent_qIntLaurent {M : Type*} [Ring M] (u : Mˣ) (a : ℤ) :
    sec7c_evalLaurent u (qIntLaurent a) = qIntOp a u := by
  unfold qIntLaurent qIntOp
  split_ifs
  · rw [sec7c_ringHom_map_sum (sec7c_evalLaurent u)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sec7c_evalLaurent_T, zpow_natCast]
  · rw [(sec7c_evalLaurent u).map_neg, sec7c_ringHom_map_sum (sec7c_evalLaurent u)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ sec7c_evalLaurent_T u _

private theorem sec7c_qIntOp_spec {M : Type*} [Ring M] (u : Mˣ) (a : ℤ) :
    ((u : M) - 1) * qIntOp a u = ((u ^ a : Mˣ) : M) - 1 := by
  have h1 := congrArg (sec7c_evalLaurent u) (qIntLaurent_spec a)
  rw [(sec7c_evalLaurent u).map_mul, (sec7c_evalLaurent u).map_sub, (sec7c_evalLaurent u).map_sub,
    (sec7c_evalLaurent u).map_one, sec7c_evalLaurent_T, zpow_one,
    sec7c_evalLaurent_qIntLaurent, sec7c_evalLaurent_T] at h1
  exact h1

private def sec7c_laurentSubst (a : ℤ) : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (a • AddMonoidHom.id ℤ)).toRingHom

private theorem sec7c_laurentSubst_T (a k : ℤ) :
    sec7c_laurentSubst a (LaurentPolynomial.T k) = LaurentPolynomial.T (a * k) := by
  change AddMonoidAlgebra.mapDomain (fun x : ℤ ↦ a * x) (AddMonoidAlgebra.single k (1 : ℤ)) = _
  exact AddMonoidAlgebra.mapDomain_single

private theorem sec7c_evalLaurent_subst_qIntLaurent {M : Type*} [Ring M] (u : Mˣ) (a b : ℤ) :
    sec7c_evalLaurent u (sec7c_laurentSubst a (qIntLaurent b)) = qIntOp b (u ^ a) := by
  unfold qIntLaurent qIntOp
  split_ifs
  · rw [sec7c_ringHom_map_sum (sec7c_laurentSubst a), sec7c_ringHom_map_sum (sec7c_evalLaurent u)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sec7c_laurentSubst_T, sec7c_evalLaurent_T, zpow_mul, zpow_natCast]
  · rw [(sec7c_laurentSubst a).map_neg, (sec7c_evalLaurent u).map_neg,
      sec7c_ringHom_map_sum (sec7c_laurentSubst a), sec7c_ringHom_map_sum (sec7c_evalLaurent u)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sec7c_laurentSubst_T, sec7c_evalLaurent_T, zpow_mul]

private theorem sec7c_mem_rectIdeal_iff (p : Nat.Primes) {A : Type*} [CommRing A] [Algebra S A]
    (a m : ℕ) (z : A) :
    z ∈ rectIdeal p A a m ↔ ∃ u v : A, z = (p : A) ^ a * u + algebraMap S A h ^ m * v := by
  rw [rectIdeal, Ideal.mem_span_pair]
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨u, v, by rw [← huv, mul_comm u, mul_comm v]⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, by rw [mul_comm u, mul_comm v]⟩

private theorem sec7c_diag_ker_le_rect (p : Nat.Primes) {A : Type*} [CommRing A] [Algebra S A]
    (x : (diagSystem p A).limit) (n : ℕ) (hx : x.val n = 0) :
    ∃ U V : (diagSystem p A).limit,
      x = ((p : (diagSystem p A).limit) ^ n) * U +
        ((diagSystem p A).of (algebraMap S A h) ^ n) * V := by
  classical
  let y : ℕ → A := fun k ↦ if k = n then 0 else (Ideal.Quotient.mk_surjective (x.val k)).choose
  have hy : ∀ k, Ideal.Quotient.mk ((diagSystem p A).level k) (y k) = x.val k := by
    intro k
    dsimp only [y]
    split_ifs with hkn
    · subst hkn; rw [(Ideal.Quotient.mk _).map_zero, hx]
    · exact (Ideal.Quotient.mk_surjective (x.val k)).choose_spec
  have hyn : y n = 0 := ite_eq_left rfl
  have hdiff : ∀ k, ∃ a b : A,
      y (k + 1) - y k = (p : A) ^ k * a + algebraMap S A h ^ k * b := by
    intro k
    rw [← sec7c_mem_rectIdeal_iff]
    change y (k + 1) - y k ∈ (diagSystem p A).level k
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hy k]
    have hstep : (diagSystem p A).step k (x.val (k + 1)) = x.val k :=
      (diagSystem p A).compat x (Nat.le_succ k)
    have hmk : Ideal.Quotient.mk ((diagSystem p A).level k) (y (k + 1)) =
        (diagSystem p A).step k (x.val (k + 1)) := by
      rw [← hy (k + 1)]
      rfl
    rw [hmk, hstep, sub_self]
  choose a b hab using hdiff
  let u : ℕ → A := fun j ↦ ∑ i ∈ Finset.range j, (p : A) ^ i * a (n + i)
  let v : ℕ → A := fun j ↦ ∑ i ∈ Finset.range j, algebraMap S A h ^ i * b (n + i)
  have hu_mem : (fun j ↦ Ideal.Quotient.mk ((diagSystem p A).level j) (u j)) ∈ (diagSystem p A).limit := by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro j
    show Ideal.Quotient.mk ((diagSystem p A).level j) (u (j + 1)) =
      Ideal.Quotient.mk ((diagSystem p A).level j) (u j)
    rw [Ideal.Quotient.eq, show u (j + 1) - u j = (p : A) ^ j * a (n + j) by
      simp only [u, Finset.sum_range_succ, add_sub_cancel_left]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hv_mem : (fun j ↦ Ideal.Quotient.mk ((diagSystem p A).level j) (v j)) ∈ (diagSystem p A).limit := by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro j
    show Ideal.Quotient.mk ((diagSystem p A).level j) (v (j + 1)) =
      Ideal.Quotient.mk ((diagSystem p A).level j) (v j)
    rw [Ideal.Quotient.eq, show v (j + 1) - v j = algebraMap S A h ^ j * b (n + j) by
      simp only [v, Finset.sum_range_succ, add_sub_cancel_left]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  refine ⟨⟨_, hu_mem⟩, ⟨_, hv_mem⟩, Subtype.ext (funext fun m ↦ ?_)⟩
  have hsum : (p : A) ^ n * u m + algebraMap S A h ^ n * v m = y (n + m) := by
    simp only [u, v, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm (i : ℕ) :
        (p : A) ^ n * ((p : A) ^ i * a (n + i)) +
          algebraMap S A h ^ n * (algebraMap S A h ^ i * b (n + i)) =
          y (n + (i + 1)) - y (n + i) := by
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, ← hab (n + i), Nat.add_assoc]
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun i ↦ y (n + i)), Nat.add_zero, hyn, sub_zero]
  have hmk : Ideal.Quotient.mk ((diagSystem p A).level m) (y (n + m)) = x.val m := by
    have hcompat := (diagSystem p A).compat x (Nat.le_add_left m n)
    rw [← hy (n + m)] at hcompat
    exact hcompat
  rw [← hmk, ← hsum, (Ideal.Quotient.mk _).map_add, (Ideal.Quotient.mk _).map_mul,
    (Ideal.Quotient.mk _).map_mul]
  rfl

private theorem sec7c_completeToHPrec_surj (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) :
    Function.Surjective (completeToHPrec p I m) := by
  intro z
  let w : ℕ → envelopeAlg p I := fun a ↦ (Ideal.Quotient.mk_surjective (z.val a)).choose
  have hw : ∀ a, Ideal.Quotient.mk ((rectSystem p (envelopeAlg p I) m).level a) (w a) = z.val a :=
    fun a ↦ (Ideal.Quotient.mk_surjective (z.val a)).choose_spec
  have hdiff : ∀ a, ∃ c d : envelopeAlg p I,
      w (a + 1) - w a = (p : envelopeAlg p I) ^ a * c +
        algebraMap S (envelopeAlg p I) h ^ m * d := by
    intro a
    rw [← sec7c_mem_rectIdeal_iff]
    change w (a + 1) - w a ∈ (rectSystem p (envelopeAlg p I) m).level a
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hw a]
    have hstep : (rectSystem p (envelopeAlg p I) m).step a (z.val (a + 1)) = z.val a :=
      (rectSystem p (envelopeAlg p I) m).compat z (Nat.le_succ a)
    have hmk : Ideal.Quotient.mk ((rectSystem p (envelopeAlg p I) m).level a) (w (a + 1)) =
        (rectSystem p (envelopeAlg p I) m).step a (z.val (a + 1)) := by
      rw [← hw (a + 1)]
      rfl
    rw [hmk, hstep]
    exact sub_self _
  choose c d hcd using hdiff
  let y : ℕ → envelopeAlg p I := fun n ↦ w 0 + ∑ i ∈ Finset.range n, (p : envelopeAlg p I) ^ i * c i
  have hy_mem : (fun n ↦ Ideal.Quotient.mk ((diagSystem p (envelopeAlg p I)).level n) (y n)) ∈
      (diagSystem p (envelopeAlg p I)).limit := by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    change Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n n) (y (n + 1)) =
      Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n n) (y n)
    rw [Ideal.Quotient.eq, show y (n + 1) - y n = (p : envelopeAlg p I) ^ n * c n by
      simp only [y, Finset.sum_range_succ, add_sub_add_left_eq_sub, add_sub_cancel_left]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  refine ⟨⟨_, hy_mem⟩, Subtype.ext (funext fun a ↦ ?_)⟩
  have h1 : (completeToHPrec p I m ⟨_, hy_mem⟩).val a =
      Ideal.Quotient.mk ((rectSystem p (envelopeAlg p I) m).level a) (y (a + m)) := rfl
  rw [h1, ← hw a]
  change Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) a m) (y (a + m)) =
    Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) a m) (w a)
  rw [Ideal.Quotient.eq]
  have hwa : w a - w 0 =
      ∑ i ∈ Finset.range a, ((p : envelopeAlg p I) ^ i * c i +
        algebraMap S (envelopeAlg p I) h ^ m * d i) := by
    simp_rw [← hcd]
    exact (Finset.sum_range_sub w a).symm
  have hyw : y (a + m) - w a =
      (p : envelopeAlg p I) ^ a * (∑ j ∈ Finset.range m, (p : envelopeAlg p I) ^ j * c (a + j)) +
        algebraMap S (envelopeAlg p I) h ^ m * (-(∑ i ∈ Finset.range a, d i)) := by
    have hsplit : ∑ i ∈ Finset.range (a + m), (p : envelopeAlg p I) ^ i * c i =
        (∑ i ∈ Finset.range a, (p : envelopeAlg p I) ^ i * c i) +
          ∑ j ∈ Finset.range m, (p : envelopeAlg p I) ^ (a + j) * c (a + j) :=
      Finset.sum_range_add _ a m
    have h2 : y (a + m) - w a =
        (∑ j ∈ Finset.range m, (p : envelopeAlg p I) ^ (a + j) * c (a + j)) -
          (∑ i ∈ Finset.range a, algebraMap S (envelopeAlg p I) h ^ m * d i) := by
      dsimp only [y]
      rw [hsplit]
      rw [Finset.sum_add_distrib] at hwa
      have hwa' : w a = w 0 + ((∑ i ∈ Finset.range a, (p : envelopeAlg p I) ^ i * c i) +
          ∑ i ∈ Finset.range a, algebraMap S (envelopeAlg p I) h ^ m * d i) :=
        eq_add_of_sub_eq' hwa
      rw [hwa']
      abel
    rw [h2, Finset.mul_sum, ← Finset.mul_sum, mul_neg, sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, mul_assoc]
  change y (a + m) - w a ∈ rectIdeal p (envelopeAlg p I) a m
  rw [sec7c_mem_rectIdeal_iff]
  exact ⟨_, _, hyw⟩

end Sec7cLaurentPrecHelpers

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574 ("Successive reduction and completeness give an
automorphism"; `s_a(h) = h[a]_q` preserves `(hᵐ)`). The substitution descends to every precision
`hᵐ`: it is compatible with the reduction `E_p(P, I) → E_{p,m}(P, I)`. -/
theorem envParam_prec (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (m : ℕ) :
    ∃ σ : envelopeHPrec p (P.idealAt p) m →+* envelopeHPrec p (P.idealAt p) m,
      ∀ x, σ (completeToHPrec p (P.idealAt p) m x) =
        completeToHPrec p (P.idealAt p) m (envParam p P a ha x) := by
  let ofC : envelopeAlg p (P.idealAt p) →+* envelopeComplete p (P.idealAt p) :=
    (diagSystem p (envelopeAlg p (P.idealAt p))).of
  let π := completeToHPrec p (P.idealAt p) m
  let τ := envParam p P a ha
  have hker : ∀ x ∈ RingHom.ker π, π (τ x) = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    refine Subtype.ext (funext fun k ↦ ?_)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (k + m))
    have hxkm : (π x).val k = 0 := congrArg (fun z ↦ z.val k) hx
    have hymem : y ∈ rectIdeal p (envelopeAlg p (P.idealAt p)) k m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : (π x).val k = Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) k m) y := by
        show Ideal.quotientMap _ (RingHom.id _) _ (x.val (k + m)) = _
        rw [← hy]
        rfl
      rw [← h1, hxkm]
    rw [sec7c_mem_rectIdeal_iff] at hymem
    obtain ⟨u₀, v₀, huv₀⟩ := hymem
    let x₀ : envelopeComplete p (P.idealAt p) :=
      (p : envelopeComplete p (P.idealAt p)) ^ k * ofC u₀ +
        algebraMap S (envelopeComplete p (P.idealAt p)) h ^ m * ofC v₀
    have hx' : (x - x₀).val (k + m) = 0 := by
      show x.val (k + m) - x₀.val (k + m) = 0
      rw [← hy]
      have hx₀val : x₀.val (k + m) = Ideal.Quotient.mk _ y := by
        have hmk : Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) (k + m) (k + m)) y =
            Ideal.Quotient.mk _ ((p : envelopeAlg p (P.idealAt p)) ^ k * u₀ +
              algebraMap S (envelopeAlg p (P.idealAt p)) h ^ m * v₀) := congrArg _ huv₀
        rw [hmk, (Ideal.Quotient.mk _).map_add, (Ideal.Quotient.mk _).map_mul,
          (Ideal.Quotient.mk _).map_mul, (Ideal.Quotient.mk _).map_pow,
          (Ideal.Quotient.mk _).map_pow]
        rfl
      rw [hx₀val, sub_self]
    obtain ⟨U, V, hUV⟩ := sec7c_diag_ker_le_rect p (A := envelopeAlg p (P.idealAt p)) (x - x₀) (k + m) hx'
    let U' : envelopeComplete p (P.idealAt p) := U
    let V' : envelopeComplete p (P.idealAt p) := V
    have hUV' : x - x₀ = (p : envelopeComplete p (P.idealAt p)) ^ (k + m) * U' +
        algebraMap S (envelopeComplete p (P.idealAt p)) h ^ (k + m) * V' := hUV
    have hx_eq : x =
        (p : envelopeComplete p (P.idealAt p)) ^ k *
          (ofC u₀ + (p : envelopeComplete p (P.idealAt p)) ^ m * U') +
        algebraMap S (envelopeComplete p (P.idealAt p)) h ^ m *
          (ofC v₀ + algebraMap S (envelopeComplete p (P.idealAt p)) h ^ k * V') := by
      have hx_add : x = x₀ + (x - x₀) := (add_sub_cancel x₀ x).symm
      rw [hx_add, hUV']
      change ((p : _) ^ k * ofC u₀ + algebraMap S _ h ^ m * ofC v₀) +
        ((p : _) ^ (k + m) * U' + algebraMap S _ h ^ (k + m) * V') = _
      rw [pow_add (p : envelopeComplete p (P.idealAt p)),
        pow_add (algebraMap S (envelopeComplete p (P.idealAt p)) h),
        mul_comm (algebraMap S (envelopeComplete p (P.idealAt p)) h ^ k)]
      simp only [mul_add, mul_assoc]
      exact add_add_add_comm _ _ _ _
    have hσh : τ (algebraMap S _ h) =
        algebraMap S _ h * qIntOp a (isUnit_envCq p P).unit := by
      have h1 : (algebraMap S (envelopeComplete p (P.idealAt p)) h) =
          algebraMap S _ Polynomial.X - 1 := by
        rw [ADII.h, map_sub, map_one]
      rw [h1, τ.map_sub, τ.map_one, (param_spec p P a ha).2]
      have h2 := (sec7c_qIntOp_spec (isUnit_envCq p P).unit a).symm
      rw [IsUnit.unit_spec] at h2
      exact h2
    have hσx : τ x =
        (p : envelopeComplete p (P.idealAt p)) ^ k *
          τ (ofC u₀ + (p : _) ^ m * U') +
        algebraMap S (envelopeComplete p (P.idealAt p)) h ^ m *
          (qIntOp a (isUnit_envCq p P).unit ^ m *
            τ (ofC v₀ + algebraMap S _ h ^ k * V')) := by
      conv_lhs => rw [hx_eq]
      rw [τ.map_add, τ.map_mul, τ.map_mul, τ.map_pow, map_natCast τ, τ.map_pow, hσh,
        mul_pow, mul_assoc]
    rw [hσx, π.map_add, π.map_mul, π.map_mul]
    have hp0 : (π ((p : _) ^ k)).val k = 0 := by
      show Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) k m) ((p : _) ^ k) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hh0 : (π (algebraMap S _ h ^ m)).val k = 0 := by
      show Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) k m)
        (algebraMap S _ h ^ m) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    show (π ((p : _) ^ k)).val k * _ + (π (algebraMap S _ h ^ m)).val k * _ = 0
    rw [hp0, hh0, zero_mul, zero_mul, add_zero]
  let e := RingHom.quotientKerEquivOfSurjective (sec7c_completeToHPrec_surj p (P.idealAt p) m)
  let lift := Ideal.Quotient.lift (RingHom.ker π) (π.comp τ.toRingHom) hker
  refine ⟨lift.comp e.symm.toRingHom, fun x ↦ ?_⟩
  have h1 : e.symm (π x) = Ideal.Quotient.mk (RingHom.ker π) x := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  change lift (e.symm (π x)) = _
  rw [h1]
  rfl

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574, display (A.7.2.4) after cross-multiplication. For a unit `u`
of a commutative ring and integers `a`, `b`: `[b]_{uᵃ} [a]_u = [a]_{u^b} [b]_u`. With `u = q` and
`b = p` this says `s_a(d_p) [a]_q = [a]_{q^p} d_p`, i.e. `s_a(d_p)/d_p = [a]_{q^p}/[a]_q`, valid for
signed `a`. -/
theorem paramUnit_identity {M : Type*} [CommRing M] (u : Mˣ) (a b : ℤ) :
    qIntOp b (u ^ a) * qIntOp a u = qIntOp a (u ^ b) * qIntOp b u := by
  have hL (x y : ℤ) :
      (LaurentPolynomial.T (R := ℤ) 1 - 1) *
        (sec7c_laurentSubst x (qIntLaurent y) * qIntLaurent x) =
      LaurentPolynomial.T (x * y) - 1 := by
    calc (LaurentPolynomial.T (R := ℤ) 1 - 1) *
          (sec7c_laurentSubst x (qIntLaurent y) * qIntLaurent x)
        = sec7c_laurentSubst x (qIntLaurent y) *
            ((LaurentPolynomial.T (R := ℤ) 1 - 1) * qIntLaurent x) := by ring
      _ = sec7c_laurentSubst x (qIntLaurent y) * (LaurentPolynomial.T x - 1) := by
          rw [qIntLaurent_spec x]
      _ = sec7c_laurentSubst x ((LaurentPolynomial.T (R := ℤ) 1 - 1) * qIntLaurent y) := by
          rw [(sec7c_laurentSubst x).map_mul, (sec7c_laurentSubst x).map_sub,
            (sec7c_laurentSubst x).map_one, sec7c_laurentSubst_T, mul_one, mul_comm]
      _ = LaurentPolynomial.T (x * y) - 1 := by
          rw [qIntLaurent_spec y, (sec7c_laurentSubst x).map_sub,
            (sec7c_laurentSubst x).map_one, sec7c_laurentSubst_T]
  have hmul : (LaurentPolynomial.T (R := ℤ) 1 - 1) *
      (sec7c_laurentSubst a (qIntLaurent b) * qIntLaurent a) =
    (LaurentPolynomial.T (R := ℤ) 1 - 1) *
      (sec7c_laurentSubst b (qIntLaurent a) * qIntLaurent b) := by
    rw [hL a b, hL b a, mul_comm a b]
  have hne : LaurentPolynomial.T (R := ℤ) 1 - 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (sec7c_evalLaurent (-1 : ℤˣ)) h0
    rw [map_sub, map_one, map_zero, sec7c_evalLaurent_T, zpow_one] at h1
    norm_num at h1
  have heq := mul_left_cancel₀ hne hmul
  have hev := congrArg (sec7c_evalLaurent u) heq
  rw [(sec7c_evalLaurent u).map_mul, (sec7c_evalLaurent u).map_mul,
    sec7c_evalLaurent_subst_qIntLaurent, sec7c_evalLaurent_subst_qIntLaurent,
    sec7c_evalLaurent_qIntLaurent, sec7c_evalLaurent_qIntLaurent] at hev
  exact hev

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574 ("`αᵢ b = b + h xᵢ ∇ᵢ b`"). The operator `q αᵢ` on `E_p(P, I)`,
with `αᵢ = 1 + h xᵢ ∇ᵢ` the scaling in the `i`th variable. -/
@[expose] def envQAlpha (P : ZPres) (i : Fin P.n) :
    Module.End S (envelopeComplete p (P.idealAt p)) :=
  LinearMap.mulLeft S (algebraMap S (envelopeComplete p (P.idealAt p)) Polynomial.X) ∘ₗ
    (LinearMap.id + LinearMap.mulLeft S (algebraMap S _ h * envCX p P i) ∘ₗ
      jacksonComplete p (P.idealAt p) i)

section Sec7cUnitEndHelpers

private theorem sec7c_isUnit_of_central_nilpotent {M : Type*} [Ring M] {z T L : M} {u : Mˣ}
    (hz : ∀ m : M, Commute z m) (hnil : IsNilpotent z) (hT : T - (u : M) = z * L) : IsUnit T := by
  have h1 : T = (u : M) * (1 + z * (((u⁻¹ : Mˣ) : M) * L)) := by
    have hTu : T = (u : M) + z * L := by
      rw [← add_sub_cancel (u : M) T, sub_eq_iff_eq_add.mp hT]
      abel
    rw [hTu, mul_add, mul_one, ← mul_assoc, (hz (u : M)).symm.eq, mul_assoc, ← mul_assoc (u : M),
      Units.mul_inv, one_mul]
  have hnil' : IsNilpotent (z * (((u⁻¹ : Mˣ) : M) * L)) := by
    obtain ⟨k, hk⟩ := hnil
    refine ⟨k, ?_⟩
    rw [(hz _).mul_pow, hk, zero_mul]
  rw [h1]
  exact u.isUnit.mul hnil'.isUnit_one_add

private theorem sec7c_qIntOp_sub_intCast {M : Type*} [Ring M] {z w : M}
    (hz : ∀ m : M, Commute z m) (u : Mˣ) (hu : (u : M) - 1 = z * w) (a : ℤ) :
    ∃ L : M, qIntOp a u - (a : M) = z * L := by
  have huinv : ((u⁻¹ : Mˣ) : M) - 1 = z * (-(((u⁻¹ : Mˣ) : M) * w)) := by
    have h1 : ((u⁻¹ : Mˣ) : M) * ((u : M) - 1) = 1 - ((u⁻¹ : Mˣ) : M) := by
      rw [mul_sub, Units.inv_mul, mul_one]
    rw [hu] at h1
    rw [mul_neg, ← mul_assoc, (hz _).eq, mul_assoc, h1, neg_sub]
  have hpow (v : Mˣ) (w' : M) (hv : (v : M) - 1 = z * w') (k : ℕ) :
      ∃ L : M, ((v ^ k : Mˣ) : M) - 1 = z * L := by
    induction k with
    | zero => exact ⟨0, by simp only [pow_zero, Units.val_one, sub_self, mul_zero]⟩
    | succ k ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨((v ^ k : Mˣ) : M) * w' + L, ?_⟩
      rw [mul_add, ← hL, ← mul_assoc, (hz _).eq, mul_assoc, ← hv, pow_succ, Units.val_mul,
        mul_sub, mul_one, sub_add_sub_cancel]
  have hzpow (k : ℤ) : ∃ L : M, ((u ^ k : Mˣ) : M) - 1 = z * L := by
    cases k with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow u w hu n
    | negSucc n => simpa only [zpow_negSucc, ← inv_pow] using hpow u⁻¹ _ huinv (n + 1)
  choose L hL using hzpow
  unfold qIntOp
  split_ifs with ha
  · refine ⟨∑ k ∈ Finset.range a.toNat, L (k : ℤ), ?_⟩
    rw [Finset.mul_sum]
    simp_rw [← hL, zpow_natCast]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Int.cast_natCast, Int.toNat_of_nonneg ha]
  · refine ⟨-(∑ k ∈ Finset.range (-a).toNat, L (-((k : ℤ) + 1))), ?_⟩
    rw [mul_neg, Finset.mul_sum]
    simp_rw [← hL]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      neg_sub, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -a), Int.cast_neg]
    abel

private theorem sec7c_isUnit_end_diagLimit (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    (T : Module.End S (envelopeComplete p I))
    (Tn : ∀ n, Module.End S (envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n))
    (hTn : ∀ n (x : envelopeComplete p I), (T x).val n = Tn n (x.val n))
    (hU : ∀ n, IsUnit (Tn n)) : IsUnit T := by
  let F := diagSystem p (envelopeAlg p I)
  let Un : ∀ n, Module.End S (envelopeAlg p I ⧸ F.level n) := fun n ↦ ((hU n).unit⁻¹ : _ˣ).val
  have hTU : ∀ n y, Tn n (Un n y) = y := fun n y ↦ by
    change (Tn n * Un n) y = y
    have h1 : Tn n * Un n = 1 := by
      rw [← (hU n).unit_spec]
      exact Units.mul_inv (hU n).unit
    rw [h1, one_apply_eq_self]
  have hUT : ∀ n y, Un n (Tn n y) = y := fun n y ↦ by
    change (Un n * Tn n) y = y
    have h1 : Un n * Tn n = 1 := by
      rw [← (hU n).unit_spec]
      exact Units.inv_mul (hU n).unit
    rw [h1, one_apply_eq_self]
  have hcompat : ∀ n y, F.step n (Un (n + 1) y) = Un n (F.step n y) := by
    intro n y
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (Un (n + 1) y)
    let x : envelopeComplete p I := F.of w
    have hx1 : x.val (n + 1) = Un (n + 1) y := hw
    have hTx1 : (T x).val (n + 1) = y := by rw [hTn, hx1, hTU]
    have hTx0 : (T x).val n = Tn n (F.step n (Un (n + 1) y)) := by
      rw [hTn]
      congr 1
      have hxc := F.compat x (Nat.le_succ n)
      rw [hx1] at hxc
      exact hxc.symm
    have hst := F.compat (T x) (Nat.le_succ n)
    rw [hTx1, hTx0] at hst
    have h2 := congrArg (Un n) hst
    rw [hUT] at h2
    exact h2.symm
  let U : Module.End S (envelopeComplete p I) :=
    { toFun := fun x ↦ ⟨fun n ↦ Un n (x.val n), by
        show _ ∈ F.limit
        unfold System.limit
        rw [TauCeti.mem_ringTowerLimit]
        intro n
        exact (hcompat n (x.val (n + 1))).trans (congrArg (Un n) (F.compat x (Nat.le_succ n)))⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ (Un n).map_add (x.val n) (y.val n))
      map_smul' := fun s x ↦ Subtype.ext (funext fun n ↦ by
        have hsm (z : envelopeComplete p I) :
            ((s • z).val n : envelopeAlg p I ⧸ F.level n) =
              s • (z.val n : envelopeAlg p I ⧸ F.level n) := by
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [RingHom.id_apply]
        refine ((congrArg (Un n) (hsm x)).trans
          ((Un n).map_smul s (x.val n : envelopeAlg p I ⧸ F.level n))).trans ?_
        rw [Algebra.smul_def, Algebra.smul_def]; rfl) }
  refine isUnit_iff_exists.mpr ⟨U, ?_, ?_⟩
  · refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
    change (T (U x)).val n = x.val n
    rw [hTn]
    exact hTU n (x.val n)
  · refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
    change Un n ((T x).val n) = x.val n
    rw [hTn]
    exact hUT n (x.val n)

private theorem sec7c_inv_end_diagLimit_val (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    {T : Module.End S (envelopeComplete p I)} (hT : IsUnit T)
    (Tn : ∀ n, Module.End S (envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n))
    (hTn : ∀ n (x : envelopeComplete p I), (T x).val n = Tn n (x.val n))
    (hU : ∀ n, IsUnit (Tn n)) (n : ℕ) (x : envelopeComplete p I) :
    (((hT.unit⁻¹ : _ˣ).val) x).val n = ((hU n).unit⁻¹ : _ˣ).val (x.val n) := by
  have h1 : Tn n ((((hT.unit⁻¹ : _ˣ).val) x).val n) = x.val n := by
    rw [← hTn]
    have hTU : T * (hT.unit⁻¹ : _ˣ).val = 1 :=
      (congrArg (· * (hT.unit⁻¹ : _ˣ).val) hT.unit_spec.symm).trans (Units.mul_inv hT.unit)
    exact congrArg (fun z : envelopeComplete p I ↦ z.val n)
      (show (T * (hT.unit⁻¹ : _ˣ).val) x = x by rw [hTU]; rfl)
  have h2 := congrArg ((hU n).unit⁻¹ : _ˣ).val h1
  have hUT : ((hU n).unit⁻¹ : _ˣ).val * Tn n = 1 :=
    (congrArg (((hU n).unit⁻¹ : _ˣ).val * ·) (hU n).unit_spec.symm).trans (Units.inv_mul (hU n).unit)
  change (((hU n).unit⁻¹ : _ˣ).val * Tn n) _ = _ at h2
  rw [hUT] at h2
  exact h2

private theorem sec7c_jackson_diag (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (n : ℕ) (y : envelopeAlg p I)
    (hy : y ∈ (diagSystem p (envelopeAlg p I)).level n) :
    jackson p I i y ∈ (diagSystem p (envelopeAlg p I)).level n := by
  change y ∈ rectIdeal p (envelopeAlg p I) n n at hy
  change jackson p I i y ∈ rectIdeal p (envelopeAlg p I) n n
  rw [sec7c_mem_rectIdeal_iff] at hy ⊢
  obtain ⟨u, v, rfl⟩ := hy
  refine ⟨jackson p I i u, jackson p I i v, ?_⟩
  have hS (s : S) (c : envelopeAlg p I) :
      jackson p I i (algebraMap S (envelopeAlg p I) s * c) =
        algebraMap S (envelopeAlg p I) s * jackson p I i c := by
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact (jackson p I i).map_smul_of_tower s c
  have hp : ((p : envelopeAlg p I) ^ n) = algebraMap S (envelopeAlg p I) ((p : S) ^ n) := by
    rw [map_pow, map_natCast]
  have hh : algebraMap S (envelopeAlg p I) h ^ n = algebraMap S (envelopeAlg p I) (h ^ n) := by
    rw [map_pow]
  rw [(jackson p I i).map_add, hp, hh, hS, hS]

private def sec7c_jacksonLevel (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (n : ℕ) :
    Module.End S (envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n) :=
  let g : (envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n) →+
      (envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n) :=
    QuotientAddGroup.lift ((diagSystem p (envelopeAlg p I)).level n).toAddSubgroup
      ((Ideal.Quotient.mk ((diagSystem p (envelopeAlg p I)).level n)).toAddMonoidHom.comp
        (jackson p I i).toAddMonoidHom)
      (fun y hy ↦ by
        show Ideal.Quotient.mk _ (jackson p I i y) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact sec7c_jackson_diag p I i n y hy)
  { toFun := g
    map_add' := g.map_add
    map_smul' := fun s x ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      let L := (diagSystem p (envelopeAlg p I)).level n
      have hs : s • Ideal.Quotient.mk L y =
          Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) s * y) := by
        rw [Algebra.smul_def]; rfl
      change g (s • Ideal.Quotient.mk L y) = s • g (Ideal.Quotient.mk L y)
      rw [hs]
      show Ideal.Quotient.mk L (jackson p I i (algebraMap S (envelopeAlg p I) s * y)) =
        s • Ideal.Quotient.mk L (jackson p I i y)
      rw [← Algebra.smul_def, (jackson p I i).map_smul_of_tower s y, Algebra.smul_def,
        (Ideal.Quotient.mk L).map_mul, Algebra.smul_def]
      rfl }

private theorem sec7c_jacksonLevel_spec (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (n : ℕ) (x : envelopeComplete p I) :
    (jacksonComplete p I i x).val n = sec7c_jacksonLevel p I i n (x.val n) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, jacksonComplete_spec p I i x n y hy.symm]
  rfl

private def sec7c_qAlphaLevel (p : Nat.Primes) (P : ZPres) (i : Fin P.n) (n : ℕ) :
    Module.End S (envelopeAlg p (P.idealAt p) ⧸ (diagSystem p (envelopeAlg p (P.idealAt p))).level n) :=
  LinearMap.mulLeft S (Ideal.Quotient.mk _ (algebraMap S (envelopeAlg p (P.idealAt p)) Polynomial.X)) ∘ₗ
    (LinearMap.id +
      LinearMap.mulLeft S (Ideal.Quotient.mk _ (algebraMap S (envelopeAlg p (P.idealAt p)) h *
        algebraMap (MvPolynomial (Fin P.n) (Sp p)) (envelopeAlg p (P.idealAt p)) (MvPolynomial.X i))) ∘ₗ
      sec7c_jacksonLevel p (P.idealAt p) i n)

private theorem sec7c_qAlphaLevel_spec (p : Nat.Primes) (P : ZPres) (i : Fin P.n) (n : ℕ)
    (x : envelopeComplete p (P.idealAt p)) :
    (envQAlpha p P i x).val n = sec7c_qAlphaLevel p P i n (x.val n) := by
  let L := (diagSystem p (envelopeAlg p (P.idealAt p))).level n
  let x0 : envelopeAlg p (P.idealAt p) ⧸ L := x.val n
  let jx : envelopeAlg p (P.idealAt p) ⧸ L := (jacksonComplete p (P.idealAt p) i x).val n
  have hj : jx = sec7c_jacksonLevel p (P.idealAt p) i n x0 :=
    sec7c_jacksonLevel_spec p (P.idealAt p) i n x
  have h1 : (envQAlpha p P i x).val n =
      Ideal.Quotient.mk L (algebraMap S _ Polynomial.X) *
        (x0 + (Ideal.Quotient.mk L (algebraMap S _ h) *
          Ideal.Quotient.mk L (algebraMap _ _ (MvPolynomial.X i))) * jx) := rfl
  have h2 : sec7c_qAlphaLevel p P i n (x.val n) =
      Ideal.Quotient.mk L (algebraMap S _ Polynomial.X) *
        (x0 + Ideal.Quotient.mk L (algebraMap S _ h * algebraMap _ _ (MvPolynomial.X i)) *
          sec7c_jacksonLevel p (P.idealAt p) i n x0) := rfl
  rw [h1, h2, hj, (Ideal.Quotient.mk L).map_mul]

private theorem sec7c_mulLeft_h_central (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (n : ℕ)
    (f : Module.End S (envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n)) :
    Commute (LinearMap.mulLeft S (Ideal.Quotient.mk ((diagSystem p (envelopeAlg p I)).level n)
      (algebraMap S (envelopeAlg p I) h))) f := by
  refine LinearMap.ext fun y ↦ ?_
  let L := (diagSystem p (envelopeAlg p I)).level n
  change Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) h) * f y =
    f (Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) h) * y)
  have hsmul (z : envelopeAlg p I ⧸ L) :
      Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) h) * z = h • z := by
    rw [Algebra.smul_def]
    rfl
  rw [hsmul, hsmul, f.map_smul]

private theorem sec7c_mulLeft_h_nilpotent (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (n : ℕ) :
    IsNilpotent (LinearMap.mulLeft S (Ideal.Quotient.mk ((diagSystem p (envelopeAlg p I)).level n)
      (algebraMap S (envelopeAlg p I) h))) := by
  let L := (diagSystem p (envelopeAlg p I)).level n
  refine ⟨n, LinearMap.ext fun y ↦ ?_⟩
  have hpow (k : ℕ) (z : envelopeAlg p I ⧸ L) :
      ((LinearMap.mulLeft S (Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) h))) ^ k) z =
        (Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) h)) ^ k * z := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
      change Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) h) * _ = _
      rw [mul_assoc]
  rw [hpow]
  have hh0 : (Ideal.Quotient.mk L (algebraMap S (envelopeAlg p I) h)) ^ n = 0 := by
    rw [← (Ideal.Quotient.mk L).map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [hh0, zero_mul, LinearMap.zero_apply]

private theorem sec7c_qAlphaLevel_sub_one (p : Nat.Primes) (P : ZPres) (i : Fin P.n) (n : ℕ) :
    ∃ K : Module.End S (envelopeAlg p (P.idealAt p) ⧸ (diagSystem p (envelopeAlg p (P.idealAt p))).level n),
      sec7c_qAlphaLevel p P i n - 1 =
        LinearMap.mulLeft S (Ideal.Quotient.mk ((diagSystem p (envelopeAlg p (P.idealAt p))).level n)
          (algebraMap S (envelopeAlg p (P.idealAt p)) h)) * K := by
  let L := (diagSystem p (envelopeAlg p (P.idealAt p))).level n
  refine ⟨LinearMap.id +
    LinearMap.mulLeft S (Ideal.Quotient.mk L (algebraMap S (envelopeAlg p (P.idealAt p)) Polynomial.X)) ∘ₗ
      LinearMap.mulLeft S (Ideal.Quotient.mk L (algebraMap (MvPolynomial (Fin P.n) (Sp p))
        (envelopeAlg p (P.idealAt p)) (MvPolynomial.X i))) ∘ₗ
      sec7c_jacksonLevel p (P.idealAt p) i n, LinearMap.ext fun y ↦ ?_⟩
  change Ideal.Quotient.mk L (algebraMap S _ Polynomial.X) *
      (y + Ideal.Quotient.mk L (algebraMap S _ h * algebraMap _ _ (MvPolynomial.X i)) *
        sec7c_jacksonLevel p (P.idealAt p) i n y) - y =
    Ideal.Quotient.mk L (algebraMap S _ h) *
      (y + Ideal.Quotient.mk L (algebraMap S _ Polynomial.X) *
        (Ideal.Quotient.mk L (algebraMap _ _ (MvPolynomial.X i)) *
          sec7c_jacksonLevel p (P.idealAt p) i n y))
  have hX : Ideal.Quotient.mk L (algebraMap S _ Polynomial.X) =
      Ideal.Quotient.mk L (algebraMap S _ h) + 1 := by
    have h1 : (Polynomial.X : S) = h + 1 := by simp only [ADII.h, sub_add_cancel]
    rw [h1, (algebraMap S _).map_add, (algebraMap S _).map_one,
      (Ideal.Quotient.mk L).map_add, (Ideal.Quotient.mk L).map_one]
  rw [(Ideal.Quotient.mk L).map_mul, mul_add, mul_add]
  have h2 : Ideal.Quotient.mk L (algebraMap S _ Polynomial.X) * y - y =
      Ideal.Quotient.mk L (algebraMap S _ h) * y := by
    rw [hX, add_mul, one_mul, add_sub_cancel_right]
  rw [add_sub_right_comm, h2]
  congr 1
  rw [mul_assoc (Ideal.Quotient.mk L (algebraMap S _ h)),
    mul_left_comm (Ideal.Quotient.mk L (algebraMap S _ Polynomial.X))]

private theorem sec7c_isUnit_qAlphaLevel (p : Nat.Primes) (P : ZPres) (i : Fin P.n) (n : ℕ) :
    IsUnit (sec7c_qAlphaLevel p P i n) := by
  obtain ⟨K, hK⟩ := sec7c_qAlphaLevel_sub_one p P i n
  exact sec7c_isUnit_of_central_nilpotent (u := 1)
    (sec7c_mulLeft_h_central p (P.idealAt p) n)
    (sec7c_mulLeft_h_nilpotent p (P.idealAt p) n) hK

private theorem sec7c_isUnit_intCast_rect (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (n : ℕ) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) :
    IsUnit (a : envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n) := by
  have hu : IsUnit (a : Sp p) := isUnit_intCast_Sp p a ha
  let f : Sp p →+* (envelopeAlg p I ⧸ (diagSystem p (envelopeAlg p I)).level n) :=
    (Ideal.Quotient.mk _).comp (algebraMap (Sp p) (envelopeAlg p I))
  simpa only [map_intCast] using hu.map f

end Sec7cUnitEndHelpers

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574. `q αᵢ` is invertible (`αᵢ ≡ 1` modulo `h` and `q` is a
unit). -/
theorem isUnit_envQAlpha (P : ZPres) (i : Fin P.n) : IsUnit (envQAlpha p P i) :=
  sec7c_isUnit_end_diagLimit p (P.idealAt p) (envQAlpha p P i)
    (sec7c_qAlphaLevel p P i) (sec7c_qAlphaLevel_spec p P i) (sec7c_isUnit_qAlphaLevel p P i)

/-- Paper: Complete Lemma A.7.2.3, p. 574, display (A.7.2.3). `[a]_q` is a unit of `E_p(P, I)` for `p ∤ a`
(it is `≡ a` modulo `h`). -/
theorem isUnit_qIntOp_q (P : ZPres) (a : ℤ) (_ha : ¬ ((p : ℕ) : ℤ) ∣ a) :
    IsUnit (qIntOp a (isUnit_envCq p P).unit) := by
  refine sec7c_isUnit_systemLimit (diagSystem p (envelopeAlg p (P.idealAt p))) _ fun n ↦ ?_
  let πn : envelopeComplete p (P.idealAt p) →+*
      (envelopeAlg p (P.idealAt p) ⧸ (diagSystem p (envelopeAlg p (P.idealAt p))).level n) :=
    { toFun := fun x ↦ x.val n
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let u := (isUnit_envCq p P).unit
  let un := Units.map πn.toMonoidHom u
  have hval : (qIntOp a u).val n = qIntOp a un := by
    change πn (qIntOp a u) = qIntOp a un
    unfold qIntOp
    split_ifs
    · rw [sec7c_ringHom_map_sum πn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change πn (((u : _) : envelopeComplete p (P.idealAt p)) ^ k) = ((un : _) ^ k)
      rw [πn.map_pow]
      rfl
    · change -(πn _) = -_
      congr 1
      rw [sec7c_ringHom_map_sum πn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hzp : Units.map πn.toMonoidHom (u ^ (-((k : ℤ) + 1))) = un ^ (-((k : ℤ) + 1)) :=
        map_zpow (Units.map πn.toMonoidHom) u _
      exact congrArg Units.val hzp
  rw [hval]
  let L := (diagSystem p (envelopeAlg p (P.idealAt p))).level n
  have hu : (un : _) - 1 = Ideal.Quotient.mk L (algebraMap S (envelopeAlg p (P.idealAt p)) h) * 1 := by
    rw [mul_one]
    have h1 : (un : _) = Ideal.Quotient.mk L (algebraMap S (envelopeAlg p (P.idealAt p)) Polynomial.X) := by
      change (u : envelopeComplete p (P.idealAt p)).val n = _
      rw [IsUnit.unit_spec]
      rfl
    have h2 : (Polynomial.X : S) = h + 1 := by simp only [ADII.h, sub_add_cancel]
    rw [h1, h2, (algebraMap S _).map_add, (algebraMap S _).map_one,
      (Ideal.Quotient.mk L).map_add, (Ideal.Quotient.mk L).map_one, add_sub_cancel_right]
  obtain ⟨L, hL⟩ := sec7c_qIntOp_sub_intCast (fun _ ↦ Commute.all _ _) un hu a
  have hua := sec7c_isUnit_intCast_rect p (P.idealAt p) n a _ha
  rw [← hua.unit_spec] at hL
  exact sec7c_isUnit_of_central_nilpotent (fun _ ↦ Commute.all _ _)
    (sec7c_isNilpotent_h_rect p (A := envelopeAlg p (P.idealAt p)) n n) hL

/-- Paper: Complete Lemma A.7.2.3, p. 574, display (A.7.2.3). The operator `B_{i,a} = [a]_{qαᵢ}/[a]_q` on
`E_p(P, I)`, for `p ∤ a` (the guard makes `[a]_q` a unit, `isUnit_qIntOp_q`; at `p = a = 2`,
`[2]_q = 2 + h` is not a unit). -/
@[expose] def paramB (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (i : Fin P.n) :
    Module.End S (envelopeComplete p (P.idealAt p)) :=
  LinearMap.mulLeft S (↑((isUnit_qIntOp_q p P a ha).unit⁻¹) : envelopeComplete p (P.idealAt p)) *
    qIntOp a (isUnit_envQAlpha p P i).unit

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574 ("Each `B_{i,a}` is congruent to `1` modulo `h` ... and hence
is invertible"). -/
theorem isUnit_paramB (P : ZPres) (a : ℤ) (_ha : ¬ ((p : ℕ) : ℤ) ∣ a) (i : Fin P.n) :
    IsUnit (paramB p P a _ha i) := by
  unfold paramB
  have hmul_unit : IsUnit (LinearMap.mulLeft S
      (↑((isUnit_qIntOp_q p P a _ha).unit⁻¹) : envelopeComplete p (P.idealAt p))) := by
    let u := (isUnit_qIntOp_q p P a _ha).unit⁻¹
    refine isUnit_iff_exists.mpr ⟨LinearMap.mulLeft S (u⁻¹ : _ˣ).val, ?_, ?_⟩
    · refine LinearMap.ext fun x ↦ ?_
      change (u : _) * ((u⁻¹ : _ˣ).val * x) = x
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · refine LinearMap.ext fun x ↦ ?_
      change (u⁻¹ : _ˣ).val * ((u : _) * x) = x
      rw [← mul_assoc, Units.inv_mul, one_mul]
  refine hmul_unit.mul ?_
  let u := (isUnit_envQAlpha p P i).unit
  let un (n : ℕ) := (sec7c_isUnit_qAlphaLevel p P i n).unit
  have hzpow_val : ∀ (n : ℕ) (k : ℤ) (x : envelopeComplete p (P.idealAt p)),
      (((u ^ k : _ˣ).val) x).val n = ((un n ^ k : _ˣ).val) (x.val n) := by
    intro n k
    have hpow_nat : ∀ (T : Module.End S (envelopeComplete p (P.idealAt p)))
        (Tn : Module.End S (envelopeAlg p (P.idealAt p) ⧸ (diagSystem p (envelopeAlg p (P.idealAt p))).level n))
        (_ : ∀ x, (T x).val n = Tn (x.val n)) (m : ℕ) (x : envelopeComplete p (P.idealAt p)),
        ((T ^ m) x).val n = (Tn ^ m) (x.val n) := by
      intro T Tn hT m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [pow_succ', pow_succ']
        change (T ((T ^ m) x)).val n = Tn ((Tn ^ m) (x.val n))
        rw [hT, ih]
    have hpos (x : envelopeComplete p (P.idealAt p)) :
        ((u : _).val x).val n = (un n : _).val (x.val n) := by
      rw [IsUnit.unit_spec, IsUnit.unit_spec]
      exact sec7c_qAlphaLevel_spec p P i n x
    have hneg (x : envelopeComplete p (P.idealAt p)) :
        (((u⁻¹ : _ˣ).val) x).val n = (((un n)⁻¹ : _ˣ).val) (x.val n) :=
      sec7c_inv_end_diagLimit_val p (P.idealAt p) (isUnit_envQAlpha p P i)
        (sec7c_qAlphaLevel p P i) (sec7c_qAlphaLevel_spec p P i)
        (sec7c_isUnit_qAlphaLevel p P i) n x
    cases k with
    | ofNat m =>
      intro x
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using
        hpow_nat u.val (un n).val hpos m x
    | negSucc m =>
      intro x
      simpa only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] using
        hpow_nat (u⁻¹).val ((un n)⁻¹).val hneg (m + 1) x
  have hqval : ∀ n (x : envelopeComplete p (P.idealAt p)),
      (qIntOp a u x).val n = qIntOp a (un n) (x.val n) := by
    intro n x
    have hsumC (s : Finset ℕ) (f : ℕ → Module.End S (envelopeComplete p (P.idealAt p))) :
        ((∑ k ∈ s, f k) x).val n = ∑ k ∈ s, (f k x).val n := by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert b s hbs ih =>
        rw [Finset.sum_insert hbs, Finset.sum_insert hbs, LinearMap.add_apply]
        show (f b x).val n + ((∑ k ∈ s, f k) x).val n = _
        rw [ih]
    have hsumQ (s : Finset ℕ)
        (f : ℕ → Module.End S (envelopeAlg p (P.idealAt p) ⧸ (diagSystem p (envelopeAlg p (P.idealAt p))).level n)) :
        (∑ k ∈ s, f k) (x.val n) = ∑ k ∈ s, f k (x.val n) := by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert b s hbs ih =>
        rw [Finset.sum_insert hbs, Finset.sum_insert hbs]
        change f b (x.val n) + (∑ k ∈ s, f k) (x.val n) = _
        rw [ih]
    unfold qIntOp
    split_ifs
    · rw [hsumC, hsumQ]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simpa only [zpow_natCast] using hzpow_val n (k : ℤ) x
    · show -((∑ k ∈ Finset.range (-a).toNat, ((u ^ (-((k : ℤ) + 1)) : _ˣ).val)) x).val n =
        -((∑ k ∈ Finset.range (-a).toNat, (((un n) ^ (-((k : ℤ) + 1)) : _ˣ).val)) (x.val n))
      congr 1
      rw [hsumC, hsumQ]
      refine Finset.sum_congr rfl fun k _ ↦ hzpow_val n (-((k : ℤ) + 1)) x
  refine sec7c_isUnit_end_diagLimit p (P.idealAt p) (qIntOp a u)
    (fun n ↦ qIntOp a (un n)) hqval fun n ↦ ?_
  obtain ⟨K, hK⟩ := sec7c_qAlphaLevel_sub_one p P i n
  have hun : (un n).val - 1 =
      LinearMap.mulLeft S (Ideal.Quotient.mk ((diagSystem p (envelopeAlg p (P.idealAt p))).level n)
        (algebraMap S (envelopeAlg p (P.idealAt p)) h)) * K := by
    rw [IsUnit.unit_spec]
    exact hK
  obtain ⟨L, hL⟩ := sec7c_qIntOp_sub_intCast (sec7c_mulLeft_h_central p (P.idealAt p) n) (un n) hun a
  have hua : IsUnit (a : Module.End S (envelopeAlg p (P.idealAt p) ⧸
      (diagSystem p (envelopeAlg p (P.idealAt p))).level n)) := by
    have h1 := sec7c_isUnit_intCast_rect p (P.idealAt p) n a _ha
    let ua := h1.unit
    have ha_eq : (a : Module.End S (envelopeAlg p (P.idealAt p) ⧸
        (diagSystem p (envelopeAlg p (P.idealAt p))).level n)) = LinearMap.mulLeft S ua.val := by
      refine LinearMap.ext fun z ↦ ?_
      change (a • z : _) = ua.val * z
      rw [h1.unit_spec, zsmul_eq_mul]
    refine isUnit_iff_exists.mpr ⟨LinearMap.mulLeft S (ua⁻¹ : _ˣ).val, ?_, ?_⟩
    · refine LinearMap.ext fun y ↦ ?_
      rw [ha_eq]
      change ua.val * ((ua⁻¹ : _ˣ).val * y) = y
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · refine LinearMap.ext fun y ↦ ?_
      rw [ha_eq]
      change (ua⁻¹ : _ˣ).val * (ua.val * y) = y
      rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [← hua.unit_spec] at hL
  exact sec7c_isUnit_of_central_nilpotent (sec7c_mulLeft_h_central p (P.idealAt p) n)
    (sec7c_mulLeft_h_nilpotent p (P.idealAt p) n) hL

/-- Paper: Complete Lemma A.7.2.3, p. 574, display (A.7.2.3). The change of parameter on the degree-`r` term of
the complete primewise entry, `b dx_J ↦ (∏_{j ∈ J} B_{j,a}^{−1}) s_a(b) dx_J`. -/
@[expose] def graphParam (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (r : ℕ) :
    ((Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) →+
      ((Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) :=
  AddMonoidHom.mk'
    (fun ω J ↦ (List.ofFn fun k : Fin r ↦ (↑((isUnit_paramB p P a ha (J k)).unit⁻¹) : Module.End S _)).prod
      (envParam p P a ha (ω J)))
    fun ω ω' ↦ funext fun J ↦
      (congrArg (List.ofFn fun k : Fin r ↦ (↑((isUnit_paramB p P a ha (J k)).unit⁻¹) : Module.End S _)).prod
        ((envParam p P a ha).map_add (ω J) (ω' J))).trans (LinearMap.map_add _ _ _)

section ParameterWeights

local notation "E[" p "," P "]" => envelopeComplete p (ZPres.idealAt p P)

private theorem sec7c_map_qIntOp {M N : Type*} [Ring M] [Ring N] (F : M →+* N)
    (u : Mˣ) (a : ℤ) : F (qIntOp a u) = qIntOp a (Units.map F.toMonoidHom u) := by
  rw [qIntOp, qIntOp]
  split_ifs
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg Units.val (map_pow (Units.map F.toMonoidHom) u k)
  · rw [map_neg, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg Units.val (map_zpow (Units.map F.toMonoidHom) u (-((k : ℤ) + 1)))

private theorem sec7c_commute_qIntOp {M : Type*} [Ring M] (C : M) (u : Mˣ) (a : ℤ)
    (hc : Commute C (u : M)) : Commute C (qIntOp a u) := by
  rw [qIntOp]
  split_ifs
  · exact Commute.sum_right _ _ _ fun k _ ↦ hc.pow_right k
  · exact (Commute.sum_right (Finset.range (-a).toNat) _ _ fun k _ ↦ hc.units_zpow_right (-((k : ℤ) + 1))).neg_right

private theorem sec7c_commute_scalar (p : Nat.Primes) (P : ZPres) (C : Module.End S E[p,P]) (s : S) :
    Commute C (LinearMap.mulLeft S (algebraMap S E[p,P] s)) := by
  apply LinearMap.ext
  intro x
  change C (algebraMap S E[p,P] s * x) = algebraMap S E[p,P] s * C x
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

private theorem sec7c_commute_Binv (p : Nat.Primes) (P : ZPres) (a : ℤ)
    (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (i : Fin P.n) (C : Module.End S E[p,P])
    (hC : Commute C (envQAlpha p P i)) :
    Commute C ((isUnit_paramB p P a ha i).unit⁻¹ : _ˣ).val := by
  let L := (Algebra.lmul S E[p,P]).toRingHom
  let q := (isUnit_envCq p P).unit
  let u := (isUnit_qIntOp_q p P a ha).unit
  have hq : Commute C ((Units.map L.toMonoidHom q : _ˣ).val) := by
    change Commute C (L q.val)
    rw [IsUnit.unit_spec]
    exact sec7c_commute_scalar p P C Polynomial.X
  have hqi := sec7c_commute_qIntOp C (Units.map L.toMonoidHom q) a hq
  rw [← sec7c_map_qIntOp L q a, ← IsUnit.unit_spec (isUnit_qIntOp_q p P a ha)] at hqi
  have hinv : Commute C (LinearMap.mulLeft S (u⁻¹ : _ˣ).val) := by
    exact (show Commute C ((Units.map L.toMonoidHom u : _ˣ).val) from hqi).units_inv_right
  have hqu : Commute C ((isUnit_envQAlpha p P i).unit : _ˣ).val := by
    rw [IsUnit.unit_spec]
    exact hC
  have hb : Commute C ((isUnit_paramB p P a ha i).unit : _ˣ).val := by
    rw [IsUnit.unit_spec, paramB]
    exact hinv.mul_right (sec7c_commute_qIntOp C (isUnit_envQAlpha p P i).unit a hqu)
  exact hb.units_inv_right

-- Commuting units that agree at x have the same signed geometric sum at x.
private theorem sec7c_agree_qIntOp {B : Type*} [AddCommGroup B] [Module S B]
    (u v : (Module.End S B)ˣ) (hc : Commute u.val v.val) (x : B) (hx : u.val x = v.val x)
    (a : ℤ) : qIntOp a u x = qIntOp a v x := by
  have hp (U V : (Module.End S B)ˣ) (h : Commute U.val V.val) (he : U.val x = V.val x)
      (k : ℕ) : (U ^ k).val x = (V ^ k).val x := by
    induction k with
    | zero => rw [pow_zero, pow_zero]
    | succ k ih =>
      rw [pow_succ', pow_succ, Units.val_mul, Units.val_mul, mul_apply_eq_comp, ih,
        ← mul_apply_eq_comp, Units.val_pow_eq_pow_val, (h.pow_right k).eq, mul_apply_eq_comp, he, mul_apply_eq_comp]
  have hi : (u⁻¹ : _ˣ).val x = (v⁻¹ : _ˣ).val x := by
    have he := congrArg (fun y => (v⁻¹ : _ˣ).val ((u⁻¹ : _ˣ).val y)) hx
    rw [← mul_apply_eq_comp (u⁻¹ : _ˣ).val u.val, Units.inv_mul, one_apply_eq_self,
      ← mul_apply_eq_comp (u⁻¹ : _ˣ).val v.val, hc.units_inv_left.eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp (v⁻¹ : _ˣ).val v.val, Units.inv_mul, one_apply_eq_self] at he
    exact he.symm
  rw [qIntOp, qIntOp]
  split_ifs
  · rw [LinearMap.sum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => hp u v hc hx k
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, ← inv_pow, ← inv_pow]
    exact hp _ _ hc.units_inv_left.units_inv_right hi _

private theorem sec7c_qIntOp_on_eigenvector (p : Nat.Primes) (P : ZPres) (a : ℤ)
    (i : Fin P.n) (k : ℕ) (x : E[p,P])
    (hx : envQAlpha p P i x = algebraMap S E[p,P] (Polynomial.X ^ k) * x) :
    qIntOp a (isUnit_envQAlpha p P i).unit x = qIntOp a ((isUnit_envCq p P).unit ^ k) * x := by
  let L := (Algebra.lmul S E[p,P]).toRingHom
  let q := (isUnit_envCq p P).unit
  let u := (isUnit_envQAlpha p P i).unit
  let v := Units.map L.toMonoidHom (q ^ k)
  have hv : v.val = LinearMap.mulLeft S (algebraMap S E[p,P] (Polynomial.X ^ k)) := by
    change L (q ^ k).val = _
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow (algebraMap S E[p,P])]
    rfl
  have hc : Commute u.val v.val := by
    rw [hv]
    exact sec7c_commute_scalar p P _ _
  have he : u.val x = v.val x := by
    rw [IsUnit.unit_spec, hv]
    exact hx
  rw [sec7c_agree_qIntOp u v hc x he]
  exact LinearMap.congr_fun (sec7c_map_qIntOp L (q ^ k) a).symm x

-- On a monomial of i-degree k the factor q times scaling on its derivative
-- has eigenvalue q^k. Apply (A.7.2.4) with k in place of p.
private theorem sec7c_weight_on_eigenvector (p : Nat.Primes) (P : ZPres) (a : ℤ)
    (ha : ¬ (p.val : ℤ) ∣ a) (i : Fin P.n) (k : ℕ) (x : E[p,P])
    (hx : envQAlpha p P i x = algebraMap S E[p,P] (Polynomial.X ^ k) * x) :
    algebraMap S E[p,P] (qInt k) * x = ((isUnit_paramB p P a ha i).unit⁻¹ : _ˣ).val
      (envParam p P a ha (algebraMap S E[p,P] (qInt k)) * x) := by
  let q := (isUnit_envCq p P).unit
  let σ := envParam p P a ha
  let u := (isUnit_qIntOp_q p P a ha).unit
  let B := (isUnit_paramB p P a ha i).unit
  let j := algebraMap S E[p,P]
  have hk : j (qInt k) = qIntOp (k : ℤ) q := by
    simp only [j, q, ADII.qInt_eq_sum, qIntOp, Int.natCast_nonneg, ite_true,
      Int.toNat_natCast, map_sum, map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hq : Units.map σ.toRingHom.toMonoidHom q = q ^ a := by
    apply Units.ext
    exact (param_spec p P a ha).2
  have he : qIntOp a (q ^ k) * j (qInt k) = σ (j (qInt k)) * u.val := by
    rw [hk, IsUnit.unit_spec]
    change qIntOp a (q ^ k) * qIntOp (k : ℤ) q =
      σ.toRingHom (qIntOp (k : ℤ) q) * qIntOp a q
    rw [sec7c_map_qIntOp, hq, paramUnit_identity q a (k : ℤ), zpow_natCast]
  have hb : B.val (j (qInt k) * x) = σ (j (qInt k)) * x := by
    rw [IsUnit.unit_spec, paramB, mul_apply_eq_comp, LinearMap.mulLeft_apply,
      ← Algebra.smul_def, map_smul, Algebra.smul_def, sec7c_qIntOp_on_eigenvector p P a i k x hx]
    change (u⁻¹ : _ˣ).val * (j (qInt k) * (qIntOp a (q ^ k) * x)) = _
    rw [mul_left_comm (j (qInt k)), ← mul_assoc (qIntOp a _), he, mul_comm _ u.val,
      ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have hb' := congrArg (fun y => (B⁻¹ : _ˣ).val y) hb
  rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at hb'
  exact hb'

private theorem sec7c_envParam_h (p : Nat.Primes) (P : ZPres) (a : ℤ) (ha : ¬ (p.val : ℤ) ∣ a) :
    algebraMap S E[p,P] h ∣ envParam p P a ha (algebraMap S E[p,P] h) := by
  refine ⟨qIntOp a (isUnit_envCq p P).unit, ?_⟩
  let σ := envParam p P a ha
  rw [ADII.h, (algebraMap S E[p,P]).map_sub, (algebraMap S E[p,P]).map_one,
    σ.map_sub, σ.map_one, (param_spec p P a ha).2]
  exact (sec7c_qIntOp_spec (isUnit_envCq p P).unit a).symm

end ParameterWeights

/-- Paper: Complete Lemma A.7.2.3, p. 574 ("It gives a semilinear cochain automorphism of its Aomoto–Jackson
complex"), with its proof (`s_a ∇ᵢ = B_{i,a} ∇ᵢ s_a`). The map (7.2.3) commutes with the Jackson
differentials of the complete primewise entry. -/
theorem graphParam_cochain (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (r : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) :
    ADII.jacksonDifferential (jacksonComplete p (P.idealAt p)) r (graphParam p P a ha r ω) =
      graphParam p P a ha (r + 1) (ADII.jacksonDifferential (jacksonComplete p (P.idealAt p)) r ω) := by
  exact GraphJackson.cochain p P (envParam p P a ha) (isUnit_envCq p P).unit a
    (isUnit_envCq p P).unit_spec (param_spec p P a ha).2 (sec7c_envParam_h p P a ha)
    (param_spec p P a ha).1 (envQAlpha p P)
    (fun i => ((isUnit_paramB p P a ha i).unit⁻¹ : _ˣ).val) (fun _ _ => rfl)
    (sec7c_commute_Binv p P a ha) (sec7c_weight_on_eigenvector p P a ha) r ω

section Sec7cGraphParamHelpers

private theorem sec7c_list_units_inv_mul {M : Type*} [Monoid M] (L : List Mˣ) :
    (L.map fun u ↦ (u⁻¹ : Mˣ).val).prod * (L.map fun u ↦ u.val).reverse.prod = 1 := by
  induction L with
  | nil => simp only [List.map_nil, List.reverse_nil, List.prod_nil, mul_one]
  | cons u t ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, mul_assoc, ← mul_assoc _ _ u.val, ih, one_mul, Units.inv_mul]

private theorem sec7c_list_units_mul_inv {M : Type*} [Monoid M] (L : List Mˣ) :
    (L.map fun u ↦ u.val).reverse.prod * (L.map fun u ↦ (u⁻¹ : Mˣ).val).prod = 1 := by
  induction L with
  | nil => simp only [List.map_nil, List.reverse_nil, List.prod_nil, mul_one]
  | cons u t ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, mul_assoc, ← mul_assoc u.val, Units.mul_inv, one_mul, ih]

private theorem sec7c_commute_list_prod {M : Type*} [Monoid M] (a : M) (L : List M)
    (hL : ∀ x ∈ L, Commute a x) : Commute a L.prod := by
  induction L with
  | nil => exact Commute.one_right a
  | cons x t ih =>
    rw [List.prod_cons]
    exact (hL x List.mem_cons_self).mul_right (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

private theorem sec7c_commute_paramB_inv (p : Nat.Primes) (P : ZPres) (a : ℤ)
    (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (i : Fin P.n) (c : envelopeComplete p (P.idealAt p))
    (hc : ∀ x, jacksonComplete p (P.idealAt p) i (c * x) =
      c * jacksonComplete p (P.idealAt p) i x) :
    Commute (LinearMap.mulLeft S c) ((isUnit_paramB p P a ha i).unit⁻¹ : _ˣ).val := by
  have hmul : ∀ d : envelopeComplete p (P.idealAt p),
      Commute (LinearMap.mulLeft S c) (LinearMap.mulLeft S d) := fun d ↦ by
    refine LinearMap.ext fun x ↦ ?_
    change c * (d * x) = d * (c * x)
    exact mul_left_comm c d x
  have hQ : Commute (LinearMap.mulLeft S c) (envQAlpha p P i) := by
    refine LinearMap.ext fun x ↦ ?_
    change c * (algebraMap S _ Polynomial.X *
        (x + (algebraMap S _ h * envCX p P i) * jacksonComplete p (P.idealAt p) i x)) =
      algebraMap S _ Polynomial.X *
        (c * x + (algebraMap S _ h * envCX p P i) * jacksonComplete p (P.idealAt p) i (c * x))
    rw [hc, mul_add, mul_add, mul_left_comm c (algebraMap S _ Polynomial.X),
      mul_left_comm c (algebraMap S _ Polynomial.X),
      mul_left_comm c (algebraMap S _ h * envCX p P i), ← mul_add]
  have hQu : Commute (LinearMap.mulLeft S c) ((isUnit_envQAlpha p P i).unit : _ˣ).val := by
    rw [IsUnit.unit_spec]; exact hQ
  have hQu_inv : Commute (LinearMap.mulLeft S c) ((isUnit_envQAlpha p P i).unit⁻¹ : _ˣ).val :=
    hQu.units_inv_right
  have hQzpow (k : ℤ) : Commute (LinearMap.mulLeft S c) (((isUnit_envQAlpha p P i).unit ^ k : _ˣ).val) := by
    cases k with
    | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using
        hQu.pow_right m
    | negSucc m => simpa only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] using
        hQu_inv.pow_right (m + 1)
  have hqInt : Commute (LinearMap.mulLeft S c) (qIntOp a (isUnit_envQAlpha p P i).unit) := by
    unfold qIntOp
    split_ifs
    · refine Commute.sum_right _ _ _ fun k _ ↦ by simpa only [zpow_natCast] using hQzpow (k : ℤ)
    · exact (Commute.sum_right _ _ _ fun k _ ↦ hQzpow _).neg_right
  have hB : Commute (LinearMap.mulLeft S c) ((isUnit_paramB p P a ha i).unit : _ˣ).val := by
    rw [IsUnit.unit_spec]
    exact (hmul _).mul_right hqInt
  exact hB.units_inv_right

end Sec7cGraphParamHelpers

/-- Paper: Complete Lemma A.7.2.3, p. 574. The map (A.7.2.3) is bijective in every degree. -/
theorem graphParam_bijective (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (r : ℕ) :
    Function.Bijective (graphParam p P a ha r) := by
  let L (J : Fin r ↪o Fin P.n) : List (Module.End S (envelopeComplete p (P.idealAt p)))ˣ :=
    List.ofFn fun k : Fin r ↦ (isUnit_paramB p P a ha (J k)).unit
  have hmap (J : Fin r ↪o Fin P.n) :
      (List.ofFn fun k : Fin r ↦ ((isUnit_paramB p P a ha (J k)).unit⁻¹ : _ˣ).val) =
        (L J).map fun u ↦ (u⁻¹ : _ˣ).val := by
    dsimp only [L]
    rw [List.map_ofFn]
    rfl
  let inv : ((Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) →
      ((Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) :=
    fun η J ↦ (envParam p P a ha).symm (((L J).map fun u ↦ u.val).reverse.prod (η J))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun ω ↦ funext fun J ↦ ?_, fun η ↦ funext fun J ↦ ?_⟩
  · simp only [inv, graphParam, AddMonoidHom.mk'_apply]
    rw [hmap J, ← mul_apply_eq_comp, sec7c_list_units_mul_inv (L J), one_apply_eq_self,
      RingEquiv.symm_apply_apply]
  · simp only [inv, graphParam, AddMonoidHom.mk'_apply]
    rw [RingEquiv.apply_symm_apply, hmap J, ← mul_apply_eq_comp,
      sec7c_list_units_inv_mul (L J), one_apply_eq_self]

/-- Paper: Complete Lemma A.7.2.3, p. 574 ("semilinear"), scalars from `S`. The map (A.7.2.3) is semilinear for
`s_a` on `S`: `s • ω ↦ s_a(s) • (7.2.3)(ω)`. -/
theorem param_scalar (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (r : ℕ) (s : S)
    (ω : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) :
    graphParam p P a ha r (s • ω) =
      envParam p P a ha (algebraMap S _ s) • graphParam p P a ha r ω := by
  let sub : Subring (envelopeComplete p (P.idealAt p)) :=
    { carrier := {c | ∀ (i : Fin P.n) (x : envelopeComplete p (P.idealAt p)),
        jacksonComplete p (P.idealAt p) i (c * x) = c * jacksonComplete p (P.idealAt p) i x}
      mul_mem' := fun {c₁ c₂} h₁ h₂ i x ↦ by rw [mul_assoc, h₁, h₂, mul_assoc]
      one_mem' := fun i x ↦ by rw [one_mul, one_mul]
      add_mem' := fun {c₁ c₂} h₁ h₂ i x ↦ by
        rw [add_mul, (jacksonComplete p (P.idealAt p) i).map_add, h₁, h₂, add_mul]
      zero_mem' := fun i x ↦ by rw [zero_mul, (jacksonComplete p (P.idealAt p) i).map_zero, zero_mul]
      neg_mem' := fun {c} hc i x ↦ by
        rw [neg_mul, (jacksonComplete p (P.idealAt p) i).map_neg, hc, neg_mul] }
  have hS : ∀ t : S, algebraMap S (envelopeComplete p (P.idealAt p)) t ∈ sub := fun t i x ↦ by
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact (jacksonComplete p (P.idealAt p) i).map_smul t x
  have hq : ((isUnit_envCq p P).unit : envelopeComplete p (P.idealAt p)) ∈ sub := by
    rw [IsUnit.unit_spec]; exact hS Polynomial.X
  have hqinv : (((isUnit_envCq p P).unit⁻¹ : _ˣ) : envelopeComplete p (P.idealAt p)) ∈ sub := by
    intro i x
    let q := (isUnit_envCq p P).unit
    have h1 : (q : _) * jacksonComplete p (P.idealAt p) i ((q⁻¹ : _ˣ).val * x) =
        (q : _) * ((q⁻¹ : _ˣ).val * jacksonComplete p (P.idealAt p) i x) := by
      rw [← hq i, ← mul_assoc, Units.mul_inv, one_mul, ← mul_assoc, Units.mul_inv, one_mul]
    have h2 := congrArg ((q⁻¹ : _ˣ).val * ·) h1
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at h2
    exact h2
  have hqa : (((isUnit_envCq p P).unit ^ a : _ˣ) : envelopeComplete p (P.idealAt p)) ∈ sub := by
    cases a with
    | ofNat m =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using sub.pow_mem hq m
    | negSucc m =>
      simpa only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] using sub.pow_mem hqinv (m + 1)
  have hmem : envParam p P a ha (algebraMap S _ s) ∈ sub := by
    induction s using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [(algebraMap S _).map_add, (envParam p P a ha).map_add]
      exact sub.add_mem h₁ h₂
    | monomial n c =>
      have h1 : Polynomial.monomial n c = (c : S) * Polynomial.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, eq_intCast]
      rw [h1, (algebraMap S _).map_mul, (algebraMap S _).map_pow,
        (envParam p P a ha).map_mul, (envParam p P a ha).map_pow,
        (param_spec p P a ha).2]
      refine sub.mul_mem ?_ (sub.pow_mem hqa n)
      have hc : envParam p P a ha (algebraMap S _ (c : S)) = algebraMap S _ (c : S) := by
        rw [map_intCast, map_intCast]
      rw [hc]
      exact hS (c : S)
  funext J
  change (List.ofFn fun k : Fin r ↦ ((isUnit_paramB p P a ha (J k)).unit⁻¹ : _ˣ).val).prod
      (envParam p P a ha (algebraMap S _ s * ω J)) =
    envParam p P a ha (algebraMap S _ s) *
      (List.ofFn fun k : Fin r ↦ ((isUnit_paramB p P a ha (J k)).unit⁻¹ : _ˣ).val).prod
        (envParam p P a ha (ω J))
  rw [(envParam p P a ha).map_mul]
  have hcomm := sec7c_commute_list_prod (LinearMap.mulLeft S (envParam p P a ha (algebraMap S _ s)))
    (List.ofFn fun k : Fin r ↦ ((isUnit_paramB p P a ha (J k)).unit⁻¹ : _ˣ).val) (by
      intro T hT
      rw [List.mem_ofFn] at hT
      obtain ⟨k, rfl⟩ := hT
      exact sec7c_commute_paramB_inv p P a ha (J k) _ (hmem (J k)))
  exact (LinearMap.congr_fun hcomm (envParam p P a ha (ω J))).symm

section

private theorem sw340_r49_jackson_mul (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (c x : envelopeAlg p I) :
    jackson p I i (c * x) = c * jackson p I i x +
      jackson p I i c * (x + (algebraMap _ (envelopeAlg p I)
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i)) * jackson p I i x) := by
  apply Subtype.ext
  apply sec7c_ploc_cancel_hX p i
  have hsc (y : envelopeAlg p I) : locScaling p i y =
      (y : Localization ((toricAmbient p e).denoms p)) +
        algebraMap (MvPolynomial (Fin e) (Sp p)) _
          (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i) *
          (jackson p I i y : Localization ((toricAmbient p e).denoms p)) := by
    rw [jackson_spec]
    abel
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [jackson_spec p I i (c * x), Subalgebra.coe_mul, (locScaling p i).map_mul, hsc c, hsc x]
  ring

private theorem sw340_r49_jacksonComplete_mul_of_eq_zero (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) {c : envelopeComplete p I}
    (hc : jacksonComplete p I i c = 0) (x : envelopeComplete p I) :
    jacksonComplete p I i (c * x) = c * jacksonComplete p I i x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨c₀, hc₀⟩ := Ideal.Quotient.mk_surjective (c.val n)
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (x.val n)
  let π := Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n n)
  have hprod : (c * x).val n = π (c₀ * x₀) := by
    rw [π.map_mul, hc₀, hx₀]
    rfl
  have hzero := jacksonComplete_spec p I i c n c₀ hc₀.symm
  rw [hc] at hzero
  change 0 = π (jackson p I i c₀) at hzero
  rw [jacksonComplete_spec p I i _ n _ hprod, sw340_r49_jackson_mul, π.map_add, π.map_mul, π.map_mul,
    ← hzero, zero_mul, add_zero]
  change π c₀ * π (jackson p I i x₀) = c.val n * (jacksonComplete p I i x).val n
  rw [hc₀, jacksonComplete_spec p I i x n x₀ hx₀.symm]

private theorem sw340_r49_envParam_horizontal (p : Nat.Primes) (P : ZPres)
    (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (i : Fin P.n)
    {c : envelopeComplete p (P.idealAt p)} (hc : jacksonComplete p (P.idealAt p) i c = 0) :
    jacksonComplete p (P.idealAt p) i (envParam p P a ha c) = 0 := by
  let J : Fin 1 ↪o Fin P.n := OrderEmbedding.ofStrictMono (fun _ ↦ i) (by
    intro j k hjk
    exact (ne_of_lt hjk (Subsingleton.elim j k)).elim)
  have heq := congrFun (graphParam_cochain p P a ha 0 (fun _ ↦ c)) J
  have hJ : J 0 = i := rfl
  have happly (b : envelopeComplete p (P.idealAt p)) :
      ADII.jacksonDifferential (jacksonComplete p (P.idealAt p)) 0 (fun _ ↦ b) J =
        jacksonComplete p (P.idealAt p) i b := by
    rw [sec7c_jd_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul, hJ]
  simp only [graphParam, AddMonoidHom.mk'_apply, List.ofFn_zero, List.prod_nil, one_apply_eq_self] at heq
  rw [happly, happly, hc, map_zero, map_zero] at heq
  exact heq

end

/-- Paper: Complete Lemma A.7.2.3, p. 574 ("semilinear"), extended by continuity to the completed scalars. For
every coefficient `s` killed by all Jackson operators (in particular the image of `ℤ_p⟦h⟧`), the map
(7.2.3) satisfies `s • ω ↦ s_a(s) • (7.2.3)(ω)`. -/
theorem param_scale (P : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (r : ℕ)
    (s : envelopeComplete p (P.idealAt p))
    (_hs : ∀ i : Fin P.n, jacksonComplete p (P.idealAt p) i s = 0)
    (ω : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) :
    graphParam p P a ha r (s • ω) = envParam p P a ha s • graphParam p P a ha r ω := by
  funext J
  let c := envParam p P a ha s
  let operators := List.ofFn fun k : Fin r ↦ ((isUnit_paramB p P a ha (J k)).unit⁻¹ : _ˣ).val
  change operators.prod (envParam p P a ha (s * ω J)) =
    c * operators.prod (envParam p P a ha (ω J))
  rw [map_mul]
  have hcomm := sec7c_commute_list_prod (LinearMap.mulLeft S c) operators (by
    intro T hT
    rw [List.mem_ofFn] at hT
    obtain ⟨k, rfl⟩ := hT
    exact sec7c_commute_paramB_inv p P a ha (J k) c
      (sw340_r49_jacksonComplete_mul_of_eq_zero p (P.idealAt p) (J k)
        (sw340_r49_envParam_horizontal p P a ha (J k) (_hs (J k)))))
  exact (LinearMap.congr_fun hcomm (envParam p P a ha (ω J))).symm

section Sec7cCompleteMapHelpers

open scoped Classical

private def sec7c_wedgeDet {r n : ℕ} (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem sec7c_wedgeDet_eq_zero {r n : ℕ} {I K : Fin r → Fin n} (t : Fin r)
    (ht : ∀ s, I s ≠ K t) : sec7c_wedgeDet I K = 0 := by
  rw [sec7c_wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ↓reduceIte]

private theorem sec7c_mem_range_succAbove_iff {r n : ℕ} (J : Fin (r + 1) ↪o Fin n)
    (i : Fin (r + 1)) (x : Fin n) :
    x ∈ Set.range J ↔ x = J i ∨ x ∈ Set.range (i.succAboveOrderEmb.trans J) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = i
    · exact Or.inl (congrArg J ha)
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact Or.inr ⟨b, rfl⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩

private theorem sec7c_not_mem_range_succAbove {r n : ℕ} (J : Fin (r + 1) ↪o Fin n)
    (i : Fin (r + 1)) : J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem sec7c_sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r + 1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact sec7c_not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [sec7c_mem_range_succAbove_iff J₁ i₁, sec7c_mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
    subst hJ
    exact Prod.ext rfl (J₁.injective (h₁.trans h₂.symm))
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have htK : t ∉ Finset.univ.image K := fun h ↦ hK (by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
      exact ⟨a, ha⟩)
    let s := Finset.cons t (Finset.univ.image K) htK
    have hs : s.card = r + 1 := by
      rw [Finset.card_cons, Finset.card_image_of_injective _ K.injective, Finset.card_univ,
        Fintype.card_fin]
    let i := (s.orderIsoOfFin hs).symm ⟨t, Finset.mem_cons_self _ _⟩
    have hi : s.orderEmbOfFin hs i = t := by
      simp only [i, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨(s.orderEmbOfFin hs, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact hi
    · rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      have h1 := sec7c_mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := sec7c_not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem sec7c_wedgeDet_succ_column {r n : ℕ} (I : Fin (r + 1) ↪o Fin n)
    (K : Fin (r + 1) → Fin n) (i : Fin (r + 1)) :
    sec7c_wedgeDet I K = ∑ j : Fin (r + 1), (-1 : S) ^ (j + i : ℕ) * (if I j = K i then 1 else 0) *
      sec7c_wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [sec7c_wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem sec7c_sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem sec7c_pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU)
    (E : Fin nU → M →ₗ[S] N) (hE : ∀ u, u ∉ Set.range v → E u = 0)
    (y : (Fin r ↪o Fin nT) → M) (I' : Fin (r + 1) ↪o Fin nU) :
    ∑ j : Fin (r + 1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT, sec7c_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r + 1) ↪o Fin nT, sec7c_wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r + 1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r + 1) ↪o Fin nT, sec7c_wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r + 1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r + 1), ∑ i : Fin (r + 1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          sec7c_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sec7c_wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← sec7c_sign_cancel i j]
      ring
    rw [hc, Function.comp_apply, smul_smul, hs]
  rw [Finset.sum_congr rfl fun J' _ ↦ hR J', Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  have hIu : ∀ s, (j.succAboveOrderEmb.trans I') s ≠ I' j := fun s hs ↦
    Fin.succAbove_ne j s (I'.injective hs)
  by_cases hu : I' j ∈ Set.range v
  · obtain ⟨t, ht⟩ := hu
    have hterm : ∀ (J' : Fin (r + 1) ↪o Fin nT) (i : Fin (r + 1)),
        (if I' j = v (J' i) then (1 : S) else 0) •
          sec7c_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then sec7c_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [sec7c_sum_insert_remove t (fun K ↦ sec7c_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), sec7c_wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

private theorem sec7c_envelopeCompleteMap_algebraMap_S (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (s : S) :
    envelopeCompleteMap p I ι I' hI (algebraMap S _ s) = algebraMap S _ s := by
  refine Subtype.ext (funext fun n ↦ ?_)
  have h1 : (envelopeCompleteMap p I ι I' hI (algebraMap S _ s)).val n =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI (algebraMap S (envelopeAlg p I) s)) := rfl
  have hS : envelopeAlgMap p I ι I' hI (algebraMap S (envelopeAlg p I) s) =
      algebraMap S (envelopeAlg p I') s := by
    rw [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)),
      envelopeAlgMap_algebraMap, MvPolynomial.algebraMap_apply, MvPolynomial.rename_C,
      ← MvPolynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e') (Sp p))]
  rw [h1, hS]
  rfl

private theorem sec7c_envelopeCompleteMap_jackson (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (i : Fin e) (x : envelopeComplete p I) :
    envelopeCompleteMap p I ι I' hI (jacksonComplete p I i x) =
      jacksonComplete p I' (ι i) (envelopeCompleteMap p I ι I' hI x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hj : (jacksonComplete p I i x).val n = Ideal.Quotient.mk _ (jackson p I i y) :=
    jacksonComplete_spec p I i x n y hy.symm
  have hm : (envelopeCompleteMap p I ι I' hI x).val n =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
    show Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _ (x.val n) = _
    rw [← hy]
    rfl
  have hjm : (envelopeCompleteMap p I ι I' hI (jacksonComplete p I i x)).val n =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI (jackson p I i y)) := by
    show Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _ ((jacksonComplete p I i x).val n) = _
    rw [hj]
    rfl
  rw [hjm, jacksonComplete_spec p I' (ι i) _ n _ hm, envelopeAlgMap_jackson]

private theorem sec7c_envelopeCompleteMap_jackson_new (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (j : Fin e') (hj : j ∉ Set.range ι)
    (x : envelopeComplete p I) :
    jacksonComplete p I' j (envelopeCompleteMap p I ι I' hI x) = 0 := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hm : (envelopeCompleteMap p I ι I' hI x).val n =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
    show Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _ (x.val n) = _
    rw [← hy]
    rfl
  rw [jacksonComplete_spec p I' j _ n _ hm, envelopeAlgMap_jackson_new p I ι I' hI j hj y]
  rfl

end Sec7cCompleteMapHelpers

open scoped Classical in
/-- Paper: Complete proof of Lemma A.7.2.3, p. 574, with Lemma 7.1.3. The cochain map `E_p(P, I_P) → E_p(P', I_{P'})` of
complete Aomoto–Jackson complexes induced by an arrow of presentations: renaming on coefficients
(`envelopeCompleteMap`) and signed minors on exterior symbols (as `signedPrimeMap`). -/
theorem exists_completeMap {P P' : ZPres} (f : P ⟶ P') :
    ∃ G : completeComplex p (P.idealAt p) ⟶ completeComplex p (P'.idealAt p),
      ∀ r (J : Fin r ↪o Fin P.n) (K : Fin r ↪o Fin P'.n) (b : envelopeComplete p (P.idealAt p)),
        ((G.f r).hom (fun I ↦ if I = J then b else 0) : (Fin r ↪o Fin P'.n) → _) K =
          (Matrix.of fun i j : Fin r ↦ if K i = f.vars (J j) then (1 : S) else 0).det •
            envelopeCompleteMap p _ f.vars _ (idealAt_le_comap p f) b := by
  let g : envelopeComplete p (P.idealAt p) →ₗ[S] envelopeComplete p (P'.idealAt p) :=
    { toFun := envelopeCompleteMap p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f)
      map_add' := (envelopeCompleteMap p _ f.vars _ (idealAt_le_comap p f)).map_add
      map_smul' := fun s x ↦ by
        change envelopeCompleteMap p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f)
            (algebraMap S (envelopeComplete p (P.idealAt p)) s * x) =
          algebraMap S (envelopeComplete p (P'.idealAt p)) s *
            envelopeCompleteMap p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f) x
        rw [(envelopeCompleteMap p _ f.vars _ _).map_mul, sec7c_envelopeCompleteMap_algebraMap_S] }
  let formMap (r : ℕ) :
      ((Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) →ₗ[S]
        ((Fin r ↪o Fin P'.n) → envelopeComplete p (P'.idealAt p)) :=
    LinearMap.pi fun K ↦ ∑ J : Fin r ↪o Fin P.n,
      sec7c_wedgeDet K (f.vars ∘ J) • (g.comp (LinearMap.proj J))
  have hformMap_apply (r : ℕ) (ω : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p))
      (K : Fin r ↪o Fin P'.n) :
      formMap r ω K = ∑ J : Fin r ↪o Fin P.n, sec7c_wedgeDet K (f.vars ∘ J) • g (ω J) := by
    simp only [formMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
  have hcomm (r : ℕ) (ω : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) :
      ADII.jacksonDifferential (jacksonComplete p (P'.idealAt p)) r (formMap r ω) =
        formMap (r + 1) (ADII.jacksonDifferential (jacksonComplete p (P.idealAt p)) r ω) := by
    funext I'
    rw [sec7c_jd_apply, hformMap_apply]
    have hL : ∑ j : Fin (r + 1), ((-1 : ℤ) ^ j.val) •
          jacksonComplete p (P'.idealAt p) (I' j) (formMap r ω (j.succAboveOrderEmb.trans I')) =
        ∑ j : Fin (r + 1), (-1 : S) ^ (j : ℕ) •
          ∑ K : Fin r ↪o Fin P.n, sec7c_wedgeDet (j.succAboveOrderEmb.trans I') (f.vars ∘ K) •
            (jacksonComplete p (P'.idealAt p) (I' j) ∘ₗ g) (ω K) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hformMap_apply,
        show jacksonComplete p (P'.idealAt p) (I' j) (∑ J, _) =
          ∑ J, jacksonComplete p (P'.idealAt p) (I' j) _ from
            sec7c_addHom_map_sum (jacksonComplete p (P'.idealAt p) (I' j)).toAddMonoidHom Finset.univ _]
      have hsign (x : envelopeComplete p (P'.idealAt p)) :
          ((-1 : ℤ) ^ j.val) • x = (-1 : S) ^ (j : ℕ) • x := by
        rw [zsmul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one, Int.cast_pow,
          Int.cast_neg, Int.cast_one]
      rw [hsign]
      congr 1
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      exact (jacksonComplete p (P'.idealAt p) (I' j)).map_smul _ _
    have hR : ∑ J' : Fin (r + 1) ↪o Fin P.n, sec7c_wedgeDet I' (f.vars ∘ J') •
          g (ADII.jacksonDifferential (jacksonComplete p (P.idealAt p)) r ω J') =
        ∑ J' : Fin (r + 1) ↪o Fin P.n, sec7c_wedgeDet I' (f.vars ∘ J') •
          ∑ i : Fin (r + 1), (-1 : S) ^ (i : ℕ) •
            (jacksonComplete p (P'.idealAt p) (f.vars (J' i)) ∘ₗ g)
              (ω (i.succAboveOrderEmb.trans J')) := by
      refine Finset.sum_congr rfl fun J' _ ↦ ?_
      congr 1
      rw [sec7c_jd_apply,
        show g (∑ i, _) = ∑ i, g _ from sec7c_addHom_map_sum g.toAddMonoidHom Finset.univ _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsign (x : envelopeComplete p (P.idealAt p)) :
          ((-1 : ℤ) ^ i.val) • x = (-1 : S) ^ (i : ℕ) • x := by
        rw [zsmul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one, Int.cast_pow,
          Int.cast_neg, Int.cast_one]
      rw [hsign, g.map_smul]
      congr 1
      exact sec7c_envelopeCompleteMap_jackson p (P.idealAt p) f.vars (P'.idealAt p)
        (idealAt_le_comap p f) (J' i) _
    rw [hL, hR]
    exact sec7c_pullback_comm_core f.vars
      (fun u ↦ jacksonComplete p (P'.idealAt p) u ∘ₗ g)
      (fun u hu ↦ LinearMap.ext fun x ↦
        sec7c_envelopeCompleteMap_jackson_new p (P.idealAt p) f.vars (P'.idealAt p)
          (idealAt_le_comap p f) u hu x)
      ω I'
  refine ⟨CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (formMap r)) (fun r ↦ ?_), fun r J K b ↦ ?_⟩
  · dsimp only [completeComplex, ADII.jacksonComplex]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun ω ↦ (hcomm r ω).symm)
  · refine (hformMap_apply r _ K).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun I _ hI ↦ ?_).trans ?_
    · rw [ite_eq_right hI, g.map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574. The map of complete entries induced by an arrow. -/
def completeMap {P P' : ZPres} (f : P ⟶ P') :
    completeComplex p (P.idealAt p) ⟶ completeComplex p (P'.idealAt p) :=
  (exists_completeMap p f).choose

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574 ("compatible with graph factor inclusions"). The map (A.7.2.3)
commutes with the maps induced by arrows of presentations. -/
theorem graphParam_natural {P P' : ZPres} (f : P ⟶ P') (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (r : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) :
    ((completeMap p f).f r).hom (graphParam p P a ha r ω) =
      graphParam p P' a ha r (((completeMap p f).f r).hom ω) := by
  sorry

/-- Paper: Complete proof of Proposition A.7.2.4, p. 574, with display (A.7.1.4). The external product of complete
primewise entries, `b dx_U ⊗ c dy_V ↦ bc dx_U ∧ dy_V`. -/
@[expose] def completeExt (P P' : ZPres) (r s : ℕ) :
    ((Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p)) →+
      ((Fin s ↪o Fin P'.n) → envelopeComplete p (P'.idealAt p)) →+
        ((Fin (r + s) ↪o Fin (P.tensor P').n) → envelopeComplete p ((P.tensor P').idealAt p)) :=
  extForm (k := P.n) (k' := P'.n) (A := envelopeComplete p (P.idealAt p))
    (A' := envelopeComplete p (P'.idealAt p)) (A'' := envelopeComplete p ((P.tensor P').idealAt p))
    (envelopeCompleteMap p _ (Fin.castAddEmb P'.n) _ (idealAt_le_tensor_left p P P'))
    (envelopeCompleteMap p _ (Fin.natAddEmb P.n) _ (idealAt_le_tensor_right p P P')) r s

section TensorParameterHelpers

private def w353_12_tensorLeft (P P' : ZPres) : P ⟶ P.tensor P' :=
  { base := CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      P.R.ring →ₐ[ℤ] P.R.ring ⊗[ℤ] P'.R.ring).toRingHom
    vars := Fin.castAddEmb P'.n
    comm := by
      apply MvPolynomial.algHom_ext
      intro i
      change (P.tensor P').ε (MvPolynomial.rename (Fin.castAdd P'.n) (MvPolynomial.X i)) =
        P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P'.R.ring)
      rw [MvPolynomial.rename_X]
      exact (MvPolynomial.aeval_X _ _).trans (Fin.append_left _ _ i) }

private def w353_12_tensorRight (P P' : ZPres) : P' ⟶ P.tensor P' :=
  { base := CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      P'.R.ring →ₐ[ℤ] P.R.ring ⊗[ℤ] P'.R.ring).toRingHom
    vars := Fin.natAddEmb P.n
    comm := by
      apply MvPolynomial.algHom_ext
      intro j
      change (P.tensor P').ε (MvPolynomial.rename (Fin.natAdd P.n) (MvPolynomial.X j)) =
        (1 : P.R.ring) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j)
      rw [MvPolynomial.rename_X]
      exact (MvPolynomial.aeval_X _ _).trans (Fin.append_right _ _ j) }

private def w353_12_paramWeight (p : Nat.Primes) (P : ZPres) (a : ℤ)
    (ha : ¬ ((p : ℕ) : ℤ) ∣ a) {r : ℕ} (J : Fin r ↪o Fin P.n) :
    Module.End S (envelopeComplete p (P.idealAt p)) :=
  (List.ofFn fun k : Fin r ↦ ((isUnit_paramB p P a ha (J k)).unit⁻¹).val).prod

open scoped Classical in
private theorem w353_12_param_map_symbol (p : Nat.Primes) {P P' : ZPres} (f : P ⟶ P')
    (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) {r : ℕ}
    (U : Fin r ↪o Fin P.n) (V : Fin r ↪o Fin P'.n)
    (hV : ∀ j, V j = f.vars (U j)) (b : envelopeComplete p (P.idealAt p)) :
    let g := envelopeCompleteMap p _ f.vars _ (idealAt_le_comap p f)
    w353_12_paramWeight p P' a ha V (envParam p P' a ha (g b)) =
      g (w353_12_paramWeight p P a ha U (envParam p P a ha b)) := by
  let g := envelopeCompleteMap p _ f.vars _ (idealAt_le_comap p f)
  let ω (c : envelopeComplete p (P.idealAt p)) (J : Fin r ↪o Fin P.n) :=
    if J = U then c else 0
  have hdet : (Matrix.of fun i j : Fin r ↦ if V i = f.vars (U j) then (1 : S) else 0).det = 1 := by
    have hm : (Matrix.of fun i j : Fin r ↦ if V i = f.vars (U j) then (1 : S) else 0) = 1 := by
      ext i j
      simp only [Matrix.of_apply, hV, f.vars.injective.eq_iff, U.injective.eq_iff, Matrix.one_apply]
    rw [hm, Matrix.det_one]
  have hmap (c) : ((completeMap p f).f r).hom (ω c) V = g c := by
    exact ((exists_completeMap p f).choose_spec r U V c).trans (by rw [hdet, one_smul])
  have hpoint (c) : graphParam p P a ha r (ω c) =
      ω (w353_12_paramWeight p P a ha U (envParam p P a ha c)) := by
    funext J
    simp only [graphParam, AddMonoidHom.mk'_apply, ω, w353_12_paramWeight]
    split_ifs with hJU
    · subst J
      rfl
    · rw [map_zero, map_zero]
  have hn := congrFun (graphParam_natural p f a ha r (ω b)) V
  rw [hpoint, hmap] at hn
  have hr : graphParam p P' a ha r (((completeMap p f).f r).hom (ω b)) V =
      w353_12_paramWeight p P' a ha V (envParam p P' a ha (g b)) := by
    simp only [graphParam, AddMonoidHom.mk'_apply, w353_12_paramWeight, hmap]
  exact (hn.trans hr).symm

private theorem w353_12_param_map_coeff (p : Nat.Primes) {P P' : ZPres} (f : P ⟶ P')
    (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (b : envelopeComplete p (P.idealAt p)) :
    let g := envelopeCompleteMap p _ f.vars _ (idealAt_le_comap p f)
    envParam p P' a ha (g b) = g (envParam p P a ha b) := by
  let U : Fin 0 ↪o Fin P.n := OrderEmbedding.ofStrictMono Fin.elim0 (fun {x} ↦ x.elim0)
  let V : Fin 0 ↪o Fin P'.n := OrderEmbedding.ofStrictMono Fin.elim0 (fun {x} ↦ x.elim0)
  simpa only [w353_12_paramWeight, List.ofFn_zero, List.prod_nil, one_apply_eq_self] using
    w353_12_param_map_symbol p f a ha U V (fun j ↦ j.elim0) b

private theorem w353_12_paramWeight_mul (p : Nat.Primes) (P : ZPres) (a : ℤ)
    (ha : ¬ ((p : ℕ) : ℤ) ∣ a) {r : ℕ} (J : Fin r ↪o Fin P.n)
    (c x : envelopeComplete p (P.idealAt p))
    (hc : ∀ i, jacksonComplete p (P.idealAt p) (J i) c = 0) :
    w353_12_paramWeight p P a ha J (c * x) = c * w353_12_paramWeight p P a ha J x := by
  have h := sec7c_commute_list_prod (LinearMap.mulLeft S c)
    (List.ofFn fun k : Fin r ↦ ((isUnit_paramB p P a ha (J k)).unit⁻¹).val) (by
      intro T hT
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
      exact sec7c_commute_paramB_inv p P a ha (J i) c
        (sw340_r49_jacksonComplete_mul_of_eq_zero p (P.idealAt p) (J i) (hc i)))
  exact (LinearMap.congr_fun h x).symm

end TensorParameterHelpers

/-- Paper: Complete proof of Proposition A.7.2.4, p. 574 ("each `B_{i,a}` in the first factor acts on `b` alone,
since the scaling `αᵢ` fixes `c` ... `s_a` itself respects products"). The map (7.2.3) preserves
external products. -/
theorem graphParam_ext (P P' : ZPres) (a : ℤ) (ha : ¬ ((p : ℕ) : ℤ) ∣ a) (r s : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p))
    (η : (Fin s ↪o Fin P'.n) → envelopeComplete p (P'.idealAt p)) :
    graphParam p (P.tensor P') a ha (r + s) (completeExt p P P' r s ω η) =
      completeExt p P P' r s (graphParam p P a ha r ω) (graphParam p P' a ha s η) := by
  let T := P.tensor P'
  let f := w353_12_tensorLeft P P'
  let f' := w353_12_tensorRight P P'
  let g := envelopeCompleteMap p _ f.vars _ (idealAt_le_comap p f)
  let g' := envelopeCompleteMap p _ f'.vars _ (idealAt_le_comap p f')
  funext W
  change w353_12_paramWeight p T a ha W (envParam p T a ha (extForm g g' r s ω η W)) =
    extForm g g' r s (graphParam p P a ha r ω) (graphParam p P' a ha s η) W
  by_cases hW : ∃ UV : (Fin r ↪o Fin P.n) × (Fin s ↪o Fin P'.n), concatEmb UV.1 UV.2 = W
  · obtain ⟨⟨U, V⟩, rfl⟩ := hW
    let U' : Fin r ↪o Fin T.n := OrderEmbedding.ofStrictMono
      (fun k ↦ Fin.castAdd P'.n (U k)) (fun _ _ hkl ↦ U.strictMono hkl)
    let V' : Fin s ↪o Fin T.n := OrderEmbedding.ofStrictMono
      (fun k ↦ Fin.natAdd P.n (V k)) (fun _ _ hkl ↦ Nat.add_lt_add_left (V.strictMono hkl) _)
    have hU (i : Fin r) : U' i = f.vars (U i) := rfl
    have hV (j : Fin s) : V' j = f'.vars (V j) := rfl
    have hUL (i : Fin r) : concatEmb U V (Fin.castLE (Nat.le_add_right r s) i) = U' i := by
      change concatEmb U V (Fin.castAdd s i) = _
      simp only [concatEmb, OrderEmbedding.coe_ofStrictMono, Fin.addCases_left]
      rfl
    have hVR (j : Fin s) : concatEmb U V (Fin.natAdd r j) = V' j := by
      simp only [concatEmb, OrderEmbedding.coe_ofStrictMono, Fin.addCases_right]
      rfl
    have hweights : w353_12_paramWeight p T a ha (concatEmb U V) =
        w353_12_paramWeight p T a ha U' * w353_12_paramWeight p T a ha V' := by
      let B (j : Fin T.n) : Module.End S (envelopeComplete p (T.idealAt p)) :=
        ((isUnit_paramB p T a ha j).unit⁻¹).val
      change (List.ofFn fun k ↦ B (concatEmb U V k)).prod =
        (List.ofFn fun k ↦ B (U' k)).prod * (List.ofFn fun k ↦ B (V' k)).prod
      rw [List.ofFn_add, List.prod_append]
      have hL : (fun i : Fin r ↦ B (concatEmb U V (Fin.castLE (Nat.le_add_right r s) i))) =
          (fun i ↦ B (U' i)) := funext fun i ↦ congrArg B (hUL i)
      have hR : (fun j : Fin s ↦ B (concatEmb U V (Fin.natAdd r j))) =
          (fun j ↦ B (V' j)) := funext fun j ↦ congrArg B (hVR j)
      rw [hL, hR]
    have hleft (x : envelopeComplete p (P'.idealAt p)) (i : Fin r) :
        jacksonComplete p (T.idealAt p) (U' i) (g' x) = 0 := by
      apply sec7c_envelopeCompleteMap_jackson_new
      rintro ⟨j, hj⟩
      have hh := congrArg Fin.val hj
      change P.n + j.val = (U i).val at hh
      have hb := (U i).isLt
      omega
    have hright (x : envelopeComplete p (P.idealAt p)) (j : Fin s) :
        jacksonComplete p (T.idealAt p) (V' j) (g x) = 0 := by
      apply sec7c_envelopeCompleteMap_jackson_new
      rintro ⟨i, hi⟩
      have hh := congrArg Fin.val hi
      change i.val = P.n + (V j).val at hh
      have hb := i.isLt
      omega
    rw [extForm_concat, extForm_concat, hweights, mul_apply_eq_comp, map_mul,
      w353_12_param_map_coeff p f a ha, w353_12_param_map_coeff p f' a ha,
      w353_12_paramWeight_mul p T a ha V' _ _ (hright _)]
    have hl := w353_12_param_map_symbol p f a ha U U' hU (ω U)
    have hr := w353_12_param_map_symbol p f' a ha V V' hV (η V)
    dsimp only at hl hr
    rw [← w353_12_param_map_coeff p f' a ha, hr,
      mul_comm (g (envParam p P a ha (ω U))), w353_12_paramWeight_mul p T a ha U' _ _ (hleft _),
      ← w353_12_param_map_coeff p f a ha, hl, mul_comm]
    rfl
  · have hzero (ξ : (Fin r ↪o Fin P.n) → envelopeComplete p (P.idealAt p))
        (ζ : (Fin s ↪o Fin P'.n) → envelopeComplete p (P'.idealAt p)) :
        extForm g g' r s ξ ζ W = 0 := by
      simp only [extForm, AddMonoidHom.mk'_apply, extFormFun, hW, ↓reduceDIte]
    rw [hzero, hzero, map_zero, map_zero]

end Parameter

end Masullo.ADI.Scholze
