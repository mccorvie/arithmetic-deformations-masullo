module

public import Masullo.PartIII.Chapter4.EtaleComparison.EtaleRealization
public import Masullo.PartIII.Chapter4.FormalGroupDerivative
public import Masullo.PartIII.Chapter4.SmallerLocalComplex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.Kaehler

/-! Complete, Part III, Chapter 4, §III.4.4.4 ("What happens on the affine line"), pp. 342–343.

* `cupPolynomial`: the integral cocycle `C_p(z_1, z_2) = ((z_1+z_2)^p - z_1^p - z_2^p)/p` of
  (III.4.4.4.1), p. 342, the division being performed in the integer polynomial ring.
* `qFactorialVal_lt_of_ramification`: the valuation computation of the proof — in the range
  `p ≤ n ≤ 2p-2` the coefficient of the divided basis has valuation `e - w_Q(n) > 0` as soon as
  `e f_v > 1`, which is what produces the subgroup `α_p`.
* Theorem III.4.4.4.1 (cohomology in arbitrarily high degrees), p. 342, with its two printed
  consequences: no bounded complex of flat modules is a chart on the affine line, and in
  particular the two-term derivative complex `C_{G,g}(R)` does not compute `GΩ_R`.
* Example III.4.4.4.2 (an inert prime), p. 343: the arithmetic of `w_9`, the cocycle `C_3`, and
  the specialization to `ℤ[i]` at `(3)` (divided envelope, unit scalar factorial, the operator
  `∂^{[3]}`).
* Remark III.4.4.4.3 (rationalization at the origin), p. 343, on the special-fibre factorial
  diagonal of the affine line.

The valuation argument of the proof of III.4.4.4.1 is on p. 343; the statement, the cocycle
`C_p` and the consequences are on p. 342. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Scholze Masullo.ADII.Higher
open scoped TensorProduct

attribute [local instance 0] HasDerivedCategory.standard

/-! ### The integral cocycle `C_p` -/

section CupCocycle

/-- Paper: Complete (III.4.4.4.1), p. 342. The integral polynomial cocycle

`C_p(z_1, z_2) = ((z_1 + z_2)^p - z_1^p - z_2^p)/p`,

written out in the divided binomial basis; the division is performed in the integer polynomial
ring before any reduction. -/
@[expose] def cupPolynomial (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ Finset.Ioo 0 p, MvPolynomial.C ((p.choose i / p : ℕ) : ℤ) *
    MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (p - i)

/-- Paper: Complete (III.4.4.4.1), p. 342. `C_p` is the displayed quotient: multiplying it by
`p` returns `(z_1 + z_2)^p - z_1^p - z_2^p`, because `p` divides every intermediate binomial
coefficient of a prime exponent. -/
theorem cupPolynomial_spec (p : ℕ) (hp : p.Prime) :
    MvPolynomial.C (p : ℤ) * cupPolynomial p =
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p - MvPolynomial.X 0 ^ p -
        MvPolynomial.X (1 : Fin 2) ^ p := by
  unfold cupPolynomial
  have hI : Finset.Ioo 0 p = Finset.Ico 1 p := by ext; simp; omega
  rw [Finset.mul_sum, add_pow, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by have := hp.pos; omega),
    Finset.sum_Ico_succ_top (by have := hp.pos; omega), hI]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_self, Nat.sub_self, Nat.sub_zero, zero_add]
  have key : ∀ i ∈ Finset.Ico 1 p, (MvPolynomial.C (p : ℤ) *
      (MvPolynomial.C ((p.choose i / p : ℕ) : ℤ) * MvPolynomial.X 0 ^ i * MvPolynomial.X (1 : Fin 2) ^ (p - i)) :
      MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (p - i) * ((p.choose i : ℕ) : MvPolynomial (Fin 2) ℤ) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have hd : p ∣ p.choose i := Nat.Prime.dvd_choose_self hp (by omega) hi2
    have : ((p.choose i : ℕ) : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C (p : ℤ) * MvPolynomial.C ((p.choose i / p : ℕ) : ℤ) := by
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd]; simp
    rw [this]; ring
  rw [Finset.sum_congr rfl key]
  ring

/-- Paper: Complete (III.4.4.4.1), p. 342. Associativity of addition gives the cocycle
identity for `C_p` on the normalized bar complex. The residue characteristic `p` is prime: for a
composite exponent the integer division in `cupPolynomial` truncates (at `p = 4` the
coefficient `6 / 4` is `1`, and the two sides differ at `(1, 1, 2)`: `48 + 3` against
`39 + 14`). -/
theorem cupPolynomial_cocycle (p : ℕ) (hp : p.Prime) :
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 2]
          (cupPolynomial p) : MvPolynomial (Fin 3) ℤ) +
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (cupPolynomial p) =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 2]
          (cupPolynomial p) +
        MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2] (cupPolynomial p) := by
  have h := cupPolynomial_spec p hp
  have hs : ∀ f : Fin 2 → MvPolynomial (Fin 3) ℤ,
      (p : MvPolynomial (Fin 3) ℤ) * MvPolynomial.aeval f (cupPolynomial p) =
        (f 0 + f 1) ^ p - f 0 ^ p - f 1 ^ p := by
    intro f
    have := congrArg (MvPolynomial.aeval f) h
    simpa using this
  have hne : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply mul_left_cancel₀ hne
  rw [mul_add, mul_add, hs, hs, hs, hs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Paper: Complete Theorem III.4.4.4.1, proof, p. 343. The valuation computation behind the
subgroup `α_p`: for a decomposition of `n` into two parts both smaller than `p` one has
`p ≤ n ≤ 2p - 2`, where the binomial coefficient has `p`-valuation one, so that the
coefficient `ϖ^{e - w_Q(n)}` of the divided basis is a nonunit exactly when `e f_v > 1`. -/
theorem qFactorialVal_lt_of_ramification (p e f Q n : ℕ) (hp : p.Prime) (hQ : Q = p ^ f)
    (hf : 1 ≤ f) (hef : 1 < e * f) (hn : p ≤ n) (hn' : n ≤ 2 * p - 2) :
    qFactorialVal Q n < e := by
  have hp2 := hp.two_le
  have hnp : n < p ^ 2 := by
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    rw [sq]; omega
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hsum : qFactorialVal Q n = n / Q ^ 1 := by
    unfold qFactorialVal
    refine Finset.sum_eq_single_of_mem 1 h1 fun j hj hj1 => ?_
    have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.1 hj).1; omega
    apply Nat.div_eq_of_lt
    calc n < p ^ 2 := hnp
      _ ≤ p ^ (f * j) := Nat.pow_le_pow_right hp.pos (by nlinarith)
      _ = Q ^ j := by rw [hQ, pow_mul]
  rw [hsum, hQ, pow_one]
  rcases Nat.lt_or_ge 1 f with h | h
  · have : n / p ^ f = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hnp (Nat.pow_le_pow_right hp.pos h))
    rw [this]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp at hef
    · exact he
  · have hf1 : f = 1 := by omega
    subst hf1
    have : n / p ^ 1 = 1 := by
      rw [pow_one]
      apply le_antisymm
      · have : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
    rw [this]; omega

end CupCocycle

/-! ### The affine line and its deformed de Rham object -/

section AffineLine

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Sdisc" => PowerSeries (𝓞 H)
local notation "bch" => derivedBaseChangeFunctor

/-- Paper: Complete §III.4.4.4, p. 342. The residue field `k = S/(w, h)` of the special fibre,
at which the bar complex of `𝒰` is restricted. -/
@[expose] def specialResidue (w : HeightOneSpectrum (𝓞 H)) : Type :=
  Sdisc ⧸ idealWH w

instance instCommRingSpecialResidue (w : HeightOneSpectrum (𝓞 H)) :
    CommRing (specialResidue (H := H) w) :=
  inferInstanceAs (CommRing (Sdisc ⧸ idealWH w))

/-- Paper: Complete §III.4.4.4, p. 342. Characterizing equality for `specialResidue`. -/
theorem specialResidue_def (w : HeightOneSpectrum (𝓞 H)) :
    specialResidue (H := H) w = (Sdisc ⧸ idealWH w) := by rfl

section ecB_ResidueHelpers

private def ecB_constHom (w : HeightOneSpectrum (𝓞 H)) : PowerSeries (𝓞 H) →+* (𝓞 H ⧸ w.asIdeal) :=
  (Ideal.Quotient.mk w.asIdeal).comp (PowerSeries.constantCoeff)

private theorem ecB_constHom_surj (w : HeightOneSpectrum (𝓞 H)) : Function.Surjective (ecB_constHom w) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨PowerSeries.C a, by simp [ecB_constHom]⟩

private theorem ecB_constHom_ker (w : HeightOneSpectrum (𝓞 H)) :
    RingHom.ker (ecB_constHom w) = idealWH w := by
  apply le_antisymm
  · intro f hf
    have h0 : PowerSeries.constantCoeff f ∈ w.asIdeal := by
      simpa [RingHom.mem_ker, ecB_constHom, Ideal.Quotient.eq_zero_iff_mem] using hf
    have hf' : f = PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X *
        (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f) := by
      ext n
      cases n <;> simp [PowerSeries.coeff_succ_X_mul]
    rw [hf']
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h0)) (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp [RingHom.mem_ker, ecB_constHom, Ideal.Quotient.eq_zero_iff_mem, ha]
    · rw [Ideal.span_le]
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      simp [ecB_constHom]

private def ecB_equiv (w : HeightOneSpectrum (𝓞 H)) :
    (PowerSeries (𝓞 H) ⧸ idealWH w) ≃+* (𝓞 H ⧸ w.asIdeal) :=
  (Ideal.quotEquivOfEq (ecB_constHom_ker w).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ecB_constHom_surj w))

end ecB_ResidueHelpers

/-- Paper: Complete §III.4.4.4, p. 342. `k = S/(w, h) = V/ϖV`: since `t = d_{v,1}` vanishes in
`k`, the calculation also takes place on the fibre at `h = 0`. -/
theorem specialResidue_equiv (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (hϖ : Irreducible ϖ) :
    Nonempty (specialResidue (H := H) w ≃+*
      (w.adicCompletionIntegers H ⧸ Ideal.span {s.intMap ϖ})) :=
  ⟨(ecB_equiv w).trans ((HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers (K := H) w).trans
    (Ideal.quotEquivOfEq (localUniformizer_span_eq_maximalIdeal s ϖ hϖ).symm))⟩

/-- Paper: Complete §III.4.4.3.1, p. 339. The deformed de Rham object `GΩ_R` of a smooth affine
`B`-algebra: the derived `h`-adic completion of its Adams complex. -/
@[expose] def deformedDeRhamAffine (R : (smoothBAlgebras H).FullSubcategory) :
    DerivedCategory (ModuleCat.{0} Sdisc) :=
  DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.X : Sdisc)
    ((adamsComplexExtFunctor M).obj R.obj))

/-- Paper: Complete Theorem III.4.4.4.1, p. 342. The affine line `R = B[x]` as a smooth
`B`-algebra. -/
@[expose] def affineLineAlgebra (H : Type) [Field H] [NumberField H] :
    (smoothBAlgebras H).FullSubcategory :=
  ⟨CommAlgCat.of (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)),
    inferInstanceAs (Algebra.Smooth (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))⟩

/-- Paper: Complete Theorem III.4.4.4.1, p. 342. Cohomology in arbitrarily high degrees. If
`[F_v : ℚ_p] > 1` and `R = B[x]`, then

`H^{2m}(GΩ_R ⊗ᴸ_S k) ≠ 0` for every `m ≥ 1`, `k = S/(w, h)`.

The hypothesis `[F_v : ℚ_p] = e f_v > 1` is recorded, as in Theorem III.4.4.1.1, by the
failure of `e = 1` together with `Q = p`.

The class is produced by the `m`-th cup power of `C_p` on the normalized cochains of the
subgroup `α_p` of `𝒰`, on which `z` restricts to a coordinate `u` with `u^p = 0`
(`qFactorialVal_lt_of_ramification`): the coefficient of
`u_1^{p-1} u_2 u_3^{p-1} u_4 ⋯ u_{2m-1}^{p-1} u_{2m}` vanishes on every boundary, since the
outer faces omit a variable and an internal face would have to split the exponent `p`. -/
theorem deformedDeRham_affineLine_higher (hw : w.asIdeal.LiesOver v.asIdeal)
    (hef : v.asIdeal.ramificationIdx ℤ ≠ 1 ∨ v.asIdeal.absNorm ≠ residueChar v)
    (m : ℕ) (hm : 1 ≤ m) :
    ¬ IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{0} (specialResidue (H := H) w)) (2 * m : ℤ)).obj
      ((bch (Ideal.Quotient.mk (idealWH w))).obj
        (deformedDeRhamAffine M (affineLineAlgebra H)))) := by sorry

/-- Paper: Complete Theorem III.4.4.4.1, p. 342. First consequence: `GΩ_R`, the completed
cohomology of the structure sheaf of (III.4.2.4.5), admits no bounded complex of flat
`S`-modules as a chart on the affine line — a bounded flat complex has bounded derived
reduction, contradicting Theorem III.4.4.4.1. Boundedness is literal: the terms vanish outside
`[-n, n]`. (The stronger statement for complexes that are only bounded above also follows,
since the derived reduction of a bounded-above flat complex has no cohomology above `n`.) -/
theorem deformedDeRham_affineLine_no_bounded_flat (hw : w.asIdeal.LiesOver v.asIdeal)
    (hef : v.asIdeal.ramificationIdx ℤ ≠ 1 ∨ v.asIdeal.absNorm ≠ residueChar v) :
    ¬ ∃ (K : CochainComplex (ModuleCat.{0} Sdisc) ℤ) (n : ℕ),
        (∀ i : ℤ, Module.Flat Sdisc (K.X i)) ∧
        (∀ i : ℤ, (i < -(n : ℤ) ∨ (n : ℤ) < i) → IsZero (K.X i)) ∧
        Nonempty (DerivedCategory.Q.obj K ≅
          deformedDeRhamAffine M (affineLineAlgebra H)) := by sorry

/-- Paper: Complete Theorem III.4.4.4.1, p. 342. Second consequence: in particular `GΩ_R` is
not computed by the two-term derivative complex
`C_{G,g}(R) = (Ω^•_{R/B}⟦h⟧, ∑_i dx_i ∧ D_i)` of (III.4.1.2.1), for any étale frame `f` of the
affine line with Taylor lift `t`. (The terms of `C_{G,g}(R)` are finite free over `R⟦h⟧`, but not
over `S`: already the reduction modulo `h` is `B[x]`.) -/
theorem deformedDeRham_affineLine_ne_framed (hw : w.asIdeal.LiesOver v.asIdeal)
    (hef : v.asIdeal.ramificationIdx ℤ ≠ 1 ∨ v.asIdeal.absNorm ≠ residueChar v)
    (f : MvPolynomial (Fin 1) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin 1) (𝓞 H))
    (t : FrameTaylor f) :
    ¬ Nonempty (M.framedDerivedComplex t ≅
      deformedDeRhamAffine M (affineLineAlgebra H)) := by sorry

end AffineLine

/-! ### Example III.4.4.4.2: an inert prime -/

section InertExample

/-- Paper: Complete Example III.4.4.4.2, p. 343. For `F = ℚ(i)` and `v = (3)` we have `Q = 9`
and `e = 1`: at this place the divided envelope of the zero section contains `Z^9/3` but not
`Z^3/3`, since `w_9(9) = 1` while `w_9(3) = 0`. The computation uses a prime unramified over
`ℚ`, so it is independent of the ramification obstruction of Theorem III.4.1.3.1. -/
theorem inert_example_dividedEnvelope :
    qFactorialVal 9 9 = 1 ∧ qFactorialVal 9 3 = 0 := by
  refine ⟨by decide, ?_⟩
  simp only [qFactorialVal]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have h1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have h9 : (9 : ℕ) ^ 1 ≤ 9 ^ i := Nat.pow_le_pow_right (by norm_num) h1
  exact Nat.div_eq_of_lt (lt_of_lt_of_le (b := 9 ^ 1) (by norm_num) h9)

/-- Paper: Complete Example III.4.4.4.2, p. 343. At `p = 3` the first class of (III.4.4.4.1)
restricts to `u_1^2 u_2 + u_1 u_2^2`. -/
theorem cupPolynomial_three :
    cupPolynomial 3 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X (1 : Fin 2) ^ 2 := by
  have h : Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) := by decide
  simp [cupPolynomial, h, Nat.choose]
  ring

section ecB_GaussianHelpers

private def ecB_gaussLin : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.re, x.im]
  invFun f := ⟨f 0, f 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

private theorem ecB_finrank_gaussian : Module.finrank ℤ GaussianInt = 2 := by
  rw [LinearEquiv.finrank_eq ecB_gaussLin]; simp

private theorem ecB_finrank {F : Type} [Field F] [NumberField F] (hG : Nonempty (𝓞 F ≃+* GaussianInt)) :
   Module.finrank ℤ (𝓞 F) = 2 := by
  obtain ⟨e⟩ := hG
  rw [LinearEquiv.finrank_eq (e.toAddEquiv.toIntLinearEquiv), ecB_finrank_gaussian]

private theorem ecB_absNorm {F : Type} [Field F] [NumberField F] (hG : Nonempty (𝓞 F ≃+* GaussianInt))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal = Ideal.span {(3 : 𝓞 F)}) :
    v.asIdeal.absNorm = 9 := by
  have h := Ideal.absNorm_span_natCast (S := 𝓞 F) 3
  rw [ecB_finrank hG] at h
  rw [hv]
  simpa using h

end ecB_GaussianHelpers

section InertGaussian

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- Paper: Complete Example III.4.4.4.2, p. 343. The specialization to `F = ℚ(i)` (that is,
`𝓞 F ≃+* ℤ[i]`) and `v = (3)`, at any place `w` of `H` above `v`: the place `v` is inert
(`Q = 9`, `e = 1`), the localized divided envelope of the zero section contains `Z^9/3` but not
`Z^3/3`. The arithmetic of `w_9` alone (`inert_example_dividedEnvelope`) says nothing about
membership; this states the membership at the place `w`. -/
theorem gaussian_dividedEnvelope (hw : w.asIdeal.LiesOver v.asIdeal)
    (hG : Nonempty (𝓞 F ≃+* GaussianInt))
    (hv : v.asIdeal = Ideal.span {(3 : 𝓞 F)}) :
    let W := Localization.AtPrime w.asIdeal
    let E := localDividedPolynomialPiece (v := v) (w := w) (3 : W)
    v.asIdeal.absNorm = 9 ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      Polynomial.monomial 9 (3 : FractionRing W)⁻¹ ∈ E 9 ∧
      Polynomial.monomial 3 (3 : FractionRing W)⁻¹ ∉ E 3 := by sorry

/-- Paper: Complete Example III.4.4.4.2, p. 343. Under the same assumptions the scalar factorial
`c_3` of the integral model is a unit of the localization at `w` (as `w_9(3) = 0`), so the
operator `∇_{(3)} = c_3 ∂^{[3]}` of formula (III.4.2.3.7) is a unit multiple of `∂^{[3]}`. -/
theorem gaussian_scalarFactorial_isUnit (hw : w.asIdeal.LiesOver v.asIdeal)
    (hG : Nonempty (𝓞 F ≃+* GaussianInt))
    (hv : v.asIdeal = Ideal.span {(3 : 𝓞 F)}) :
    IsUnit (algebraMap (𝓞 H) (Localization.AtPrime w.asIdeal) (scalarFactorial M 3)) := by
  have hQ := ecB_absNorm hG v hv
  have h1 := (scalarFactorial_valuation M hw 3).2
  have h2 : qFactorialVal v.asIdeal.absNorm 3 = 0 := by
    rw [hQ]; exact (inert_example_dividedEnvelope).2
  rw [h2, w.valuation_of_algebraMap] at h1
  simp only [Nat.cast_zero, neg_zero, WithZero.exp_zero] at h1
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime w.asIdeal) w.asIdeal]
  exact (w.intValuation_eq_one_iff).1 h1

/-- Paper: Complete Example III.4.4.4.2, p. 343. The trivial connection operator of the standard
frame of the affine line at the one-coordinate multi-index `3` is `c_3 ∂^{[3]}`; on `x^3` it takes
the value `c_3`, a unit at `w` in the Gaussian example, whereas the first derivative of `x^3`,
`3 x^2`, reduces to zero modulo `3`. -/
theorem trivialConnectionOperators_cubic :
    (trivialConnectionOperators M (polyFrameTaylor H 1).ofFrameTaylor).op (fun _ : Fin 1 => 3)
        (MvPolynomial.X 0 ^ 3) = scalarFactorial M 3 • (1 : MvPolynomial (Fin 1) (𝓞 H)) := by
  sorry

end InertGaussian

end InertExample

/-! ### Remark III.4.4.4.3: rationalization at the origin -/

section Rationalization

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "Sdisc" => PowerSeries (𝓞 H)

/-- Paper: Complete Remark III.4.4.4.3, p. 343. Rationalization at the origin, for `F = ℚ(i)`
(that is, `𝓞 F ≃+* ℤ[i]`). On the special-fibre factorial diagonal of the affine line, with
coordinates `x_0, x_1, x_2` at the vertices (the degree-two presentation of
`specialCechComplexOfSet`), let `z_{ij} = (x_j^{p²} - x_i^{p²})/p` for each prime `p ≡ 3 mod 4`;
the hypothesis `(p) z_{p,i} = x_{i+1}^{p²} - x_i^{p²}` for `i = 0, 1` imposes the integrality of
`z_{p,i}` in the envelope before the finite quotient. The class `y` of the cochain
`∑_{p ≡ 3 mod 4} c_{p²-1} C_p(z_{01}, z_{12})` is specified level by level: at every level `r` of
the factorial system the sum over `p < m` is eventually constant, equal to the `r`-th component
of `y` (no totalized `tsum`). Then `y` is a cocycle (`C.d 2 3 y = 0`) and no nonzero integer
multiple of `y` is a coboundary (`C.d 1 2 u ≠ n • y` for all `u` and all `n ≠ 0`), equivalently
the class survives extension to `H`, since `B` is finite over `ℤ`.

Hence the rational comparison along a nonzero division divisor must be distinguished from
rationalizing the completed complex at the origin. -/
theorem rationalization_at_origin (hs : Nonempty (𝓞 F ≃+* GaussianInt)) :
    let R := MvPolynomial (Fin 1) (𝓞 H)
    let U : Finset R := {MvPolynomial.X 0}
    let C := specialCechComplexOfSet M R U
    let K := RingHom.ker (presentationMap H (fun p : Fin 3 × U ↦ p.2.val))
    let x := fun i : Fin 3 ↦ polyToSpecialFibreEnvelope M K
      (toSpecialFibrePoly H _ (MvPolynomial.X (i, ⟨MvPolynomial.X 0, Finset.mem_singleton_self _⟩)))
    let P := {p : ℕ // p.Prime ∧ p % 4 = 3}
    ∃ (z : P → Fin 2 → specialFibreEnvelope M K) (y : C.X 2),
      (∀ p i, (p.val : specialFibreEnvelope M K) * z p i =
        x i.succ ^ (p.val ^ 2) - x i.castSucc ^ (p.val ^ 2)) ∧
      (∀ r, ∃ N : ℕ, ∀ m ≥ N,
        let a := (eqToHom (specialCechComplexOfSet_X M R U 2)) y
        a.val r = Ideal.Quotient.mk ((specialFactorialSystem M K).level r)
          (∑ p ∈ (Finset.range m).attach, if hp : p.val.Prime ∧ p.val % 4 = 3 then
            algebraMap (𝓞 H) _ (scalarFactorial M (p.val ^ 2 - 1)) *
              MvPolynomial.aeval (z ⟨p.val, hp⟩) (cupPolynomial p.val) else 0)) ∧
      C.d 2 3 y = 0 ∧ ∀ n : ℤ, n ≠ 0 → ∀ u : C.X 1, C.d 1 2 u ≠ n • y := by sorry

end Rationalization

end Masullo.ADIII
