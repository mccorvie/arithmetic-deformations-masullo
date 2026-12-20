module

public import Masullo.PartIII.Chapter4.DecalageComparison
public import Masullo.PartIII.Chapter4.SplitFramedComplex.PathMap
public import Masullo.PartIII.Chapter4.SplitFramedComplex.PathHelpers
public import Masullo.PartIII.Chapter4.SplitFramedComplex.SimultaneousCompletion
public import Masullo.PartIII.Chapter4.SplitFramedComplex.Obstruction
import Masullo.PartIII.Chapter4.SplitFramedComplex_Imports

/-! Complete, Part III, Chapter 4, §III.4.6 ("The framed complex at split primes"), pp. 356–360:
the joint non-vacuity and sanity witnesses.

* `inertData` — the inert prime `3` of `ℚ(i)` (`p = 3`, `Q = 9`, `f = 2`): a model, a nonzero
  functorial target (coefficientwise conjugation lifting cubing on `𝔽₉`), and the unique
  substitutions on the sources, with the zero natural transformation intertwining them
  (`3lt:inert`);
* `ramifiedData` — a ramified place with a completion calculus at a uniformizer (`3lt:inert`,
  p. 360), on which the identity of the completed framed object is nonzero;
* `taylorData` — the joint Taylor data on an actual completion (`3lt:taylor`);
* `squareData` — the hypotheses of the arithmetic square at the supported limit (`3lt:set`,
  `3lt:arithmetic`);
* `lineData` — the split line `F = H = ℚ` at the prime `2`: the moment functional, the path map
  of a nonconstant cochain and the step (`3lt:moment`, `3lt:step`). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard

section Witnesses

/-- Joint non-vacuity witness at an **inert prime** (`f > 1`, the hypothesis of Proposition
III.4.6.2.1, `3lt:inert`, p. 359): for `K = ℚ(i)`, `v = (3)` one has `p = 3`, `Q = 9`, `e = 1`,
`f = 2`; there is a nonzero functorial target `T` (`T.pull id ≠ 0`, `x₃ⁱ ↦` the coefficientwise
conjugate of `φ(x_i)` evaluated at the cubes: conjugation lifts cubing on `𝔽₉`), and every
substitution of the source `N_d = O⟨x^9⟩` exists uniquely and satisfies naturality with the zero
transformation. -/
theorem inertData :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (g : Ground K K)
      (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 K)) (_ : LocalGround g v v),
      let O := htFibreRing M v v
      let m := fibreMaximalIdeal M v v
      let p := residueChar v
      let Q := v.asIdeal.absNorm
      p = 3 ∧ Q = 9 ∧ v.asIdeal.inertiaDeg ℤ = 2 ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      Nontrivial (O ⧸ m) ∧ ∃ T : SplitTarget m (fibreResidueCoeff M v v) p,
        T.pull (AlgHom.id (𝓞 K) (MvPolynomial (Fin 1) (𝓞 K))) ≠ 0 ∧
        ∀ {d e} (φ : MvPolynomial (Fin d) (𝓞 K) →ₐ[𝓞 K] MvPolynomial (Fin e) (𝓞 K)),
          (∃! Ψ, IsNSubstitution m (fibreFrobeniusCoeff M v v) Q φ Ψ) ∧
          ∀ Ψ, IsNSubstitution m (fibreFrobeniusCoeff M v v) Q φ Ψ →
            (0 : tateModule m e Q →ₗ[O] tateModule m e p) ∘ₗ Ψ =
              T.pull φ ∘ₗ (0 : tateModule m d Q →ₗ[O] tateModule m d p) := by
  sorry

/-- Joint non-vacuity witness at a **ramified place** (§III.4.6.2.3, p. 360): a number field `K`
with a place `v` of ramification index `2`, a completion calculus at a uniformizer `π` of `V`
(the main-branch `smallestTwoLevels_example` and `exists_completionCalculus`), on which the
completed framed object of the line is not the zero object (its identity is nonzero). -/
theorem ramifiedData :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (g : Ground K K)
      (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 K)) (_ : LocalGround g v v) (π : v.adicCompletionIntegers K)
      (cc : CompletionCalculus v π), Irreducible π ∧ v.asIdeal.ramificationIdx ℤ = 2 ∧
        𝟙 (completedFramedObj M cc (fun ch : FramedChart K ↦ ch) (polynomialChart K 1)) ≠ 0 := by
  sorry

section TaylorData

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- Joint non-vacuity witness for the étale Taylor formula (III.4.6.1.5, `3lt:taylor`, p. 358) on
an actual completion `U = R̂_w` of a framed chart `ch` at a uniformizer `π`: the Taylor lift is
unique (`UniqueTaylorLift`) and there exist a Taylor expansion `τ` and a Frobenius lift `ψ`
satisfying all the hypotheses of `taylor_frobenius` with `ψ` lifting the `Q`th power Frobenius (so
not swapping identical polynomial components). -/
theorem taylorData (s : LocalGround g v w) (π : w.adicCompletionIntegers H)
    (hπ : Irreducible π) (ch : FramedChart H) :
    let V := w.adicCompletionIntegers H
    let U := ChartCompletion w π ch.ring.obj
    let x := chartCoordinates w π ch
    UniqueTaylorLift (V := V) x ∧
    ∃ (τ : U →+* MvPowerSeries (Fin ch.dim) U) (ψ : U →+* U),
      (∀ b, τ (algebraMap V U b) = MvPowerSeries.C (algebraMap V U b)) ∧
      (∀ u, MvPowerSeries.constantCoeff (τ u) = u) ∧
      (∀ i, τ (x i) = MvPowerSeries.C (x i) + MvPowerSeries.X i) ∧
      (∀ b, ψ (algebraMap V U b) = algebraMap V U (s.tauInt b)) ∧
      (∀ i, ψ (x i) = x i ^ v.asIdeal.absNorm) ∧
      ∀ u, ψ u - u ^ v.asIdeal.absNorm ∈ Ideal.span {algebraMap V U π} := by
  sorry

end TaylorData

/-- Joint non-vacuity witness for the simultaneous completion and the arithmetic square
(III.4.6.1.6, III.4.6.2.2; `3lt:set`, `3lt:arithmetic`, pp. 358–359): for `M₀ = B = 𝒪_H` and
`M̂ = ∏_w B^∧_w`, the supported limit at `T = univ` is nontrivial and the hypotheses of
`arithmeticSquare_exact` (torsion-freeness of both groups and the two quotient conditions)
hold. -/
theorem squareData (H : Type) [Field H] [NumberField H] :
    let B := 𝓞 H
    let D := ∀ w : HeightOneSpectrum B, AdicCompletion w.asIdeal B
    let c : B →+ D := AddMonoidHom.pi fun w ↦ (AdicCompletion.of w.asIdeal B).toAddMonoidHom
    Nontrivial (supportedLimit (F := H) (H := H) Set.univ B) ∧
      (∀ (n : ℕ) (m : B), 0 < n → n • m = 0 → m = 0) ∧
      (∀ (n : ℕ) (m : D), 0 < n → n • m = 0 → m = 0) ∧
      (∀ (n : ℕ) (y : D), 0 < n → ∃ (m : B) (y' : D), c m = y + n • y') ∧
      (∀ (n : ℕ) (m : B), 0 < n → (∃ y' : D, c m = n • y') → ∃ m' : B, m = n • m') := by
  sorry

section LineHelpers

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem iii46Wit_scalarQuotient_zero : M.scalarQuotient (0 : 𝓞 F) = 0 := by
  have h := (M.scalarQuotient_spec (0 : 𝓞 F)).1
  have h0 : (M.action.act (0 : 𝓞 F)).toPowerSeries = 0 := by
    rw [M.action.act_zero]
  rw [h0] at h
  exact (mul_eq_zero.mp h).resolve_left PowerSeries.X_ne_zero

private theorem iii46Wit_scalarQuotient_one : M.scalarQuotient (1 : 𝓞 F) = 1 := by
  have h := (M.scalarQuotient_spec (1 : 𝓞 F)).1
  have h1 : (M.action.act (1 : 𝓞 F)).toPowerSeries = PowerSeries.X := by
    rw [M.action.act_one]
    exact TauCeti.FormalGroupHom.id_toPowerSeries _
  rw [h1] at h
  exact mul_left_cancel₀ PowerSeries.X_ne_zero (h.trans (mul_one _).symm)


variable {T : Type*} [CommRing T] (ι : PowerSeries (𝓞 H) →+* T)

private theorem iii46Wit_moment_monomial (x : T) (r : ℕ) (a : T) :
    M.moment ι x (Polynomial.monomial r a) = a * M.momentWeight ι x r := by
  unfold IntegralModel.moment
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · rfl
  · exact map_zero _

private theorem iii46Wit_momentWeight_zero (x : T) : M.momentWeight ι x 0 = 0 := by
  simp only [IntegralModel.momentWeight, if_true]

private theorem iii46Wit_momentWeight_one (x : T) :
    M.momentWeight ι x 1 = ι (M.momentSeries 1) := by
  simp only [IntegralModel.momentWeight, one_ne_zero, if_false, Nat.sub_self, pow_zero, one_mul]

private theorem iii46Wit_momentSeries_one : M.momentSeries 1 = 1 := by
  rw [IntegralModel.momentSeries_def, IntegralModel.stepDifference_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.cast_zero, mul_one,
    Nat.cast_one, Nat.sub_self, Nat.sub_zero]
  rw [iii46Wit_scalarQuotient_zero, iii46Wit_scalarQuotient_one]
  simp

private theorem iii46Wit_momentSeries_two :
    M.momentSeries 2 = M.scalarQuotient (2 : 𝓞 F) - 2 := by
  rw [IntegralModel.momentSeries_def, IntegralModel.stepDifference_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h2 : ((0 + 2 * 1 : ℕ) : 𝓞 F) = 2 := by norm_num
  have h1 : ((0 + 1 * 1 : ℕ) : 𝓞 F) = 1 := by norm_num
  have h0 : ((0 + 0 * 1 : ℕ) : 𝓞 F) = 0 := by norm_num
  rw [h0, h1, h2, iii46Wit_scalarQuotient_zero, iii46Wit_scalarQuotient_one]
  simp [Nat.choose]
  ring


section PathMomentHelpers

variable (Λ : Type*) [CommRing Λ] (d : ℕ) (ι' : PowerSeries (𝓞 H) →+* Λ)

private theorem iii46Wit_pathMoment_eq_sum (a : ℕ) (I : Fin a → Fin d)
    (p : MvPolynomial (Fin a) (MvPolynomial (Fin d) Λ)) (s : Finset (Fin a →₀ ℕ))
    (hs : p.support ⊆ s) :
    M.pathMoment Λ d ι' a I p = ∑ m ∈ s, p.coeff m *
      ∏ k : Fin a, M.momentWeight (MvPolynomial.C.comp ι') (MvPolynomial.X (I k)) (m k) := by
  rw [IntegralModel.pathMoment_def]
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

private theorem iii46Wit_pathMoment_add (a : ℕ) (I : Fin a → Fin d)
    (p q : MvPolynomial (Fin a) (MvPolynomial (Fin d) Λ)) :
    M.pathMoment Λ d ι' a I (p + q) = M.pathMoment Λ d ι' a I p + M.pathMoment Λ d ι' a I q := by
  classical
  have hs : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  rw [iii46Wit_pathMoment_eq_sum M Λ d ι' a I (p + q) _ hs,
    iii46Wit_pathMoment_eq_sum M Λ d ι' a I p (p.support ∪ q.support) Finset.subset_union_left,
    iii46Wit_pathMoment_eq_sum M Λ d ι' a I q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.coeff_add, add_mul]

private theorem iii46Wit_pathMoment_monomial (a : ℕ) (I : Fin a → Fin d) (m : Fin a →₀ ℕ)
    (q : MvPolynomial (Fin d) Λ) :
    M.pathMoment Λ d ι' a I (MvPolynomial.monomial m q) =
      q * ∏ k : Fin a, M.momentWeight (MvPolynomial.C.comp ι') (MvPolynomial.X (I k)) (m k) := by
  classical
  rw [iii46Wit_pathMoment_eq_sum M Λ d ι' a I _ {m} (MvPolynomial.support_monomial_subset),
    Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

end PathMomentHelpers

end LineHelpers

/-- Joint non-vacuity witness on the **split line** (`F = H = ℚ`, `v = (2)`, multiplicative formal
group; `3lt:moment`, `3lt:step`, `3lt:bdry`, pp. 356–357): the moment functional `λ(z) = 1`, the
direction `D(X) = 1`, the embedded polynomial is nonzero, the path map of `h (x₁ - x₀)` is the
constant `h` and the path map of `x₁² - x₀²` is `s₂ x = (2 - h) x ≠ 0`, i.e. a nonconstant
cochain has a nonzero image. -/
theorem lineData :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : LocalGround g v v),
      let S := PowerSeries (𝓞 ℚ)
      let h := (PowerSeries.X : S)
      let u := (MvPolynomial.X (1,0) - MvPolynomial.X (0,0) :
        MvPolynomial (Fin 2 × Fin 1) S)
      let J := (OrderIso.refl (Fin 1)).toOrderEmbedding
      let X := (MvPolynomial.X 0 : MvPolynomial (Fin 1) S)
      residueChar v = 2 ∧ v.asIdeal.absNorm = 2 ∧
        M.moment (RingHom.id S) 1 Polynomial.X = 1 ∧
        M.polyDirection S 1 (RingHom.id S) 0 X = 1 ∧ polySeriesEmbed 1 (𝓞 ℚ) X ≠ 0 ∧
        M.pathCochainMap S 1 (RingHom.id S) 1 (MvPolynomial.C h * u) J = MvPolynomial.C h ∧
        M.pathCochainMap S 1 (RingHom.id S) 1 (MvPolynomial.X (1,0)^2 -
          MvPolynomial.X (0,0)^2) J = MvPolynomial.C (M.scalarQuotient 2) * X ∧
        MvPolynomial.C (M.scalarQuotient 2) * X ≠ 0 := by
  obtain ⟨g, c, v, s, M, ϖ, _, _, hres, hnorm, -⟩ :=
    multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two
  refine ⟨g, c, M, v, s, ?_⟩
  intro S h u J X
  have hmom : M.moment (RingHom.id S) 1 Polynomial.X = 1 := by
    rw [← Polynomial.monomial_one_one_eq_X, iii46Wit_moment_monomial, iii46Wit_momentWeight_one,
      iii46Wit_momentSeries_one]
    simp
  have hdir : M.polyDirection S 1 (RingHom.id S) 0 X = 1 := by
    rw [IntegralModel.polyDirection_def, polyTranslate_X, if_pos rfl, map_add,
      ← Polynomial.monomial_zero_left, iii46Wit_moment_monomial, iii46Wit_momentWeight_zero,
      mul_zero, zero_add, ← Polynomial.monomial_one_one_eq_X, iii46Wit_moment_monomial,
      iii46Wit_momentWeight_one, iii46Wit_momentSeries_one]
    simp
  have hcoef : ∀ w : MvPolynomial (Fin (1 + 1) × Fin 1) S,
      M.pathCochainMap S 1 (RingHom.id S) 1 w J =
        M.pathMoment S 1 (RingHom.id S) 1 (fun k ↦ J k) (pathSubstitution S 1 1 (fun k ↦ J k) w) := by
    intro w
    rw [IntegralModel.pathCochainMap_def, Fintype.sum_unique]
    have h1 : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
    simp only [h1, map_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rfl
  have hJ : J 0 = 0 := Subsingleton.elim _ _
  have hx1 : pathSubstitution S 1 1 (fun k ↦ J k) (MvPolynomial.X (1, 0)) =
      MvPolynomial.C (MvPolynomial.X 0) + MvPolynomial.X 0 := by
    rw [pathSubstitution_X]
    simp [hJ]
  have hx0 : pathSubstitution S 1 1 (fun k ↦ J k) (MvPolynomial.X (0, 0)) =
      MvPolynomial.C (MvPolynomial.X 0) := by
    rw [pathSubstitution_X]
    simp
  have hw1 : M.momentWeight (MvPolynomial.C.comp (RingHom.id S)) (MvPolynomial.X (J 0)) 1 = 1 := by
    rw [iii46Wit_momentWeight_one, iii46Wit_momentSeries_one, map_one]
  have hw2 : M.momentWeight (MvPolynomial.C.comp (RingHom.id S)) (MvPolynomial.X (J 0)) 2 =
      MvPolynomial.X 0 * (MvPolynomial.C (M.scalarQuotient 2) - 2) := by
    simp only [IntegralModel.momentWeight, OfNat.ofNat_ne_zero, if_false, hJ,
      iii46Wit_momentSeries_two, Nat.reduceSub, pow_one, map_sub]
    rfl
  refine ⟨hres, hnorm, hmom, hdir, ?_, ?_, ?_, ?_⟩
  · intro hz
    have h0 := congrArg (PowerSeries.coeff 0) hz
    simp only [X, polySeriesEmbed, MvPolynomial.eval₂Hom_X', PowerSeries.coeff_C, if_true,
      map_zero] at h0
    exact MvPolynomial.X_ne_zero 0 h0
  · have hC : pathSubstitution S 1 1 (fun k ↦ J k) (MvPolynomial.C h) =
        MvPolynomial.C (MvPolynomial.C h) := by
      have hc := (pathSubstitution S 1 1 (fun k ↦ J k)).commutes h
      refine hc.trans ?_
      rw [MvPolynomial.algebraMap_apply]
      rfl
    have hu : pathSubstitution S 1 1 (fun k ↦ J k) u = MvPolynomial.X 0 := by
      simp only [u, map_sub, hx1, hx0, add_sub_cancel_left]
    rw [hcoef, map_mul, hC, hu, MvPolynomial.C_mul_X_eq_monomial,
      iii46Wit_pathMoment_monomial, Fin.prod_univ_one, Finsupp.single_eq_same, hw1, mul_one]
  · show _ = MvPolynomial.C (M.scalarQuotient 2) * MvPolynomial.X 0
    rw [hcoef, map_sub, map_pow, map_pow, hx1, hx0]
    have he : ((MvPolynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) S) +
        MvPolynomial.X 0 : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) S)) ^ 2 -
        MvPolynomial.C (MvPolynomial.X 0) ^ 2) =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.C (2 * MvPolynomial.X 0) * MvPolynomial.X 0 := by
      rw [map_mul, map_ofNat]
      ring
    rw [he, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
      iii46Wit_pathMoment_add, iii46Wit_pathMoment_monomial, iii46Wit_pathMoment_monomial,
      Fin.prod_univ_one, Fin.prod_univ_one, Finsupp.single_eq_same, Finsupp.single_eq_same,
      hw1, hw2]
    ring
  · have h2 : M.scalarQuotient (2 : 𝓞 ℚ) ≠ 0 := by
      intro hz
      have := (M.scalarQuotient_spec (2 : 𝓞 ℚ)).2
      rw [hz, map_zero] at this
      exact two_ne_zero (this.symm.trans (by simp))
    exact mul_ne_zero (fun hz ↦ h2 (MvPolynomial.C_injective _ _ (by rw [hz, map_zero])))
      (MvPolynomial.X_ne_zero 0)

end Witnesses

end Masullo.ADIII
