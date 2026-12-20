module

public import Masullo.PartIII.Chapter4.DecalageComparison
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
import Masullo.PartIII.Chapter4.SplitFramedComplex_Imports

/-! Complete, Part III, Chapter 4, §III.4.6.1 ("The comparison in a frame", pp. 356–358).

This module carries the construction of `ρ_g : GΩ_R → C_{G,g}(R)` by successive changes of one
coordinate, **on polynomial jets** (the polynomial helper of the printed construction):

* the moment functional `λ_i` of (III.4.6.1.1) (`IntegralModel.moment`), the substitution `P_I`
  along an ordered list `I` of distinct coordinates, the path map `ρ^a` of (III.4.6.1.2)
  (`IntegralModel.pathCochainMap`);
* **Lemma III.4.6.1.1** (`3lt:bdry`) in two forms. `pathCochainMap_cochainMap` and
  `pathCochainMap_order` are the polynomial helper on the polynomial frame with the diagonal ideal
  augmented by `h` (`jetDiagonalIdeal ⊔ (h)`). `fullJets` is the statement of the page: the full
  presentation kernel (which contains `h` and the evaluated extra generators) on an étale chart;
  `missingH` records that the diagonal ideal alone misses `h`.

**Scope.** Only the polynomial helper and the page statements of §III.4.6.1.1 are covered here.
The roof (III.4.6.1.4) of p. 357, the integral extension and gluing, and the graded composite
(III.4.6.1.7) of p. 358 are deferred (`TODO(later)` markers in the sequel
`SplitFramedComplex.PathHelpers` and `SplitFramedComplex.GradedReduction`). Polynomial
divisibility does not address arbitrary Taylor series, saturation by other denominators or the
common bound on the product: e.g. `∑ₙ hⁿ xⁿ` lies outside `B⟦h⟧[x]`.

The framed complex is modelled on polynomial frames over an arbitrary `PowerSeries (𝓞 H)`-algebra
`Λ` (the ring of coefficients of "rational jets"), through the structure map
`ι : PowerSeries (𝓞 H) →+* Λ` (so `h ↦ ι X`); `Λ = PowerSeries (𝓞 H)` with `ι = id` recovers the
framed complex of `polyFrameTaylor` (`polyFramedDifferential_eq_framedDifferential`).

All standing hypotheses of §III.4.6 (`g : Ground F H`, `c : CoherentGenerators g`,
`M : IntegralModel c`, places `v`, `w`, `s : LocalGround g v w`, the completion calculus `cc`) are
passed explicitly, never as proposition-typed `variable` binders. The sequels are
`SplitFramedComplex.PathHelpers`, `…GradedReduction` and `…Obstruction`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory

/-! ### §III.4.6.1: the moment functional and the path map -/

section Moment

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete §III.4.6.1.2, (III.4.6.1.3), p. 356. The iterated forward difference
`Δ_N^r s_b(h) = ∑_{k ≤ r} (-1)^{r-k} C(r,k) s_{b+kN}(h)` in `B⟦h⟧`, where
`s_n = [n]_G(h)/h` is `scalarQuotient`, `Δ_N s_b = s_{b+N} - s_b` and `Δ_N^r` is the `r`-th
iterate. -/
@[expose] def IntegralModel.stepDifference (N r b : ℕ) : PowerSeries (𝓞 H) :=
  ∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) •
    M.scalarQuotient ((b + k * N : ℕ) : 𝓞 F)

/-- Characterizing equation for `stepDifference`. -/
theorem IntegralModel.stepDifference_def (N r b : ℕ) :
    M.stepDifference N r b = ∑ k ∈ Finset.range (r + 1),
      ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) • M.scalarQuotient ((b + k * N : ℕ) : 𝓞 F) := by
  rfl

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.1), p. 356. The series `Δ^r s_0(h)`, `Δ = Δ_1`,
in the value `λ_i(z^r) = x_i^{r-1} Δ^r s_0(h)` of the moment functional. -/
@[expose] def IntegralModel.momentSeries (r : ℕ) : PowerSeries (𝓞 H) := M.stepDifference 1 r 0

/-- Characterizing equation for `momentSeries`. -/
theorem IntegralModel.momentSeries_def (r : ℕ) :
    M.momentSeries r = M.stepDifference 1 r 0 := by rfl

/-- Paper: Complete §III.4.6.1.1, p. 356. The coefficient of `h^j` in `Δ^r s_0(h)` is the `r`-th
forward difference `newtonCoeff j r` of Complete III.1.3.1 (the coefficients of the integral
operator `D_i` of (III.4.1.2.1)). -/
theorem IntegralModel.momentSeries_coeff (j r : ℕ) :
    PowerSeries.coeff j (M.momentSeries r) = M.newtonCoeff j r := by
  rw [IntegralModel.momentSeries_def, IntegralModel.stepDifference_def, map_sum,
    IntegralModel.newtonCoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul]
  simp only [zero_add, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]

/-- Paper: Complete §III.4.6.1.1, p. 356. `Δ^r s_0(h) ∈ h^{r-1} S` for `r > 0`: translation in the
formal group law by an element `u` minus the identity takes a series to a multiple of `u`, its
`r`-th iterate to a multiple of `u^r`; apply to the coordinate function with `u = h` and divide by
`h`. -/
theorem IntegralModel.momentSeries_dvd {r : ℕ} (hr : 0 < r) :
    PowerSeries.X ^ (r - 1) ∣ M.momentSeries r := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [IntegralModel.momentSeries_coeff]
  obtain ⟨p, hdeg, -, hp⟩ := M.newtonInterpolation j
  have hdr : p.natDegree < r := by omega
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdr) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at hz
  apply RingOfIntegers.coe_injective
  have hz' : (∑ k ∈ Finset.range (r + 1), (((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) : H) *
      p.eval (k : H)) = 0 := by
    rw [← hz]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul]
    push_cast
    rfl
  rw [IntegralModel.newtonCoeff]
  push_cast
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hz'
  rw [(hp k).1]
  push_cast
  ring

variable {T : Type*} [CommRing T] (ι : PowerSeries (𝓞 H) →+* T)

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.1), p. 356. The value `x^{r-1} Δ^r s_0(h)` of the
moment functional on `z^r` (zero for `r = 0`, where `λ(1) = 0`), with `h ↦ ι X ∈ T`. -/
@[expose] def IntegralModel.momentWeight (x : T) (r : ℕ) : T :=
  if r = 0 then 0 else x ^ (r - 1) * ι (M.momentSeries r)

/-- Characterizing equation for `momentWeight`. -/
theorem IntegralModel.momentWeight_def (x : T) (r : ℕ) :
    M.momentWeight ι x r = if r = 0 then 0 else x ^ (r - 1) * ι (M.momentSeries r) := by rfl

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.1), p. 356. The moment functional
`λ_i : T[z] → T`, `T`-linear (linear over the ring of coefficients at the initial vertex), with
`λ(1) = 0` and `λ(z^r) = x^{r-1} Δ^r s_0(h)` for `r > 0`, where `x = x_i ∈ T`, `y = x + z` and
`h = ι X`. The third printed clause `λ(y^b) = x^{b-1} s_b(h)` is `moment_add_pow`. -/
@[expose] def IntegralModel.moment (x : T) : Polynomial T →ₗ[T] T :=
  Polynomial.lsum fun r ↦ LinearMap.toSpanSingleton T T (M.momentWeight ι x r)

/-- Characterizing equation for `moment` on monomials `c z^r`. -/
theorem IntegralModel.moment_monomial (x : T) (r : ℕ) (a : T) :
    M.moment ι x (Polynomial.monomial r a) = a * M.momentWeight ι x r := by
  simp only [IntegralModel.moment, Polynomial.lsum_apply, LinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  exact Polynomial.sum_monomial_index a _ (zero_mul _)

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.1), p. 356. `λ_i(1) = 0`. -/
theorem IntegralModel.moment_one (x : T) : M.moment ι x 1 = 0 := by
  rw [← Polynomial.monomial_zero_one, IntegralModel.moment_monomial]
  simp only [IntegralModel.momentWeight, ↓reduceIte, mul_zero]

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.1), p. 356. `λ_i(z^r) = x_i^{r-1} Δ^r s_0(h)` for
`r > 0`. -/
theorem IntegralModel.moment_X_pow (x : T) {r : ℕ} (hr : 0 < r) :
    M.moment ι x (Polynomial.X ^ r) = x ^ (r - 1) * ι (M.momentSeries r) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, IntegralModel.moment_monomial, one_mul]
  simp only [IntegralModel.momentWeight, hr.ne', ↓reduceIte]

section Iii46SwpNewton

private theorem iii46Swp_scalarQuotient_zero : M.scalarQuotient 0 = 0 := by
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec 0).1, M.action.act_zero, mul_zero]

private theorem iii46Swp_momentSeries_eq_fwdDiff (r : ℕ) :
    M.momentSeries r =
      (fwdDiff (1 : ℕ))^[r] (fun n : ℕ ↦ M.scalarQuotient (n : 𝓞 F)) 0 := by
  rw [fwdDiff_iter_eq_sum_shift, IntegralModel.momentSeries_def,
    IntegralModel.stepDifference_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [zero_add, smul_eq_mul, mul_one]

private theorem iii46Swp_momentSeries_zero : M.momentSeries 0 = 0 := by
  rw [iii46Swp_momentSeries_eq_fwdDiff]
  simp only [Function.iterate_zero, id_eq, Nat.cast_zero, iii46Swp_scalarQuotient_zero]

private theorem iii46Swp_newton (b : ℕ) :
    M.scalarQuotient (b : 𝓞 F) =
      ∑ r ∈ Finset.range (b + 1), (b.choose r : ℤ) • M.momentSeries r := by
  have h := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ))
    (fun n : ℕ ↦ M.scalarQuotient (n : 𝓞 F)) b 0
  simp only [zero_add, smul_eq_mul, mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iii46Swp_momentSeries_eq_fwdDiff, natCast_zsmul]

end Iii46SwpNewton

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.1), p. 356. The first printed clause:
`λ_i(y^b) = x_i^{b-1} s_b(h)` for `b > 0` (and `λ_i(1) = 0` for `b = 0`), with `y = x + z`. -/
theorem IntegralModel.moment_add_pow (x : T) (b : ℕ) :
    M.moment ι x ((Polynomial.X + Polynomial.C x) ^ b) =
      if b = 0 then 0 else x ^ (b - 1) * ι (M.scalarQuotient (b : 𝓞 F)) := by
  have hexp : (Polynomial.X + Polynomial.C x) ^ b = ∑ m ∈ Finset.range (b + 1),
      Polynomial.monomial m (x ^ (b - m) * (b.choose m : T)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hexp, map_sum]
  simp only [IntegralModel.moment_monomial]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [zero_add, Finset.sum_range_one, IntegralModel.momentWeight, ↓reduceIte,
      mul_zero]
  · simp only [hb.ne', ↓reduceIte]
    rw [iii46Swp_newton, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [IntegralModel.momentWeight, ↓reduceIte, mul_zero, iii46Swp_momentSeries_zero,
        smul_zero, map_zero]
    · have hx : x ^ (b - m) * x ^ (m - 1) = x ^ (b - 1) := by
        rw [← pow_add]; congr 1; omega
      simp only [IntegralModel.momentWeight, hm0.ne', ↓reduceIte, map_zsmul]
      rw [zsmul_eq_mul, Int.cast_natCast]
      calc x ^ (b - m) * (b.choose m : T) * (x ^ (m - 1) * ι (M.momentSeries m))
          = (x ^ (b - m) * x ^ (m - 1)) * ((b.choose m : T) * ι (M.momentSeries m)) := by ring
        _ = _ := by rw [hx]

/-- Paper: Complete §III.4.6.1.2, (III.4.6.1.3), p. 356. The cancellation identity
`λ_i(y^b (y^N - x_i^N)^r) = x_i^{b+rN-1} Δ_N^r s_b(h)` for `b ≥ 0`, `r ≥ 1`. -/
theorem IntegralModel.moment_step (x : T) (b : ℕ) {r N : ℕ} (hr : 0 < r) (hN : 0 < N) :
    M.moment ι x ((Polynomial.X + Polynomial.C x) ^ b *
        ((Polynomial.X + Polynomial.C x) ^ N - Polynomial.C (x ^ N)) ^ r) =
      x ^ (b + r * N - 1) * ι (M.stepDifference N r b) := by
  have hexp : (Polynomial.X + Polynomial.C x) ^ b *
        ((Polynomial.X + Polynomial.C x) ^ N - Polynomial.C (x ^ N)) ^ r =
      ∑ k ∈ Finset.range (r + 1), Polynomial.C ((-1) ^ (r - k) * x ^ (N * (r - k)) *
        (r.choose k : T)) * (Polynomial.X + Polynomial.C x) ^ (b + N * k) := by
    rw [sub_eq_add_neg ((Polynomial.X + Polynomial.C x) ^ N),
      add_pow ((Polynomial.X + Polynomial.C x) ^ N) (-Polynomial.C (x ^ N)) r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hexp, map_sum, IntegralModel.stepDifference_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Polynomial.smul_eq_C_mul, map_smul, IntegralModel.moment_add_pow,
    smul_eq_mul, map_zsmul]
  by_cases h0 : b + N * k = 0
  · have h0' : b + k * N = 0 := by rw [mul_comm]; exact h0
    simp only [h0, ↓reduceIte, mul_zero, h0', Nat.cast_zero, iii46Swp_scalarQuotient_zero,
      smul_zero, map_zero]
  · have h0' : b + k * N ≠ 0 := by rw [mul_comm]; exact h0
    have hsum : N * (r - k) + N * k = r * N := by
      rw [← mul_add, Nat.sub_add_cancel hkr, mul_comm]
    have hexpo : N * (r - k) + (b + N * k - 1) = b + r * N - 1 := by
      generalize N * (r - k) = A at hsum ⊢
      generalize N * k = B at hsum h0 ⊢
      generalize r * N = C at hsum ⊢
      omega
    have hc : ((-1 : T) ^ (r - k) * x ^ (N * (r - k)) * (r.choose k : T)) *
        (x ^ (b + N * k - 1) * ι (M.scalarQuotient ((b + N * k : ℕ) : 𝓞 F))) =
        x ^ (b + r * N - 1) * (((-1 : T) ^ (r - k) * (r.choose k : T)) *
          ι (M.scalarQuotient ((b + N * k : ℕ) : 𝓞 F))) := by
      rw [← hexpo, pow_add]
      ring
    simp only [h0, ↓reduceIte]
    rw [hc, zsmul_eq_mul, mul_comm k N]
    push_cast
    ring

end Moment

/-! #### The polynomial frame over a ring of coefficients -/

section PolynomialFrame

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (Λ : Type*) [CommRing Λ] (d : ℕ) (ι : PowerSeries (𝓞 H) →+* Λ)

/-- Paper: Complete §III.4.6.1.1, p. 356. The Taylor expansion of a polynomial `p ∈ Λ[x_1,…,x_d]`
in the `i`th direction, `x_i ↦ x_i + z` (the `i`th Taylor lift of the standard polynomial frame,
as in `polyFrameTaylor`), as a polynomial in `z` over `Λ[x_1,…,x_d]`. -/
@[expose] def polyTranslate (i : Fin d) :
    MvPolynomial (Fin d) Λ →ₐ[Λ] Polynomial (MvPolynomial (Fin d) Λ) :=
  MvPolynomial.aeval fun j ↦ Polynomial.C (MvPolynomial.X j) +
    if i = j then Polynomial.X else 0

/-- Characterizing equation for `polyTranslate` on the coordinates. -/
theorem polyTranslate_X (i j : Fin d) :
    polyTranslate Λ d i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) +
      if i = j then Polynomial.X else 0 := by
  simp only [polyTranslate, MvPolynomial.aeval_X]

/-- Paper: Complete §III.4.6.1.1, p. 356 ("Applying it to the Taylor series of `f` in the `i`th
direction is precisely `D_i f`"). The directional derivative `D_i` of the framed complex of the
polynomial frame over `Λ`: the moment functional `λ_i` applied to the Taylor expansion in the
`i`th direction. -/
@[expose] def IntegralModel.polyDirection (i : Fin d) (p : MvPolynomial (Fin d) Λ) :
    MvPolynomial (Fin d) Λ :=
  M.moment (MvPolynomial.C.comp ι) (MvPolynomial.X i) (polyTranslate Λ d i p)

/-- Characterizing equation for `polyDirection`. -/
theorem IntegralModel.polyDirection_def (i : Fin d) (p : MvPolynomial (Fin d) Λ) :
    M.polyDirection Λ d ι i p =
      M.moment (MvPolynomial.C.comp ι) (MvPolynomial.X i) (polyTranslate Λ d i p) := by rfl

/-- Paper: Complete §III.4.6.1.1, (III.4.1.2.1)/(III.4.6.1.1), p. 356. `D_i(x_i^n) = s_n(h) x_i^{n-1}`
for `n ≥ 1`, and `D_i(1) = 0`. -/
theorem IntegralModel.polyDirection_X_pow (i : Fin d) (n : ℕ) :
    M.polyDirection Λ d ι i (MvPolynomial.X i ^ n) =
      if n = 0 then 0 else MvPolynomial.C (ι (M.scalarQuotient (n : 𝓞 F))) *
        MvPolynomial.X i ^ (n - 1) := by
  have h1 : polyTranslate Λ d i (MvPolynomial.X i ^ n) =
      (Polynomial.X + Polynomial.C (MvPolynomial.X i)) ^ n := by
    rw [map_pow, polyTranslate_X]
    simp only [↓reduceIte, add_comm]
  rw [IntegralModel.polyDirection_def, h1, IntegralModel.moment_add_pow]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte, RingHom.comp_apply, mul_comm]

/-- Paper: Complete §III.4.6.1.1 and (III.4.5.1.2), pp. 344, 356. The Koszul differential `∑_i dx_i ∧ D_i` of the framed complex
`C_{G,g}(P_d) = (Ω^•_{P_d/B}[[h]], ∑ dx_i ∧ D_i)` on the polynomial frame over `Λ`, with `k`-forms
indexed by increasing `k`-tuples of coordinates. -/
@[expose] def IntegralModel.polyFramedDifferential (k : ℕ)
    (ω : (Fin k ↪o Fin d) → MvPolynomial (Fin d) Λ) :
    (Fin (k + 1) ↪o Fin d) → MvPolynomial (Fin d) Λ :=
  fun I ↦ ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
    M.polyDirection Λ d ι (I j) (ω (j.succAboveOrderEmb.trans I))

/-- Characterizing equation for `polyFramedDifferential`. -/
theorem IntegralModel.polyFramedDifferential_def (k : ℕ)
    (ω : (Fin k ↪o Fin d) → MvPolynomial (Fin d) Λ) (I : Fin (k + 1) ↪o Fin d) :
    M.polyFramedDifferential Λ d ι k ω I = ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
      M.polyDirection Λ d ι (I j) (ω (j.succAboveOrderEmb.trans I)) := by rfl

/-- The embedding `B⟦h⟧[x_1,…,x_d] → B[x_1,…,x_d]⟦h⟧` of polynomials over `PowerSeries B` in the
power series ring over polynomials, used to compare `polyFramedDifferential` with the
`framedDifferential` of the Taylor frame `polyFrameTaylor`. -/
@[expose] def polySeriesEmbed (B : Type) [CommRing B] :
    MvPolynomial (Fin d) (PowerSeries B) →+* PowerSeries (MvPolynomial (Fin d) B) :=
  MvPolynomial.eval₂Hom (PowerSeries.map (MvPolynomial.C : B →+* MvPolynomial (Fin d) B))
    fun i ↦ PowerSeries.C (MvPolynomial.X i)

/-- Paper: Complete §III.4.6.1.1, p. 356. For `Λ = B⟦h⟧` and `ι = id` the differential
`polyFramedDifferential` is the differential `framedDifferential` of `framedComplex` of the
standard polynomial frame `polyFrameTaylor`, under the embedding `polySeriesEmbed`. -/
theorem IntegralModel.polyFramedDifferential_eq_framedDifferential (k : ℕ)
    (ω : (Fin k ↪o Fin d) → MvPolynomial (Fin d) (PowerSeries (𝓞 H))) :
    (fun I ↦ polySeriesEmbed d (𝓞 H) (M.polyFramedDifferential (PowerSeries (𝓞 H)) d
        (RingHom.id _) k ω I)) =
      M.framedDifferential (polyFrameTaylor H d) k (fun I ↦ polySeriesEmbed d (𝓞 H) (ω I)) := by
  sorry

end PolynomialFrame

/-! #### Jets on the polynomial frame, the path map and Lemma III.4.6.1.1 -/

section Jets

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (Λ : Type*) [CommRing Λ] (d : ℕ) (ι : PowerSeries (𝓞 H) →+* Λ)

/-- Paper: Complete §III.4.6.1.1, p. 356. The coface map `δ^j` of the cosimplicial ring
`Λ[x_{b,i}]_{b ≤ a}` of the polynomial presentation (the `a + 1` vertices `b`, with variables
`x_{b,i}`, `i < d`): `x_{b,i} ↦ x_{δ^j(b), i}`, where `δ^j = succAbove j` skips the vertex `j`. -/
@[expose] def jetCoface (a : ℕ) (j : Fin (a + 2)) :
    MvPolynomial (Fin (a + 1) × Fin d) Λ →ₐ[Λ] MvPolynomial (Fin (a + 2) × Fin d) Λ :=
  MvPolynomial.rename fun p ↦ (j.succAbove p.1, p.2)

/-- Paper: Complete §III.4.6.1.1, p. 356. The alternating sum `∑ (-1)^j δ^j` of the cofaces, the
differential of the cochain complex of the cosimplicial ring. -/
@[expose] def jetDifferential (a : ℕ) (u : MvPolynomial (Fin (a + 1) × Fin d) Λ) :
    MvPolynomial (Fin (a + 2) × Fin d) Λ :=
  ∑ j : Fin (a + 2), ((-1 : ℤ) ^ j.val) • jetCoface Λ d a j u

/-- Characterizing equation for `jetDifferential`. -/
theorem jetDifferential_def (a : ℕ) (u : MvPolynomial (Fin (a + 1) × Fin d) Λ) :
    jetDifferential Λ d a u =
      ∑ j : Fin (a + 2), ((-1 : ℤ) ^ j.val) • jetCoface Λ d a j u := by rfl

/-- Paper: Complete §III.4.6.1.1, p. 356. The ideal of the diagonal in degree `a`, generated by the
differences `x_{b,i} - x_{0,i}` of copies of a variable. It is only the *diagonal part* of the ideal
of the presentation: the full kernel `K^a` also contains `h` and the evaluated extra generators
(`missingH`, `fullJets`). -/
@[expose] def jetDiagonalIdeal (a : ℕ) : Ideal (MvPolynomial (Fin (a + 1) × Fin d) Λ) :=
  Ideal.span {q | ∃ (b : Fin (a + 1)) (i : Fin d),
    q = MvPolynomial.X (b, i) - MvPolynomial.X (0, i)}

/-- Paper: Complete §III.4.6.1.1, p. 356. The substitution `P_I` along an ordered list
`I = (i_1,…,i_a)` of coordinates: starting at `x` (vertex `0`), at step `k` (between vertices `k`
and `k + 1`) only the coordinate `x_{i_k}` is changed, replaced by `x_{i_k} + z_k` at this and all
subsequent vertices. The polynomial ring `Λ[x_1,…,x_d][z_1,…,z_a]` receives the result. -/
@[expose] def pathSubstitution (a : ℕ) (I : Fin a → Fin d) :
    MvPolynomial (Fin (a + 1) × Fin d) Λ →ₐ[Λ]
      MvPolynomial (Fin a) (MvPolynomial (Fin d) Λ) :=
  MvPolynomial.aeval fun p ↦ MvPolynomial.C (MvPolynomial.X p.2) +
    ∑ k : Fin a, if k.val < p.1.val ∧ I k = p.2 then MvPolynomial.X k else 0

/-- Characterizing equation for `pathSubstitution` on the variables. -/
theorem pathSubstitution_X (a : ℕ) (I : Fin a → Fin d) (b : Fin (a + 1)) (i : Fin d) :
    pathSubstitution Λ d a I (MvPolynomial.X (b, i)) =
      MvPolynomial.C (MvPolynomial.X i) +
        ∑ k : Fin a, if k.val < b.val ∧ I k = i then MvPolynomial.X k else 0 := by
  simp only [pathSubstitution, MvPolynomial.aeval_X]

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.2), p. 356. The composite `λ_{i_1}⋯λ_{i_a}` of the
moment functionals, `λ_{i_k}` acting on `z_k` and linear over `Λ[x_1,…,x_d]`: on the monomial
`c z^m` it is `c ∏_k x_{i_k}^{m_k - 1} Δ^{m_k} s_0(h)` if every `m_k > 0` and `0` otherwise
(`momentWeight` vanishes at `0`). -/
@[expose] def IntegralModel.pathMoment (a : ℕ) (I : Fin a → Fin d)
    (p : MvPolynomial (Fin a) (MvPolynomial (Fin d) Λ)) : MvPolynomial (Fin d) Λ :=
  ∑ m ∈ p.support, p.coeff m *
    ∏ k : Fin a, M.momentWeight (MvPolynomial.C.comp ι) (MvPolynomial.X (I k)) (m k)

/-- Characterizing equation for `pathMoment`. -/
theorem IntegralModel.pathMoment_def (a : ℕ) (I : Fin a → Fin d)
    (p : MvPolynomial (Fin a) (MvPolynomial (Fin d) Λ)) :
    M.pathMoment Λ d ι a I p = ∑ m ∈ p.support, p.coeff m *
      ∏ k : Fin a, M.momentWeight (MvPolynomial.C.comp ι) (MvPolynomial.X (I k)) (m k) := by
  rfl

section Iii46SwpDegreeZero

private theorem iii46Swp_pathMoment_zero (I : Fin 0 → Fin d)
    (p : MvPolynomial (Fin 0) (MvPolynomial (Fin d) Λ)) :
    M.pathMoment Λ d ι 0 I p = MvPolynomial.constantCoeff p := by
  rw [IntegralModel.pathMoment_def]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  obtain ⟨q, rfl⟩ : ∃ q, p = MvPolynomial.C q := ⟨_, p.eq_C_of_isEmpty⟩
  classical
  by_cases hq : q = 0
  · subst hq
    simp only [map_zero, MvPolynomial.support_zero, Finset.sum_empty]
  · rw [MvPolynomial.support_C]
    simp only [hq, ↓reduceIte, Finset.sum_singleton, MvPolynomial.constantCoeff_C,
      MvPolynomial.coeff_C]

private theorem iii46Swp_constantCoeff_pathSubstitution (I : Fin 0 → Fin d)
    (u : MvPolynomial (Fin (0 + 1) × Fin d) Λ) :
    MvPolynomial.constantCoeff (pathSubstitution Λ d 0 I u) =
      MvPolynomial.aeval (fun p : Fin (0 + 1) × Fin d ↦
        (MvPolynomial.X p.2 : MvPolynomial (Fin d) Λ)) u := by
  induction u using MvPolynomial.induction_on with
  | C a =>
    simp only [pathSubstitution, MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply,
      MvPolynomial.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨b, i⟩ := q
    simp only [map_mul, hp, pathSubstitution_X, MvPolynomial.aeval_X, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, MvPolynomial.constantCoeff_C]

end Iii46SwpDegreeZero

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.2), p. 356. The coefficient
`(λ_{i_1}⋯λ_{i_a})(P_I u)` of `dx_{i_1} ∧ ⋯ ∧ dx_{i_a}` in `ρ^a u`. -/
@[expose] def IntegralModel.pathCoefficient (a : ℕ) (I : Fin a → Fin d)
    (u : MvPolynomial (Fin (a + 1) × Fin d) Λ) : MvPolynomial (Fin d) Λ :=
  M.pathMoment Λ d ι a I (pathSubstitution Λ d a I u)

/-- Characterizing equation for `pathCoefficient`. -/
theorem IntegralModel.pathCoefficient_def (a : ℕ) (I : Fin a → Fin d)
    (u : MvPolynomial (Fin (a + 1) × Fin d) Λ) :
    M.pathCoefficient Λ d ι a I u = M.pathMoment Λ d ι a I (pathSubstitution Λ d a I u) := by
  rfl

/-- Paper: Complete §III.4.6.1.1, (III.4.6.1.2), p. 356. The path map
`ρ^a u = ∑_I (λ_{i_1}⋯λ_{i_a})(P_I u) dx_{i_1} ∧ ⋯ ∧ dx_{i_a}` from `a`-cochains (polynomials in
the `a + 1` copies of the coordinates) to `a`-forms, the sum over ordered lists `I` of distinct
coordinates. In the basis `dx_J`, `J` increasing, the lists with underlying set `J` are `J ∘ σ`,
`σ ∈ S_a`, and `dx_{J∘σ} = sign(σ) dx_J`; the lists with repeated coordinates are excluded by the
printed condition that the coordinates be distinct (they do not occur as `J ∘ σ`). If `a > d` the
index type is empty (the sum is empty). In degree zero it is the evaluation on the given
generators (`pathCochainMap_degree_zero`). -/
@[expose] def IntegralModel.pathCochainMap (a : ℕ) (u : MvPolynomial (Fin (a + 1) × Fin d) Λ) :
    (Fin a ↪o Fin d) → MvPolynomial (Fin d) Λ :=
  fun J ↦ ∑ σ : Equiv.Perm (Fin a), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
    M.pathCoefficient Λ d ι a (fun k ↦ J (σ k)) u

/-- Characterizing equation for `pathCochainMap`. -/
theorem IntegralModel.pathCochainMap_def (a : ℕ) (u : MvPolynomial (Fin (a + 1) × Fin d) Λ)
    (J : Fin a ↪o Fin d) :
    M.pathCochainMap Λ d ι a u J = ∑ σ : Equiv.Perm (Fin a),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • M.pathCoefficient Λ d ι a (fun k ↦ J (σ k)) u := by
  rfl

/-- Paper: Complete §III.4.6.1.1, p. 356 ("In degree zero this is evaluation on the given
generators"). -/
theorem IntegralModel.pathCochainMap_degree_zero (u : MvPolynomial (Fin (0 + 1) × Fin d) Λ)
    (J : Fin 0 ↪o Fin d) :
    M.pathCochainMap Λ d ι 0 u J =
      MvPolynomial.aeval (fun p : Fin (0 + 1) × Fin d ↦ (MvPolynomial.X p.2 : MvPolynomial (Fin d) Λ))
        u := by
  rw [IntegralModel.pathCochainMap_def, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0)),
    Equiv.Perm.sign_one, IntegralModel.pathCoefficient_def, iii46Swp_pathMoment_zero]
  simp only [Units.val_one, one_smul]
  exact iii46Swp_constantCoeff_pathSubstitution Λ d _ u

/-- Paper: Complete Lemma III.4.6.1.1 (`3lt:bdry`, "The boundary and the order of vanishing"),
first assertion, p. 356. Formula (III.4.6.1.2) is a cochain map on rational jets: it takes the
differential `∑ (-1)^j δ^j` of the cosimplicial ring of the polynomial presentation to the
differential `∑ dx_i ∧ D_i` of the framed complex (`polyFramedDifferential`). Omitting the last
vertex gives zero, omitting an interior vertex cancels in pairs (the exterior signs are opposite and
the functionals commute), omitting the first vertex applies `D_{i_1}`. -/
theorem IntegralModel.pathCochainMap_cochainMap (a : ℕ)
    (u : MvPolynomial (Fin (a + 1) × Fin d) Λ) :
    M.pathCochainMap Λ d ι (a + 1) (jetDifferential Λ d a u) =
      M.polyFramedDifferential Λ d ι a (M.pathCochainMap Λ d ι a u) := by
  sorry

section Iii46SwpOrder

/-- Order filtration on `R[z_1,…,z_a]`: coefficient of `z^m` divisible by `hh^(n - |m|)`. -/
private def iii46Swp_Hord {R : Type*} [CommRing R] {σ : Type*} (hh : R) (n : ℕ)
    (p : MvPolynomial σ R) : Prop :=
  ∀ m : σ →₀ ℕ, hh ^ (n - m.degree) ∣ p.coeff m

private theorem iii46Swp_Hord_zero {R : Type*} [CommRing R] {σ : Type*} (hh : R)
    (p : MvPolynomial σ R) : iii46Swp_Hord hh 0 p := fun m ↦ by
  rw [Nat.zero_sub, pow_zero]
  exact one_dvd _

private theorem iii46Swp_Hord_add {R : Type*} [CommRing R] {σ : Type*} {hh : R} {n : ℕ}
    {p q : MvPolynomial σ R} (hp : iii46Swp_Hord hh n p) (hq : iii46Swp_Hord hh n q) :
    iii46Swp_Hord hh n (p + q) := fun m ↦ by
  exact dvd_add (hp m) (hq m)

private theorem iii46Swp_Hord_mul {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    {hh : R} {n n' : ℕ}
    {p q : MvPolynomial σ R} (hp : iii46Swp_Hord hh n p) (hq : iii46Swp_Hord hh n' q) :
    iii46Swp_Hord hh (n + n') (p * q) := fun m ↦ by
  rw [MvPolynomial.coeff_mul]
  refine Finset.dvd_sum fun x hx ↦ ?_
  have hx' : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hd : m.degree = x.1.degree + x.2.degree := by rw [← hx', map_add]
  refine (pow_dvd_pow hh (by omega : n + n' - m.degree ≤
    (n - x.1.degree) + (n' - x.2.degree))).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (hp x.1) (hq x.2)

private theorem iii46Swp_Hord_one_iff {R : Type*} [CommRing R] {σ : Type*} {hh : R}
    {p : MvPolynomial σ R} : iii46Swp_Hord hh 1 p ↔ hh ∣ p.coeff 0 := by
  constructor
  · intro h
    have h0 := h 0
    simpa only [map_zero, Nat.sub_zero, pow_one] using h0
  · intro h m
    by_cases hm : m = 0
    · subst hm
      simpa only [map_zero, Nat.sub_zero, pow_one] using h
    · have : 0 < m.degree := Nat.pos_of_ne_zero (fun h0 ↦ hm ((Finsupp.degree_eq_zero_iff _).mp h0))
      rw [Nat.sub_eq_zero_of_le this, pow_zero]
      exact one_dvd _

private theorem iii46Swp_constantCoeff_phi_X (a : ℕ) (I : Fin a → Fin d) (b : Fin (a + 1))
    (i : Fin d) :
    MvPolynomial.constantCoeff (pathSubstitution Λ d a I (MvPolynomial.X (b, i))) =
      MvPolynomial.X i := by
  rw [pathSubstitution_X]
  simp only [map_add, MvPolynomial.constantCoeff_C, map_sum, apply_ite MvPolynomial.constantCoeff,
    MvPolynomial.constantCoeff_X, map_zero, ite_self, Finset.sum_const_zero, add_zero]

private theorem iii46Swp_phi_gen (a : ℕ) (I : Fin a → Fin d)
    (q : MvPolynomial (Fin (a + 1) × Fin d) Λ)
    (hq : q ∈ jetDiagonalIdeal Λ d a ⊔ Ideal.span {MvPolynomial.C (ι PowerSeries.X)}) :
    iii46Swp_Hord (MvPolynomial.C (ι PowerSeries.X) : MvPolynomial (Fin d) Λ) 1
      (pathSubstitution Λ d a I q) := by
  rw [iii46Swp_Hord_one_iff]
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Submodule.mem_sup.mp hq
  rw [map_add, MvPolynomial.coeff_add]
  refine dvd_add ?_ ?_
  · have hker : jetDiagonalIdeal Λ d a ≤ RingHom.ker ((MvPolynomial.constantCoeff :
        MvPolynomial (Fin a) (MvPolynomial (Fin d) Λ) →+* _).comp
          (pathSubstitution Λ d a I).toRingHom) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨b, i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, iii46Swp_constantCoeff_phi_X, sub_self]
    have h0 := RingHom.mem_ker.mp (hker hq₁)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
    rw [← MvPolynomial.constantCoeff_eq, h0]
    exact dvd_zero _
  · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hq₂
    rw [map_mul]
    have hC : pathSubstitution Λ d a I (MvPolynomial.C (ι PowerSeries.X)) =
        MvPolynomial.C (MvPolynomial.C (ι PowerSeries.X)) := by
      simp only [pathSubstitution, MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq]
    rw [hC, mul_comm, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _

private theorem iii46Swp_phi_mem (a : ℕ) (I : Fin a → Fin d) (r : ℕ)
    (u : MvPolynomial (Fin (a + 1) × Fin d) Λ)
    (hu : u ∈ (jetDiagonalIdeal Λ d a ⊔ Ideal.span {MvPolynomial.C (ι PowerSeries.X)}) ^ r) :
    iii46Swp_Hord (MvPolynomial.C (ι PowerSeries.X) : MvPolynomial (Fin d) Λ) r
      (pathSubstitution Λ d a I u) := by
  refine Submodule.pow_induction_on_left' (M := jetDiagonalIdeal Λ d a ⊔
    Ideal.span {MvPolynomial.C (ι PowerSeries.X)})
    (C := fun n x _ ↦ iii46Swp_Hord (MvPolynomial.C (ι PowerSeries.X) : MvPolynomial (Fin d) Λ) n
      (pathSubstitution Λ d a I x)) ?_ ?_ ?_ hu
  · intro c
    exact iii46Swp_Hord_zero _ _
  · intro x y i hx hy hx' hy'
    rw [map_add]
    exact iii46Swp_Hord_add hx' hy'
  · intro m hm i x hx hx'
    rw [map_mul]
    have h := iii46Swp_Hord_mul (iii46Swp_phi_gen Λ d ι a I m hm) hx'
    rwa [Nat.add_comm] at h

end Iii46SwpOrder

/-- Paper: Complete Lemma III.4.6.1.1 (`3lt:bdry`), second assertion, polynomial helper, p. 356. In
degree `a` the map takes order at least `r` in the ideal `jetDiagonalIdeal ⊔ (h)` (the diagonal ideal
together with the parameter `h = ι X`, which lies in the kernel of the presentation) to order at least
`max(r - a, 0) = r - a` (natural subtraction) in `h = ι X`. A surviving monomial uses each `z_k`
with positive exponent, and (III.4.6.1.1) loses at most one power of `h` per step. The full
presentation kernel on an étale chart is `fullJets`. -/
theorem IntegralModel.pathCochainMap_order (a r : ℕ) (u : MvPolynomial (Fin (a + 1) × Fin d) Λ)
    (hu : u ∈ (jetDiagonalIdeal Λ d a ⊔ Ideal.span {MvPolynomial.C (ι PowerSeries.X)}) ^ r)
    (J : Fin a ↪o Fin d) :
    MvPolynomial.C (ι PowerSeries.X ^ (r - a)) ∣ M.pathCochainMap Λ d ι a u J := by
  rw [IntegralModel.pathCochainMap_def]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [zsmul_eq_mul]
  refine Dvd.dvd.mul_left ?_ _
  rw [IntegralModel.pathCoefficient_def, IntegralModel.pathMoment_def]
  refine Finset.dvd_sum fun m _ ↦ ?_
  have hord := iii46Swp_phi_mem Λ d ι a (fun k ↦ J (σ k)) r u hu m
  rw [map_pow]
  by_cases hz : ∃ k, m k = 0
  · obtain ⟨k, hk⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
      simp only [IntegralModel.momentWeight, hk, ↓reduceIte]), mul_zero]
    exact dvd_zero _
  · push Not at hz
    have hw : ∀ k : Fin a, (MvPolynomial.C (ι PowerSeries.X) : MvPolynomial (Fin d) Λ) ^ (m k - 1) ∣
        M.momentWeight (MvPolynomial.C.comp ι) (MvPolynomial.X (J (σ k))) (m k) := by
      intro k
      simp only [IntegralModel.momentWeight, hz k, ↓reduceIte]
      refine Dvd.dvd.mul_left ?_ _
      have h1 := map_dvd (MvPolynomial.C.comp ι : PowerSeries (𝓞 H) →+* MvPolynomial (Fin d) Λ)
        (M.momentSeries_dvd (Nat.pos_of_ne_zero (hz k)))
      simpa only [map_pow, RingHom.comp_apply] using h1
    have hprod := Finset.prod_dvd_prod_of_dvd _ _ fun k (_ : k ∈ Finset.univ) ↦ hw k
    rw [Finset.prod_pow_eq_pow_sum] at hprod
    have hdeg : m.degree = ∑ k, m k := Finsupp.degree_eq_sum m
    have hsum : ∑ k, m k = ∑ k, (m k - 1) + a := by
      have : ∀ k : Fin a, m k = (m k - 1) + 1 := fun k ↦ by have := hz k; omega
      calc ∑ k, m k = ∑ k, ((m k - 1) + 1) := Finset.sum_congr rfl fun k _ ↦ this k
        _ = _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
    refine (pow_dvd_pow _ (?_ : r - a ≤ (r - m.degree) + ∑ k, (m k - 1))).trans ?_
    · omega
    · rw [pow_add]
      exact mul_dvd_mul hord hprod

/-- Paper: Complete Lemma III.4.6.1.1 (`3lt:bdry`), p. 356 (sanity check on the ideal). The
parameter `h` lies in the kernel of the polynomial presentation `S[X] → B[X]`, `h ↦ 0`, but not in the
diagonal ideal `jetDiagonalIdeal`: at `a = 0` on the line that ideal is zero. So the diagonal ideal
alone is not the presentation kernel `K⁰`. -/
theorem missingH (H : Type) [Field H] [NumberField H] :
    let S := PowerSeries (𝓞 H)
    let X : Fin 1 → MvPolynomial (Fin 1) (𝓞 H) := MvPolynomial.X
    let h := (MvPolynomial.C PowerSeries.X : MvPolynomial (Fin 1 × Fin 1) S)
    h ∈ RingHom.ker (presentationMap H (fun p : Fin 1 × Fin 1 ↦ X p.2)) ∧
    h ∉ jetDiagonalIdeal S 1 0 := by
  refine ⟨presentationMap_ker_mem_h _, ?_⟩
  have hz : jetDiagonalIdeal (PowerSeries (𝓞 H)) 1 0 ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b, i, rfl⟩
    have hb : b = 0 := Fin.ext (by omega)
    rw [hb, sub_self]
    exact zero_mem _
  intro hh
  exact PowerSeries.X_ne_zero (R := 𝓞 H) (MvPolynomial.C_injective (Fin 1 × Fin 1)
    (PowerSeries (𝓞 H)) (by
      rw [map_zero]
      exact Ideal.mem_bot.mp (hz hh)))

/-- Paper: Complete Lemma III.4.6.1.1 (`3lt:bdry`, "The boundary and the order of vanishing"), p. 356,
(`3lt:pathmap`, `3lt:bdry`). The full statement on an étale chart `R` with a presentation
`P^a = S[x_{b,i}] → R^{⊗(a+1)}` given by finitely many generators `u` of `R` over `B` (a surjection
`presentationMap H u`) and kernel `K^a` (which contains `h` and the evaluated extra generators):
there are the `S`-linear path maps `ρ^a : P^a → ∏_{I ↪o Fin l} A`, `A = R⟦h⟧`, given by
(III.4.6.1.2), that is, the signed sums over orderings of the moment functionals `λ_{i_k}` applied
to the Taylor expansion `τ` of the images of the generators with one coordinate changed at each step
(for the coefficient of `h^n` only the positive increment exponents `≤ n + 1` contribute), such that

* they form a cochain map from `∑ (-1)^j δ^j` to the framed differential `M.framedDifferential`;
* an element of `(K^a)^r` goes to `h^{r-a} A` (`r - a` natural subtraction).

Here `x_i = pres(X_i)` are the coordinates of the chart and `τ a I b` is the Taylor expansion of `R`
at the vertex `b` when only the coordinates listed by `I` are changed (up to the vertex `b`). -/
theorem fullJets (ch : FramedChart H) {ι : Type} [Finite ι] (u : ι → ch.ring.obj)
    (hu : Function.Surjective (presentationMap H u)) :
    let R := ch.ring.obj
    let S := PowerSeries (𝓞 H)
    let A := PowerSeries R
    let α := PowerSeries.map (algebraMap (𝓞 H) R)
    let x := fun i ↦ PowerSeries.C (ch.pres (MvPolynomial.X i))
    let P := fun a : ℕ ↦ MvPolynomial (Fin (a+1) × ι) S
    let K := fun a : ℕ ↦ RingHom.ker (presentationMap H (fun p : Fin (a+1) × ι ↦ u p.2))
    ∃ ρ : ∀ a : ℕ, P a →ₗ[S] ((Fin a ↪o Fin ch.dim) → A),
      ∃ τ : ∀ a : ℕ, (Fin a → Fin ch.dim) → Fin (a+1) → R →+* MvPowerSeries (Fin a) A,
      (∀ (a : ℕ) (I : Fin a → Fin ch.dim),
        (∀ b r, MvPowerSeries.constantCoeff (τ a I b r) = PowerSeries.C r) ∧
        (∀ b t, τ a I b (algebraMap (𝓞 H) R t) =
          MvPowerSeries.C (PowerSeries.C (algebraMap (𝓞 H) R t))) ∧
        ∀ b i, τ a I b (ch.pres (MvPolynomial.X i)) = (MvPowerSeries.C (x i) : MvPowerSeries (Fin a) A) +
          ∑ k : Fin a, if k.val < b.val ∧ I k = i then (MvPowerSeries.X k : MvPowerSeries (Fin a) A) else 0) ∧
      (∀ (a n : ℕ) (z : P a) J, PowerSeries.coeff n (ρ a z J) =
        ∑ σ : Equiv.Perm (Fin a), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
          (let I := fun k ↦ J (σ k)
           let y := MvPolynomial.eval₂ (MvPowerSeries.C.comp α)
             (fun p ↦ τ a I p.1 (u p.2)) z
           ∑ ν : Fin a → Fin (n+1), PowerSeries.coeff n
             (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun k ↦ (ν k).val+1)) y *
               ∏ k, M.momentWeight α (x (I k)) ((ν k).val+1)))) ∧
      (∀ (a : ℕ) (z : P a), ρ (a+1)
        (∑ j : Fin (a+2), ((-1 : ℤ)^j.val) •
          MvPolynomial.rename (fun p : Fin (a+1) × ι ↦ (j.succAbove p.1, p.2)) z) =
        M.framedDifferential ch.frame a (ρ a z)) ∧
      ∀ (a r : ℕ) (z : P a), z ∈ (K a)^r → ∀ J, PowerSeries.X^(r-a) ∣ ρ a z J := by
  sorry

end Jets

end Masullo.ADIII
