module

public import Masullo.PartIII.Chapter4.DivisionSeries
public import Masullo.PartIII.Chapter1.Principalizers.FramedComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.RingTheory.Smooth.Basic
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy
import Masullo.PartIII.Chapter4.FormalGroupDerivative_Imports

/-! Complete, Part III, Chapter 4, §§III.4.1.2–III.4.1.3 ("Change of coordinates for the formal
group derivative" and "The obstruction to functoriality"), pp. 305–309.

Covers:
* §III.4.1.2, (III.4.1.2.1), p. 305: the parameterized formal-group derivative operators `D_i(t)`
  and the framed complex `C_{G,g}(R) = (Ω•_{R/B}⟦h⟧, ∑_i dx_i ∧ D_i(h))` over `S = B⟦h⟧`
  (reusing `IntegralModel.framedComplex` from `FramedComplex.lean` and `intQuotient`,
  `localDivisionFactor`, `residueChar` from `DivisionSeries.lean`), together with its canonical
  derived reduction modulo `h` to the algebraic de Rham complex `Ω•_{R/B}`.
* Theorem III.4.1.2.1 (`3lt:ind`), p. 305: individual lifting of any `B`-linear cochain map
  `α : Ω•_{R/B} → Ω•_{R'/B}` to `C_{G,g}(R) ⟶ C_{G,g'}(R')` in `D(S)`, and independence of étale
  coordinates (isomorphism inducing the identity modulo `h`).
* Remark III.4.1.2.2, p. 307: nonuniqueness of individual self-comparisons on the polynomial line
  via the `(1 + h)` block-scaling automorphism on `x^p ↦ s_p x^{p-1} dx`.
* §III.4.1.2.4, pp. 307–308: the division-factor reduction `d_{v,j} ≡ σ_v^{j-1}(π_v) (mod d_{v,1})`
  for `j > 1` and valuation `e - 1` of `(s_p / d_{v,1}) mod d_{v,1}`.
* Theorem III.4.1.3.1 (`3lt:nofun`), pp. 308–309: obstruction to functoriality on polynomial
  `B`-algebras (and already on the point, line, and plane) whenever some finite place `v` of `F`
  is ramified over `p`, via the forced unital Frobenius lift `λ : B → V_w⟦h⟧/(s_p)` (III.4.1.3.2),
  together with the Minkowski corollary for every number field `F ≠ ℚ`.
* Example III.4.1.3.2, p. 309: "The smallest two levels" over `F = H = ℚ(√2)` at the dyadic place
  `v ∣ 2` (`Q = 2`, `e = 2`, `ϖ = π_v = √2`), serving also as a joint-hypothesis non-vacuity
  witness for the ramification obstruction.

All standing hypotheses from §§III.4.1.1–III.4.1.3 (`g : Ground F H`, `c : CoherentGenerators g`,
`M : IntegralModel c`, `t : FrameTaylor f`, `s : LocalGround g v w`, `hv`) are passed explicitly
rather than via proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory NumberField IsDedekindDomain
open scoped nonZeroDivisors

attribute [local instance] HasDerivedCategory.standard

/-! ### Parameterized formal-group derivative operators (Complete III.4.1.2, (III.4.1.2.1)) -/

section FormalGroupDerivativeOps

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.1.1–III.4.1.2, pp. 304–305. For natural numbers `n`, the integer
division series `s_n(h) = [n]_G(h) / h` of `DivisionSeries` coincides with the formal-module
scalar quotient `M.scalarQuotient (n : 𝓞 F)` of `FramedComplex`. -/
theorem IntegralModel.intQuotient_natCast_eq_scalarQuotient (n : ℕ) :
    M.intQuotient (n : ℤ) = M.scalarQuotient (n : 𝓞 F) := by
  simp only [IntegralModel.intQuotient, IntegralModel.scalarQuotient, Int.cast_natCast]

variable {d : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. The parameterized formal-group directional
derivative `D_i(u) = ∑_{j ≥ 0} u^j ∑_{r=1}^{j+1} b_{jr} x_i^{r-1} ∂_i^{[r]}` on `R⟦h⟧` for a
formal parameter `u ∈ S = B⟦h⟧` (valid for `u.constantCoeff = 0`, where the inner sum over `j ≤ l`
is exact). At `u = h` this recovers `M.framedDirection t i`; at `u = 0` it is the ordinary
coordinate derivative `∂_i`. -/
@[expose] def IntegralModel.framedDirectionAt
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (u : PowerSeries (𝓞 H)) (i : Fin d) (a : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun k ↦
    ∑ l ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (l + 1),
        algebraMap (𝓞 H) R (PowerSeries.coeff l (u ^ j)) *
          ∑ r ∈ Finset.Icc 1 (j + 1),
            algebraMap (𝓞 H) R (M.newtonCoeff j r) * f (MvPolynomial.X i) ^ (r - 1) *
              PowerSeries.coeff r (t.lift i (PowerSeries.coeff (k - l) a))

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. At the formal parameter `u = h`,
`D_i(h)` agrees with the framed direction operator `M.framedDirection t i`. -/
theorem IntegralModel.framedDirectionAt_X
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (i : Fin d) (a : PowerSeries R) :
    M.framedDirectionAt t PowerSeries.X i a = M.framedDirection t i a := by
  apply PowerSeries.ext
  intro k
  simp only [IntegralModel.framedDirectionAt, IntegralModel.framedDirection, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · simp only [PowerSeries.coeff_X_pow_self, map_one, one_mul]
  · intro j _ hj
    simp only [PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hj), map_zero, zero_mul]
  · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]

/-- Paper: Complete III.4.1.2, p. 305. At `u = 0`, `D_i(0)` is the ordinary coordinate
derivative `∂_i = ∂_i^{[1]}` applied coefficientwise to `R⟦h⟧` (giving `d_g(0) = d`). -/
theorem IntegralModel.framedDirectionAt_zero
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (i : Fin d) (a : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (M.framedDirectionAt t 0 i a) =
      PowerSeries.coeff 1 (t.lift i (PowerSeries.coeff k a)) := by
  obtain ⟨_, _, _, hNewton⟩ := M.newtonInterpolation 0
  have h01 : M.newtonCoeff 0 1 = 1 := by
    have h := (hNewton 1).2
    rw [PowerSeries.coeff_zero_eq_constantCoeff, (M.scalarQuotient_spec _).2] at h
    simpa only [Nat.cast_one, map_one, Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_self, mul_one] using h.symm
  have hpower (l j : ℕ) (hj : j ≠ 0) :
      PowerSeries.coeff l ((0 : PowerSeries (𝓞 H)) ^ j) = 0 := by
    rw [zero_pow hj, map_zero]
  rw [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, PowerSeries.coeff_one, ite_true, map_one, Finset.Icc_self,
        Finset.sum_singleton, h01, Nat.sub_self, Nat.sub_zero, one_mul]
    · intro j _ hj
      simp only [hpower 0 j hj, map_zero, zero_mul]
    · simp only [Finset.mem_range, Nat.zero_lt_succ, not_true_eq_false, false_implies]
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · simp only [hj, pow_zero, PowerSeries.coeff_one, ite_eq_right hl, map_zero, zero_mul]
    · simp only [hpower l j hj, map_zero, zero_mul]
  · simp only [Finset.mem_range, Nat.zero_lt_succ, not_true_eq_false, false_implies]

/-- Paper: Complete III.4.1.2, p. 305. On a monomial `x_i^{n+1}`, the parameterized formal-group
derivative satisfies `D_i(u)(x_i^{n+1}) = s_{n+1}(u) x_i^n` whenever `u(0) = 0`. -/
theorem IntegralModel.framedDirectionAt_monomial
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {u : PowerSeries (𝓞 H)} (hu : u.constantCoeff = 0) (i : Fin d) (n : ℕ) :
    M.framedDirectionAt t u i (PowerSeries.C (f (MvPolynomial.X i) ^ (n + 1))) =
      ((M.intQuotient (n + 1 : ℕ)).subst u).map (algebraMap (𝓞 H) R) *
        PowerSeries.C (f (MvPolynomial.X i) ^ n) := by
  rw [M.intQuotient_natCast_eq_scalarQuotient]
  apply PowerSeries.ext
  intro k
  have hm (a : PowerSeries (𝓞 H)) :
      PowerSeries.coeff k (MvPowerSeries.map (algebraMap (𝓞 H) R) a) =
        algebraMap (𝓞 H) R (PowerSeries.coeff k a) :=
    PowerSeries.coeff_map _ _ _
  rw [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, hm,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hu),
    finsum_eq_sum_of_support_subset (s := Finset.range (k + 1))]
  · rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
        map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := congrArg (PowerSeries.coeff j) ((M.framedDirection_spec t i).2 n)
      rw [IntegralModel.framedDirection, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_map, Finset.sum_eq_single j] at h
      · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C] at h
        rw [h, smul_eq_mul, map_mul, mul_assoc, mul_left_comm]
      · intro l hl hlj
        have hs : j - l ≠ 0 := by rw [Finset.mem_range] at hl; omega
        simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero, mul_zero, Finset.sum_const_zero]
      · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]
    · intro l hl hlk
      have hs : k - l ≠ 0 := by rw [Finset.mem_range] at hl; omega
      simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero, mul_zero, Finset.sum_const_zero]
    · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]
  · intro j hj
    by_contra hn
    simp only [Finset.coe_range, Set.mem_Iio] at hn
    have hz := PowerSeries.nat_le_order_iff.mp
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j hu) k (by omega : k < j)
    exact hj (by dsimp only; rw [hz, smul_zero])

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. On a monomial `x_i^{n+1}`, the operator
`D_i(h)` gives `s_{n+1}(h) x_i^n` using `M.intQuotient`. -/
theorem IntegralModel.framedDirection_monomial_intQuotient
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (i : Fin d) (n : ℕ) :
    M.framedDirection t i (PowerSeries.C (f (MvPolynomial.X i) ^ (n + 1))) =
      (M.intQuotient (n + 1 : ℕ)).map (algebraMap (𝓞 H) R) *
        PowerSeries.C (f (MvPolynomial.X i) ^ n) := by
  rw [M.intQuotient_natCast_eq_scalarQuotient (n + 1)]
  exact (M.framedDirection_spec t i).2 n

section WeightedTaylorOperators

private def weightedTaylorDirection {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (u : PowerSeries (𝓞 H)) (i : Fin d) (l : ℕ) : Module.End (𝓞 H) R :=
  ∑ b ∈ (Finset.range (l + 1)).sigma (fun j ↦ Finset.Icc 1 (j + 1)),
    (algebraMap (𝓞 H) R (PowerSeries.coeff l (u ^ b.1) * M.newtonCoeff b.1 b.2) *
        f (MvPolynomial.X i) ^ (b.2 - 1)) •
      (((PowerSeries.coeff b.2).restrictScalars (𝓞 H)).comp (t.lift i).toLinearMap)

private theorem weightedTaylorDirection_commute {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (u : PowerSeries (𝓞 H)) {i j : Fin d} (hij : i ≠ j)
    (p q : ℕ) (a : R) :
    weightedTaylorDirection M t u i p (weightedTaylorDirection M t u j q a) =
      weightedTaylorDirection M t u j q (weightedTaylorDirection M t u i p a) := by
  simp only [weightedTaylorDirection, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
    smul_eq_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [taylor_coeff_mul_weight t hij, taylor_coeff_mul_weight t hij.symm,
    taylor_coeff_commute t i j]
  ring

private theorem framedDirectionAt_coeff {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (u : PowerSeries (𝓞 H)) (i : Fin d) (a : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (M.framedDirectionAt t u i a) =
      ∑ l ∈ Finset.range (k + 1),
        weightedTaylorDirection M t u i l (PowerSeries.coeff (k - l) a) := by
  simp only [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, weightedTaylorDirection,
    LinearMap.sum_apply, Finset.sum_sigma, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, smul_eq_mul, map_mul,
    Finset.mul_sum, mul_assoc]

end WeightedTaylorOperators

/-- Paper: Complete III.4.1.2, p. 305. For any formal parameter `u ∈ S` with `u(0) = 0`, the
operators `D_i(u)` corresponding to distinct coordinates commute. -/
theorem IntegralModel.framedDirectionAt_commute
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {u : PowerSeries (𝓞 H)} (hu : u.constantCoeff = 0) (i j : Fin d) :
    Function.Commute (M.framedDirectionAt t u i) (M.framedDirectionAt t u j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  · intro a
    apply PowerSeries.ext
    intro k
    simp only [framedDirectionAt_coeff, map_sum]
    rw [convolution_sum_swap]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsub_right_comm, weightedTaylorDirection_commute M t u hij]

end FormalGroupDerivativeOps

/-! ### Derived complexes and canonical reduction modulo `h` (Complete III.4.1.2, p. 305) -/

section DerivedReduction

universe u

/-- Paper: Complete III.4.1.2, p. 305; III.4.1.3, p. 308. Derived reduction modulo `h`,
defined as total derived extension of scalars `− ⊗ᴸ_{B⟦h⟧} B : D(B⟦h⟧) ⥤ D(B)` along the
constant-term quotient homomorphism `PowerSeries.constantCoeff : B⟦h⟧ →+* B` (`h ↦ 0`). -/
@[expose] def derivedModH (B : Type u) [CommRing B] :
    DerivedCategory (ModuleCat.{u} (PowerSeries B)) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (PowerSeries.constantCoeff (R := B))).functor

/-- Paper: Complete III.4.1.2, p. 305; III.4.1.3, p. 308. The ordinary algebraic de Rham complex
`Ω•_{R/B}` regarded as an object of the derived category `D(B)`. -/
@[expose] def deRhamDerivedComplex (B R : Type u) [CommRing B] [CommRing R] [Algebra B R] :
    DerivedCategory (ModuleCat.{u} B) :=
  DerivedCategory.Q.obj
    ((KaehlerDifferential.deRhamComplex B R).extend ComplexShape.embeddingUpNat)

variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. The formal-group derivative complex
`C_{G,g}(R) = (Ω•_{R/B}⟦h⟧, ∑_i dx_i ∧ D_i(h))` regarded as an object of `D(S)`, where
`S = B⟦h⟧`. -/
@[expose] def IntegralModel.framedDerivedComplex
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))) :=
  DerivedCategory.Q.obj ((M.framedComplex t).extend ComplexShape.embeddingUpNat)

/-- Paper: Complete III.4.1.2, p. 305. In degree `k`, evaluation at `h = 0` followed by the
frame basis `dx_{I(0)} ∧ ⋯ ∧ dx_{I(k-1)}` defines an `S`-linear map from the degree-`k` term of
`C_{G,g}(R)` to `Ω^k_{R/B}` with scalars restricted along `PowerSeries.constantCoeff : S →+* B`. -/
@[expose] def framedDegreeToRestrictedDeRham
    (f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R) (k : ℕ) :
    ModuleCat.of (PowerSeries (𝓞 H)) ((Fin k ↪o Fin d) → PowerSeries R) ⟶
      (ModuleCat.restrictScalars.{u} (PowerSeries.constantCoeff (R := 𝓞 H))).obj
        ((KaehlerDifferential.deRhamComplex (𝓞 H) R).X k) :=
  ModuleCat.ofHom
    (R := PowerSeries (𝓞 H))
    (X := ModuleCat.of (PowerSeries (𝓞 H)) ((Fin k ↪o Fin d) → PowerSeries R))
    (Y := (ModuleCat.restrictScalars.{u} (PowerSeries.constantCoeff (R := 𝓞 H))).obj
      ((KaehlerDifferential.deRhamComplex (𝓞 H) R).X k))
    { toFun := fun a ↦
        ∑ I : Fin k ↪o Fin d,
          PowerSeries.constantCoeff (a I) •
            exteriorPower.ιMulti R k fun j ↦
              KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))
      map_add' := fun a b ↦ by
        change (∑ I : Fin k ↪o Fin d,
          PowerSeries.constantCoeff (a I + b I) •
            exteriorPower.ιMulti R k fun j ↦
              KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))) =
          (∑ I : Fin k ↪o Fin d,
            PowerSeries.constantCoeff (a I) •
              exteriorPower.ιMulti R k fun j ↦
                KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))) +
          (∑ I : Fin k ↪o Fin d,
            PowerSeries.constantCoeff (b I) •
              exteriorPower.ιMulti R k fun j ↦
                KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j))))
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ by
        change (∑ I : Fin k ↪o Fin d,
          PowerSeries.constantCoeff (s • a I) •
            exteriorPower.ιMulti R k fun j ↦
              KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))) =
          PowerSeries.constantCoeff s •
            ∑ I : Fin k ↪o Fin d,
              PowerSeries.constantCoeff (a I) •
                exteriorPower.ιMulti R k fun j ↦
                  KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        have hcoeff : PowerSeries.constantCoeff (s • a I) =
            algebraMap (𝓞 H) R (PowerSeries.constantCoeff s) *
              PowerSeries.constantCoeff (a I) := by
          change PowerSeries.constantCoeff
            (PowerSeries.map (algebraMap (𝓞 H) R) s * a I) = _
          rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff]
        rw [hcoeff, mul_smul, algebraMap_smul] }

/-- Paper: Complete III.4.1.2, p. 305. The adjoint `B`-linear map in degree `k` from
`C_{G,g}(R)^k ⊗_S B` to `Ω^k_{R/B}`. -/
@[expose] def framedDegreeReductionMap
    (f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R) (k : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} (PowerSeries.constantCoeff (R := 𝓞 H))).obj
        (ModuleCat.of (PowerSeries (𝓞 H)) ((Fin k ↪o Fin d) → PowerSeries R)) ⟶
      (KaehlerDifferential.deRhamComplex (𝓞 H) R).X k :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (PowerSeries.constantCoeff (R := 𝓞 H))).homEquiv _ _).symm
    (framedDegreeToRestrictedDeRham f k)

section ReducedFramedDifferential

private theorem frameTaylor_coeff_one_eq_coord
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (b : Module.Basis (Fin d) R (Ω[R⁄𝓞 H]))
    (hb : ∀ i, b i = KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X i)))
    (i : Fin d) (a : R) :
    PowerSeries.coeff 1 (t.lift i a) = b.coord i (KaehlerDifferential.D (𝓞 H) R a) := by
  classical
  let δ : Derivation (𝓞 H) R R :=
    { toFun := fun x ↦ PowerSeries.coeff 1 (t.lift i x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes, PowerSeries.algebraMap_apply,
          PowerSeries.coeff_C_mul, RingHom.id_apply]
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, PowerSeries.coeff_one,
          ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      leibniz' := fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, PowerSeries.coeff_one_mul,
          t.origin, smul_eq_mul]
        ring }
  let e : (Ω[R⁄𝓞 H] →ₗ[R] R) ≃ₗ[R] Derivation (𝓞 H) R R :=
    KaehlerDifferential.linearMapEquivDerivation (𝓞 H) R
  have he : e.symm δ = b.coord i := by
    apply b.ext
    intro j
    rw [hb, ← KaehlerDifferential.linearMapEquivDerivation_apply_apply,
      LinearEquiv.apply_symm_apply, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    change PowerSeries.coeff 1 (t.lift i (f (MvPolynomial.X j))) = _
    rw [t.shift, map_add, PowerSeries.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add]
    by_cases h : i = j
    · subst j
      simp only [ite_true, PowerSeries.coeff_one_X]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  have hδ := congrArg (fun g : Derivation (𝓞 H) R R ↦ g a)
    ((e.apply_symm_apply δ).symm.trans (congrArg e he))
  exact hδ

private theorem framedDifferential_constantCoeff
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (k : ℕ) (a : (Fin k ↪o Fin d) → PowerSeries R) (I : Fin (k+1) ↪o Fin d) :
    PowerSeries.constantCoeff (M.framedDifferential t k a I) =
      ∑ j : Fin (k+1), (-1 : R) ^ j.val *
        PowerSeries.coeff 1 (t.lift (I j) (PowerSeries.constantCoeff
          (a (j.succAboveOrderEmb.trans I)))) := by
  have hD (i : Fin d) (z : PowerSeries R) :
      PowerSeries.constantCoeff ((M.exists_framedLinear t).choose i z) =
        PowerSeries.coeff 1 (t.lift i (PowerSeries.constantCoeff z)) := by
    rw [(M.exists_framedLinear t).choose_spec, ← M.framedDirectionAt_X]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply z,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (M.framedDirectionAt t PowerSeries.X i z),
      ← M.framedDirectionAt_zero t i z 0]
    simp only [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero]
  simp only [IntegralModel.framedDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul, hD]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

attribute [local instance] Classical.propDecidable

-- Expand along the new first row. Each minor tests whether the remaining indices equal J.
private theorem exteriorBasis_coord_insert {T : Type*} [CommRing T]
    {W : Type*} [AddCommGroup W] [Module T W] {k d : ℕ} (b : Module.Basis (Fin d) T W)
    (I : Fin (k+1) ↪o Fin d) (J : Fin k ↪o Fin d) (ω : W) :
    (b.exteriorPower (k+1)).coord (Set.powersetCard.ofFinEmbEquiv I)
        (exteriorPower.ιMulti T (k+1) (Fin.cons ω fun j ↦ b (J j))) =
      ∑ j : Fin (k+1), if J = j.succAboveOrderEmb.trans I then
        (-1 : T) ^ j.val * b.coord (I j) ω else 0 := by
  classical
  rw [exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_succ_row_zero]
  simp only [Matrix.of_apply, Fin.cons_zero, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let L := j.succAboveOrderEmb.trans I
  let s := Set.powersetCard.ofFinEmbEquiv L
  let r := Set.powersetCard.ofFinEmbEquiv J
  have hm := exteriorPower.ιMultiDual_apply_ιMulti T k b s (fun i ↦ b (J i))
  simp only [s, Equiv.symm_apply_apply] at hm
  have hm' : (exteriorPower.ιMultiDual T k b s) (exteriorPower.ιMulti T k fun i ↦ b (J i)) =
      Matrix.det ((Matrix.of fun (i j : Fin (k+1)) ↦
        b.coord (I j) (Fin.cons (α := fun _ ↦ W) ω (fun i ↦ b (J i)) i)).submatrix
        Fin.succ j.succAbove) := hm
  rw [← hm']
  have hw : exteriorPower.ιMulti T k (fun i ↦ b (J i)) = exteriorPower.ιMulti_family T k b r := by
    rw [exteriorPower.ιMulti_family, show Set.powersetCard.ofFinEmbEquiv.symm r = J from
      Equiv.symm_apply_apply _ _]
    rfl
  rw [hw]
  by_cases h : J = L
  · have he : r = s := congrArg Set.powersetCard.ofFinEmbEquiv h
    rw [he, exteriorPower.ιMultiDual_apply_diag, mul_one, ite_eq_left h]
  · have he : s ≠ r := fun hr ↦ h (Set.powersetCard.ofFinEmbEquiv.injective hr.symm)
    rw [exteriorPower.ιMultiDual_apply_nondiag _ _ _ _ _ he, mul_zero, ite_eq_right h]

private theorem reducedDeRham_sum
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (b : Module.Basis (Fin d) R (Ω[R⁄𝓞 H]))
    (hb : ∀ i, b i = KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X i)))
    (k : ℕ) (a : (Fin k ↪o Fin d) → PowerSeries R) :
    KaehlerDifferential.deRhamDifferential (A := 𝓞 H) k
        (∑ J, PowerSeries.constantCoeff (a J) • exteriorPower.ιMulti R k
          fun j ↦ KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (J j)))) =
      ∑ I : Fin (k+1) ↪o Fin d, PowerSeries.constantCoeff (M.framedDifferential t k a I) •
        exteriorPower.ιMulti R (k+1)
          fun j ↦ KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j))) := by
  let B := 𝓞 H
  let D := KaehlerDifferential.deRhamDifferential (A := B) (B := R) k
  let forms (m : ℕ) (I : Fin m ↪o Fin d) :=
    exteriorPower.ιMulti R m fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (I j)))
  let c₀ (J : Fin k ↪o Fin d) := PowerSeries.constantCoeff (a J)
  let c₁ (I : Fin (k+1) ↪o Fin d) := PowerSeries.constantCoeff (M.framedDifferential t k a I)
  let b' := b.exteriorPower (k+1)
  let e : (Fin (k+1) ↪o Fin d) ≃ _ := Set.powersetCard.ofFinEmbEquiv
  apply b'.ext_elem
  intro s
  obtain ⟨I, rfl⟩ := e.surjective s
  change b'.coord (e I) (D (∑ J, c₀ J • forms k J)) =
    b'.coord (e I) (∑ L, c₁ L • forms (k+1) L)
  have hrow (J : Fin k ↪o Fin d) :
      b'.coord (e I) (D (c₀ J • forms k J)) =
        ∑ j : Fin (k+1), if J = j.succAboveOrderEmb.trans I then
          (-1 : R) ^ j.val * b.coord (I j) (KaehlerDifferential.D B R (c₀ J)) else 0 := by
    let w : Fin (k+1) → R := Fin.cons (c₀ J) (fun j ↦ f (MvPolynomial.X (J j)))
    have hw := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := B) k w
    change D (c₀ J • forms k J) = _ at hw
    have hv : (fun j ↦ KaehlerDifferential.D B R (w j)) =
        Fin.cons (KaehlerDifferential.D B R (c₀ J)) (fun j ↦ b (J j)) := by
      funext j
      refine Fin.cases rfl (fun m ↦ ?_) j
      exact (hb (J m)).symm
    rw [hw, hv]
    exact exteriorBasis_coord_insert b I J _
  have hb' (L : Fin (k+1) ↪o Fin d) : forms (k+1) L = b' (e L) := by
    dsimp only [b', e, forms]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
    exact congrArg (exteriorPower.ιMulti R (k+1)) (funext fun j ↦ (hb (L j)).symm)
  rw [map_sum, map_sum, map_sum]
  simp only [hrow, hb']
  rw [Finset.sum_comm]
  trans c₁ I
  · dsimp only [c₁, c₀]
    simp only [framedDifferential_constantCoeff, frameTaylor_coeff_one_eq_coord t b hb]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, e.injective.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ReducedFramedDifferential

/-- Paper: Complete III.4.1.2, p. 305. Because `d_g(0) = d` on an étale frame, the degreewise
reduction maps `C_{G,g}(R)^k ⊗_S B → Ω^k_{R/B}` commute with the differentials. -/
theorem IntegralModel.framedDegreeReduction_comm
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (k : ℕ) :
    let q := PowerSeries.constantCoeff (R := 𝓞 H)
    let extC := ((ModuleCat.extendScalars.{u, u, u} q).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (M.framedComplex t)
    framedDegreeReductionMap f k ≫ (KaehlerDifferential.deRhamComplex (𝓞 H) R).d k (k + 1) =
      extC.d k (k + 1) ≫ framedDegreeReductionMap f (k + 1) := by
  classical
  let B := 𝓞 H
  let q := PowerSeries.constantCoeff (R := B)
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} q
  let C := KaehlerDifferential.deRhamComplex B R
  let K := M.framedComplex t
  have hd : K.d k (k + 1) = ModuleCat.ofHom (M.framedDifferential t k) :=
    CochainComplex.of_d (fun i ↦ ModuleCat.of (PowerSeries B) ((Fin i ↪o Fin d) → PowerSeries R))
      (fun i ↦ ModuleCat.ofHom (M.framedDifferential t i)) k
  let kd := ModuleCat.ofHom (M.framedDifferential t k)
  let e₀ := framedDegreeToRestrictedDeRham f k
  let e₁ := framedDegreeToRestrictedDeRham f (k+1)
  let dR := C.d k (k+1)
  change framedDegreeReductionMap f k ≫ dR =
    (ModuleCat.extendScalars q).map (K.d k (k+1)) ≫ framedDegreeReductionMap f (k+1)
  rw [hd]
  suffices hh : e₀ ≫ (ModuleCat.restrictScalars q).map dR = kd ≫ e₁ by
    calc
      _ = (adj.homEquiv _ _).symm (e₀ ≫ (ModuleCat.restrictScalars q).map dR) :=
        (adj.homEquiv_naturality_right_symm e₀ dR).symm
      _ = (adj.homEquiv _ _).symm (kd ≫ e₁) := congrArg _ hh
      _ = _ := adj.homEquiv_naturality_left_symm kd e₁
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let A := MvPolynomial (Fin d) B
  let : Algebra A R := f.toRingHom.toAlgebra
  let : IsScalarTower B A R := IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  let : Algebra.Etale A R := t.etale.toAlgebra
  let b := ((KaehlerDifferential.mvPolynomialBasis B (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B A R)
  have hb (i : Fin d) : b i = KaehlerDifferential.D B R (f (MvPolynomial.X i)) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl

  change ((KaehlerDifferential.deRhamComplex B R).d k (k+1)).hom
    (∑ J, PowerSeries.constantCoeff (a J) • exteriorPower.ιMulti R k
      fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (J j)))) =
      ∑ I, PowerSeries.constantCoeff (M.framedDifferential t k a I) •
        exteriorPower.ιMulti R (k+1) fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (I j)))
  rw [KaehlerDifferential.deRhamComplex_d]
  exact reducedDeRham_sum M t b hb k a

/-- Paper: Complete III.4.1.2, p. 305. The canonical `B`-linear cochain map
`C_{G,g}(R) ⊗_S B ⟶ Ω•_{R/B}` induced by setting `h = 0` and mapping coordinates to the étale
basis `dx_{I(0)} ∧ ⋯ ∧ dx_{I(k-1)}`. -/
@[expose] def IntegralModel.framedComplexReductionHom
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    ((ModuleCat.extendScalars.{u, u, u} (PowerSeries.constantCoeff (R := 𝓞 H))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (M.framedComplex t) ⟶
      KaehlerDifferential.deRhamComplex (𝓞 H) R :=
  CochainComplex.ofHom
    (fun k ↦ framedDegreeReductionMap f k)
    (fun k ↦ (M.framedDegreeReduction_comm t k).symm)

section FramedDegreeBasis

private theorem framedDegreeReduction_bijective
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (k : ℕ) :
    Function.Bijective (framedDegreeReductionMap f k) := by
  classical
  let B := 𝓞 H
  let A := MvPolynomial (Fin d) B
  let : Algebra A R := f.toRingHom.toAlgebra
  let : IsScalarTower B A R := IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  let : Algebra.Etale A R := t.etale.toAlgebra
  let b := ((KaehlerDifferential.mvPolynomialBasis B (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B A R)
  have hb (i : Fin d) : b i = KaehlerDifferential.D B R (f (MvPolynomial.X i)) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  let forms := (b.exteriorPower k).reindex Set.powersetCard.ofFinEmbEquiv.symm
  let q := PowerSeries.constantCoeff (R := B)
  let E := (Fin k ↪o Fin d) → PowerSeries R
  let : Algebra (PowerSeries B) B := q.toAlgebra
  have hq : Function.Surjective (algebraMap (PowerSeries B) B) :=
    fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  have hmap (a : E) :
      framedDegreeReductionMap f k ((1 : B) ⊗ₜ[PowerSeries B] a) =
        forms.equivFun.symm (fun I ↦ PowerSeries.constantCoeff (a I)) := by
    rw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
    simp only [framedDegreeReductionMap, Equiv.apply_symm_apply, Module.Basis.equivFun_symm_apply]
    change (∑ I, PowerSeries.constantCoeff (a I) •
      exteriorPower.ιMulti R k (fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (I j))))) =
      ∑ I, PowerSeries.constantCoeff (a I) • forms I
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
    congr 1
    exact congrArg (exteriorPower.ιMulti R k) (funext fun j ↦ (hb (I j)).symm)
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (framedDegreeReductionMap f k).hom).2
    intro x hx
    obtain ⟨a, rfl⟩ := TensorProduct.mk_surjective (PowerSeries B) E B hq x
    have hcoeff : ∀ I, PowerSeries.constantCoeff (a I) = 0 := by
      have h := forms.equivFun.symm.injective ((hmap a).symm.trans (hx.trans (map_zero _).symm))
      exact fun I ↦ congrFun h I
    choose z hz using fun I ↦ PowerSeries.X_dvd_iff.mpr (hcoeff I)
    have hza : a = (PowerSeries.X : PowerSeries B) • z := by
      funext I
      change a I = PowerSeries.map (algebraMap B R) PowerSeries.X * z I
      rw [PowerSeries.map_X]
      exact hz I
    change (1 : B) ⊗ₜ[PowerSeries B] a = 0
    rw [hza, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change (q PowerSeries.X) ⊗ₜ[PowerSeries B] z = 0
    rw [PowerSeries.constantCoeff_X, TensorProduct.zero_tmul]
  · intro x
    refine ⟨(1 : B) ⊗ₜ[PowerSeries B] (fun I ↦ PowerSeries.C (forms.equivFun x I)), ?_⟩
    rw [hmap]
    simp only [PowerSeries.constantCoeff_C]
    exact forms.equivFun.symm_apply_apply x

end FramedDegreeBasis

/-- Paper: Complete III.4.1.2, p. 305. On any étale frame `f`, the ordinary reduction
`C_{G,g}(R) ⊗_S B ⟶ Ω•_{R/B}` is an isomorphism of cochain complexes of `B`-modules. -/
theorem IntegralModel.framedComplexReductionHom_isIso
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsIso (M.framedComplexReductionHom t) := by
  classical
  let (k : ℕ) : IsIso ((M.framedComplexReductionHom t).f k) := by
    change IsIso (framedDegreeReductionMap f k)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact framedDegreeReduction_bijective t k
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Paper: Complete III.4.1.2, p. 305. The canonical comparison morphism in `D(B)` from the
derived reduction modulo `h` of `C_{G,g}(R)` to the algebraic de Rham complex `Ω•_{R/B}`. -/
@[expose] def IntegralModel.framedDerivedReductionHom
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    (derivedModH (𝓞 H)).obj (M.framedDerivedComplex t) ⟶ deRhamDerivedComplex (𝓞 H) R :=
  let q := PowerSeries.constantCoeff (R := 𝓞 H)
  let F := ModuleCat.extendScalars.{u, u, u} q
  letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} q).isLeftAdjoint
  letI : F.PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_isLeftAdjoint F
  let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} q
  T.comparison.app ((M.framedComplex t).extend ComplexShape.embeddingUpNat) ≫
    DerivedCategory.Q.map
      (HomologicalComplex.mapHomologicalComplexExtendIso F (M.framedComplex t)
        ComplexShape.embeddingUpNat).inv ≫
    DerivedCategory.Q.map
      (HomologicalComplex.extendMap (M.framedComplexReductionHom t) ComplexShape.embeddingUpNat)

section ConstantTermComparison

open scoped Pointwise TensorProduct
open CochainComplex.DerivedExtensionScalars HomologicalComplex

variable {B : Type u} [CommRing B]
local notation "q₀" => PowerSeries.constantCoeff (R := B)
local notation "h₀" => PowerSeries.X (R := B)
local notation "ext₀" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q₀) (ComplexShape.up ℤ)
local notation "res₀" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars q₀) (ComplexShape.up ℤ)
local notation "η₀" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q₀)

-- Identify the adjunction unit with the quotient by h, including on nonfree modules.
private theorem constantTerm_unit_exact (N : ModuleCat.{u} (PowerSeries B)) :
    Function.Exact (fun x : N ↦ h₀ • x) ((η₀).app N) ∧ Function.Surjective ((η₀).app N) := by
  let : Algebra (PowerSeries B) B := (q₀).toAlgebra
  let a : PowerSeries B →ₐ[PowerSeries B] B := Algebra.ofId (PowerSeries B) B
  have ha : Function.Surjective a := fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  have hker : RingHom.ker a = Ideal.span {h₀} := by
    ext x
    exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
  let e := Ideal.quotientKerAlgEquivOfSurjective ha
  let E := (e.toLinearEquiv.rTensor N).symm.trans
    (TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a))
  have hj (x : N) : E ((η₀).app N x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a)
      ((e.toLinearEquiv.symm.rTensor N) ((1 : B) ⊗ₜ[PowerSeries B] x)) = _
    rw [LinearEquiv.rTensor_tmul, show e.toLinearEquiv.symm (1 : B) = 1 from map_one e.symm,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hz : (η₀).app N x = 0 ↔ E ((η₀).app N x) = 0 :=
      ⟨fun h ↦ (congrArg E h).trans E.map_zero, fun h ↦ E.injective (h.trans E.map_zero.symm)⟩
    rw [hz, hj, Submodule.Quotient.mk_eq_zero, hker,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (E y)
    exact ⟨x, E.injective ((hj x).trans hx)⟩

private def constantTermUnit (K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ) :
    K ⟶ (res₀).obj ((ext₀).obj K) where
  f i := (η₀).app (K.X i)
  comm' i j _ := ((η₀).naturality (K.d i j)).symm

private theorem constantTerm_shortExact
    (K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    ∃ w : (h₀ • 𝟙 K) ≫ constantTermUnit K = 0,
      (ShortComplex.mk (h₀ • 𝟙 K) (constantTermUnit K) w).ShortExact := by
  have w : (h₀ • 𝟙 K) ≫ constantTermUnit K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((constantTerm_unit_exact (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hs⟩ := constantTerm_unit_exact (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs

-- Compare the multiplication triangles after restriction to the power series ring.
private theorem quasiIso_constantTerm
    {P K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ} (f : P ⟶ K) [QuasiIso f]
    (hP : ∀ i, IsSMulRegular (P.X i) h₀) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    QuasiIso ((ext₀).map f) := by
  obtain ⟨wP, sP⟩ := constantTerm_shortExact P hP
  obtain ⟨wK, sK⟩ := constantTerm_shortExact K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (res₀).map ((ext₀).map f)
      comm₁₂ := by
        change f ≫ (h₀ • 𝟙 K) = (h₀ • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η₀).naturality (f.f i)).symm }
  have hf : IsIso (DerivedCategory.Q.map f) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q₀)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hf hf)

-- Compare with a K-flat replacement with flat terms, as in the principal quotient case.
private theorem constantTerm_comparison_isIso
    (K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,0} q₀
  obtain ⟨P, f, hP, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) h₀ :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp PowerSeries.X_mul_injective)
  have hq := quasiIso_constantTerm f hreg hK
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral.{u,0,u} q₀).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) :=
    L.functor.map_isIso (DerivedCategory.Q.map f)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app K) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

private theorem framedComplex_X_regular
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (i : ℤ) :
    IsSMulRegular (((M.framedComplex t).extend ComplexShape.embeddingUpNat).X i)
      (PowerSeries.X (R := 𝓞 H)) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    apply (((M.framedComplex t).extendXIso ComplexShape.embeddingUpNat
      (i := n) rfl).toLinearEquiv.isSMulRegular_congr _).mpr
    change IsSMulRegular ((Fin n ↪o Fin d) → PowerSeries R) (PowerSeries.X (R := 𝓞 H))
    intro a b hab
    funext I
    have h : PowerSeries.map (algebraMap (𝓞 H) R) PowerSeries.X * a I =
        PowerSeries.map (algebraMap (𝓞 H) R) PowerSeries.X * b I := congrFun hab I
    rw [PowerSeries.map_X] at h
    exact PowerSeries.X_mul_cancel h
  · have := ModuleCat.isZero_iff_subsingleton.mp ((M.framedComplex t).isZero_extend_X
      ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
    exact Function.injective_of_subsingleton _

end ConstantTermComparison

/-- Paper: Complete III.4.1.2, p. 305. Because the terms of `C_{G,g}(R)` are `h`-torsion-free,
the canonical morphism `C_{G,g}(R) ⊗ᴸ_S B ⟶ Ω•_{R/B}` in `D(B)` is an isomorphism. -/
theorem IntegralModel.framedDerivedReductionHom_isIso
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsIso (M.framedDerivedReductionHom t) := by
  let e := ComplexShape.embeddingUpNat
  have h := constantTerm_comparison_isIso _ (framedComplex_X_regular M t)
  have hr := M.framedComplexReductionHom_isIso t
  let F := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))
  let κ := HomologicalComplex.mapHomologicalComplexExtendIso F (M.framedComplex t) e
  exact IsIso.comp_isIso' h (IsIso.comp_isIso' (DerivedCategory.Q.map_isIso κ.inv)
    (DerivedCategory.Q.map_isIso ((e.extendFunctor _).map (M.framedComplexReductionHom t))))

end DerivedReduction

/-! ### Theorem III.4.1.2.1 (`3lt:ind`), Remark III.4.1.2.2, and §III.4.1.2.4 -/

section CoordinateIndependence

universe u

variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

section FrameTermCompleteness

private theorem framedComplex_term_complete {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (i : ℤ) :
    IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)})
      (((M.framedComplex t).extend ComplexShape.embeddingUpNat).X i) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have h : IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)}) (PowerSeries R) := by
      rw [← IsAdicComplete.map_algebraMap_iff (S := PowerSeries R), Ideal.map_span,
        Set.image_singleton]
      have hX : algebraMap (PowerSeries (𝓞 H)) (PowerSeries R) PowerSeries.X =
          PowerSeries.X := PowerSeries.map_X _
      rw [hX]
      infer_instance
    have : IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)}) ((M.framedComplex t).X n) := by
      classical
      exact @IsAdicComplete.pi (PowerSeries (𝓞 H)) _ (Ideal.span {PowerSeries.X})
        (Fin n ↪o Fin d) (fun _ ↦ PowerSeries R) _ _ (by infer_instance) (fun _ ↦ h)
    exact IsAdicComplete.of_linearEquiv ((M.framedComplex t).extendXIso
      ComplexShape.embeddingUpNat (i := n) rfl).toLinearEquiv.symm
  · have := ModuleCat.isZero_iff_subsingleton.mp ((M.framedComplex t).isZero_extend_X
      ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
    infer_instance

end FrameTermCompleteness

section ArithmeticComparison

open FormalGroupDerivativeAux
open scoped Pointwise

section PrimeWeights

local notation "Pr" => {p : ℕ // p.Prime}
local notation "emb" => ComplexShape.embeddingUpNat
local notation "PS" => PowerSeries (𝓞 H)

private def weightFactor (p : Pr) (a : ℕ) : PowerSeries (𝓞 H) :=
  M.scalarQuotient ((p.val ^ a : ℕ) : 𝓞 F)

private theorem weightFactor_constant (p : Pr) (a : ℕ) :
    ∃ m : ℕ, m ≠ 0 ∧ (PowerSeries.X : PS) ∣ weightFactor M p a - m := by
  refine ⟨p.val ^ a, pow_ne_zero a p.property.ne_zero, PowerSeries.X_dvd_iff.mpr ?_⟩
  rw [map_sub, map_natCast, weightFactor, (M.scalarQuotient_spec _).2, map_natCast, sub_self]

private def slotScalar (j r : ℕ) : PowerSeries (𝓞 H) :=
  ((r-1).factorial : PS) * (PowerSeries.C (M.newtonCoeff j r) * (-1) ^ (r-1))

/-- Paper: Complete (III.4.1.2.3–4), pp. 305–306. In the slot of a
differential, a zero weight means coefficient exponent `-1` modulo `p^a`.
The falling factorial in that exponent is thus congruent to its value at
`-1`. This describes both composites with the zero-weight projection. -/
private def TaylorDivisible {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (p : Pr)
    (P : WeightTower (weightFactor M p) (primeComplex p ((M.framedComplex t).extend emb))) :
    Prop :=
  ∀ (a k : ℕ) (l : Fin k) (j r : ℕ),
    let e := (M.framedComplex t).extendXIso emb (i := k) rfl
    let C := primeFunctor (PS) p
    let u := (P.proj a).f (k : ℤ) ≫ C.map e.hom
    let v := C.map e.inv ≫ (P.proj a).f (k : ℤ)
    let W := C.map (slotTaylor M t k l j r)
    DivCong ((p.val : PS)^a) (((r-1).factorial : PS) • (u ≫ W)) (slotScalar M j r • u) ∧
    DivCong ((p.val : PS)^a) (((r-1).factorial : PS) • (W ≫ v)) (slotScalar M j r • v)

section FrameDirections

variable {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)

local notation "V" => ModuleCat.of (PS) (PowerSeries R)

private def frameDirection (i : Fin d) : (V) ⟶ (V) :=
  ModuleCat.ofHom ((M.exists_framedLinear t).choose i)

private def frameCoordinates (k : ℕ) :
    (M.framedComplex t).X k ≅ ModuleCat.of (PS) ((Fin k ↪o Fin d) → (V)) := Iso.refl _

private theorem frameCoordinates_diff (k : ℕ) (I : Fin (k+1) ↪o Fin d) :
    let K := M.framedComplex t
    let e := frameCoordinates M t
    K.d k (k+1) ≫ coord K e I =
      ∑ j : Fin (k+1), ((-1 : ℤ)^j.val) •
        (coord K e (j.succAboveOrderEmb.trans I) ≫ frameDirection M t (I j)) := by
  have hd : (M.framedComplex t).d k (k+1) = ModuleCat.ofHom (M.framedDifferential t k) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of _ ((Fin n ↪o Fin d) → PowerSeries R))
      (fun n ↦ ModuleCat.ofHom (M.framedDifferential t n)) k
  dsimp only
  rw [hd]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  simp only [ModuleCat.hom_smul]
  rfl

end FrameDirections

/-- Paper: Complete (III.4.1.2.3–5), pp. 305–306. For one frame and one
rational prime, split off the simultaneous weights divisible by `p^a` and
contract the next complement for the differential divided by `s_{p^a}`. -/
private theorem IntegralModel.formalGroupDerivative_weightTower
    {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (p : Pr)
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    ∃ P : WeightTower (weightFactor M p) (primeComplex p ((M.framedComplex t).extend emb)),
      TaylorDivisible M t p P := by
  obtain ⟨W,hw⟩ := framed_weights M t p hR
  let K := M.framedComplex t
  let e := frameCoordinates M t
  obtain ⟨C,hc⟩ := prime_coordinates p K e (frameDirection M t) (frameCoordinates_diff M t)
  obtain ⟨P,hp⟩ := C.tower W
  refine ⟨P,fun a k l j r ↦ ?_⟩
  exact projected_slot p K e W C hc a l (hp a k)
    (u := slotTaylor M t k l j r) (v := fun i ↦ directionTaylor M t i j r)
    (fun I ↦ slotTaylor_proj M t l j r I) (hw a j r)

/-- Paper: Complete (III.4.1.2.6), p. 306. Extend the rational gauge comparison
to a single prime completion. On the two projected terms its degreewise
matrix has integral coefficients below order `max (a+1) (p-1)`. The scalar
part of each directional gauge is common to both frames in equal degree.
This estimate involves no homotopy or compatibility of approximations. -/
private theorem IntegralModel.formalGroupDerivative_projectedGauge
    {d d' : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra (𝓞 H) R] [Algebra (𝓞 H) R']
    [Algebra.Smooth (𝓞 H) R] [Algebra.Smooth (𝓞 H) R']
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {f' : MvPolynomial (Fin d') (𝓞 H) →ₐ[𝓞 H] R'} (t' : FrameTaylor f')
    (α : let E := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))
      let Eℤ := E.mapHomologicalComplex (ComplexShape.up ℤ)
      Eℤ.obj ((M.framedComplex t).extend ComplexShape.embeddingUpNat) ⟶
        Eℤ.obj ((M.framedComplex t').extend ComplexShape.embeddingUpNat))
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R'))
    (p : Pr)
    (P : WeightTower (weightFactor M p) (primeComplex p ((M.framedComplex t).extend emb)))
    (T : WeightTower (weightFactor M p) (primeComplex p ((M.framedComplex t').extend emb)))
    (hc : ∀ i, ComparisonLattice (PowerSeries.X (R := 𝓞 H))
      (((M.framedComplex t').extend emb).X i))
    (hP : TaylorDivisible M t p P) (hT : TaylorDivisible M t' p T) :
    let K := (M.framedComplex t).extend emb
    let h := PowerSeries.X (R := 𝓞 H)
    PrimeEstimate h p P T (arithmeticToRational h K ≫ rationalComparison M t t' α hR hR') := by
  let K := (M.framedComplex t).extend emb
  let h : PS := PowerSeries.X
  apply primeEstimate_of_numerators p P T _ hc
  intro i a
  by_cases hi : 0 ≤ i
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact projected_numerator h
      ((M.framedComplex t).extendXIso emb (i := k) rfl).hom
      ((M.framedComplex t').extendXIso emb (i := k) rfl).inv
      (slotTaylor M t k) (slotTaylor M t' k) p a
      ((P.proj a).f k) ((T.proj a).f k) (slotScalar M)
      (fun l j r _ _ ↦ (hP a k l j r).1)
      (fun l j r _ _ ↦ (hT a k l j r).2)
      _ (rationalComparison_presentation M t t' α hR hR' k)
  · have hz : Limits.IsZero (K.X i) :=
      (M.framedComplex t).isZero_extend_X emb i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n))
    refine ⟨1,0,one_ne_zero,?_,?_⟩
    · rw [HasNumerator, SModEq.sub_mem]
      rw [hz.eq_of_src (_ - _) 0]
      exact Submodule.zero_mem _
    · rw [Nat.cast_one]
      exact ⟨_,(one_smul _ _).symm⟩

end PrimeWeights

/-- Paper: Complete (III.4.1.2.3–8), pp. 305–307.
At every finite parameter precision construct the cone map with the specified
rational component (the characteristic-zero gauge comparison). These cone maps
are compatible under the finite-level quotient transitions, and their reduction
at precision one is the given special-fibre map composed with the arithmetic
cocone unit. The integral recursion and overlap homotopy of the printed proof
give these finite-level maps. -/
private theorem IntegralModel.formalGroupDerivative_finiteIntegralComparison
    {d d' : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra (𝓞 H) R] [Algebra (𝓞 H) R']
    [Algebra.Smooth (𝓞 H) R] [Algebra.Smooth (𝓞 H) R']
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {f' : MvPolynomial (Fin d') (𝓞 H) →ₐ[𝓞 H] R'} (t' : FrameTaylor f')
    (α : let E := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))
      let Eℤ := E.mapHomologicalComplex (ComplexShape.up ℤ)
      Eℤ.obj ((M.framedComplex t).extend ComplexShape.embeddingUpNat) ⟶
        Eℤ.obj ((M.framedComplex t').extend ComplexShape.embeddingUpNat))
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R'))
    (hQ : let K := (M.framedComplex t).extend ComplexShape.embeddingUpNat
      let L := (M.framedComplex t').extend ComplexShape.embeddingUpNat
      let h := PowerSeries.X (R := 𝓞 H)
      let E := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))
      let Eℤ := E.mapHomologicalComplex (ComplexShape.up ℤ)
      Eℤ.map (arithmeticToRational h K ≫ rationalComparison M t t' α hR hR') =
        α ≫ Eℤ.map (arithmeticToRational h L)) :
    let K := (M.framedComplex t).extend ComplexShape.embeddingUpNat
    let L := (M.framedComplex t').extend ComplexShape.embeddingUpNat
    let h := PowerSeries.X (R := 𝓞 H)
    let I := Ideal.span {h}
    let E := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))
    let Eℤ := E.mapHomologicalComplex (ComplexShape.up ℤ)
    let W := arithmeticCocone h L
    let aQ := arithmeticToRational h K ≫ rationalComparison M t t' α hR hR'
    ∃ a : ∀ n : ℕ, K ⟶ powQuotientComplex I n W,
      (∀ m n (hmn : m ≤ n), a n ≫ powQuotientComplexTransition I hmn W = a m) ∧
      (∀ n, a n ≫ powQuotientComplexMap I n (arithmeticCoconeRationalProjection h L) =
        aQ ≫ powQuotientComplexUnit I n (arithmeticRational h L)) ∧
      (Eℤ.map (a 1) = α ≫ Eℤ.map (arithmeticCoconeUnit h L ≫ powQuotientComplexUnit I 1 W)) := by
  let K := (M.framedComplex t).extend ComplexShape.embeddingUpNat
  let L := (M.framedComplex t').extend ComplexShape.embeddingUpNat
  let h := PowerSeries.X (R := 𝓞 H)
  let q := PowerSeries.constantCoeff (R := 𝓞 H)
  have hs : Function.Surjective q := fun a ↦ ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩
  have hk : RingHom.ker q = Ideal.span {h} := by
    ext a
    exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
  have hc (i : ℤ) : ComparisonLattice h (L.X i) := by
    refine ⟨framedComplex_term_complete M t' i, framedComplex_X_regular M t' i, ?_⟩
    intro n m hm
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    apply framed_term_div M t' (m : PowerSeries (𝓞 H)) _ i n
    rw [map_natCast, map_natCast]
    exact hR' m hm
  apply finite_of_prime_estimates h q hs hk hc α
    (arithmeticToRational h K ≫ rationalComparison M t t' α hR hR') hQ
    (weightFactor M) (weightFactor_constant M)
  intro p
  obtain ⟨P,hP⟩ := M.formalGroupDerivative_weightTower t p hR
  obtain ⟨T,hT⟩ := M.formalGroupDerivative_weightTower t' p hR'
  exact ⟨P,T,M.formalGroupDerivative_projectedGauge t t' α hR hR' p P T hc hP hT⟩

private theorem coefficient_integer_regular
    {R : Type u} [CommRing R] [Algebra (𝓞 H) R] [Algebra.Smooth (𝓞 H) R]
    (n : ℕ) (hn : n ≠ 0) : IsSMulRegular R (n : R) := by
  have : Module.Flat (𝓞 H) R := inferInstance
  have hreg : IsSMulRegular R (n : 𝓞 H) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hn))
  intro x y he
  apply hreg
  change (n : 𝓞 H) • x = (n : 𝓞 H) • y
  rw [Algebra.smul_def, Algebra.smul_def, map_natCast]
  exact he

private theorem framed_quotient_integer_regular
    {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R] [Algebra.Smooth (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (i : ℤ) (n m : ℕ) (hm : m ≠ 0) :
    let W := ((M.framedComplex t).extend ComplexShape.embeddingUpNat).X i
    IsSMulRegular (W ⧸ ((Ideal.span {PowerSeries.X (R := 𝓞 H)}) ^ n • ⊤ :
      Submodule (PowerSeries (𝓞 H)) W)) (m : PowerSeries (𝓞 H)) := by
  dsimp only
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  apply framed_term_div M t (m : PowerSeries (𝓞 H)) _ i n
  rw [map_natCast, map_natCast]
  exact coefficient_integer_regular (H := H) (R := R) m hm

end ArithmeticComparison

section ArithmeticDescent

open FormalGroupDerivativeAux CochainComplex.DerivedExtensionScalars

/-- Paper: Complete Theorem III.4.1.2.1 (`3lt:ind`), p. 305 (individual lifting clause).
Let `R, R'` be smooth finitely presented `B`-algebras admitting frames `f, f'`. Every `B`-linear
cochain map `α : Ω•_{R/B} → Ω•_{R'/B}` lifts to a morphism `C_{G,g}(R) ⟶ C_{G,g'}(R')` in `D(S)`
whose derived reduction modulo `h` agrees with `α` under the canonical identifications with
ordinary de Rham complexes. -/
theorem IntegralModel.formalGroupDerivative_lift_cochainMap
    {d d' : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra (𝓞 H) R] [Algebra (𝓞 H) R']
    [Algebra.Smooth (𝓞 H) R] [Algebra.Smooth (𝓞 H) R']
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {f' : MvPolynomial (Fin d') (𝓞 H) →ₐ[𝓞 H] R'} (t' : FrameTaylor f')
    (α : KaehlerDifferential.deRhamComplex (𝓞 H) R ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) R') :
    ∃ φ : M.framedDerivedComplex t ⟶ M.framedDerivedComplex t',
      (derivedModH (𝓞 H)).map φ ≫ M.framedDerivedReductionHom t' =
        M.framedDerivedReductionHom t ≫
          DerivedCategory.Q.map (HomologicalComplex.extendMap α ComplexShape.embeddingUpNat) := by
  classical
  let K := (M.framedComplex t).extend ComplexShape.embeddingUpNat
  let L := (M.framedComplex t').extend ComplexShape.embeddingUpNat
  let q := PowerSeries.constantCoeff (R := 𝓞 H)
  let h := PowerSeries.X (R := 𝓞 H)
  let E := ModuleCat.extendScalars.{u,u,u} q
  let Eℤ := E.mapHomologicalComplex (ComplexShape.up ℤ)
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let : E.PreservesZeroMorphisms := CategoryTheory.Functor.preservesZeroMorphisms_of_isLeftAdjoint E
  let ι := ComplexShape.embeddingUpNat
  have hK := M.framedComplexReductionHom_isIso t
  have hL := M.framedComplexReductionHom_isIso t'
  let eK : Eℤ.obj K ≅ (KaehlerDifferential.deRhamComplex (𝓞 H) R).extend ι :=
    (HomologicalComplex.mapHomologicalComplexExtendIso E (M.framedComplex t) ι).symm ≪≫
      (ι.extendFunctor _).mapIso (asIso (M.framedComplexReductionHom t))
  let eL : Eℤ.obj L ≅ (KaehlerDifferential.deRhamComplex (𝓞 H) R').extend ι :=
    (HomologicalComplex.mapHomologicalComplexExtendIso E (M.framedComplex t') ι).symm ≪≫
      (ι.extendFunctor _).mapIso (asIso (M.framedComplexReductionHom t'))
  let α₀ := eK.hom ≫ HomologicalComplex.extendMap α ι ≫ eL.inv
  have hR (n : ℕ) (hn : n ≠ 0) : IsSMulRegular R (n : R) :=
    coefficient_integer_regular (H := H) n hn
  have hR' (n : ℕ) (hn : n ≠ 0) : IsSMulRegular R' (n : R') :=
    coefficient_integer_regular (H := H) n hn
  let aQ := rationalComparison M t t' α₀ hR hR'
  have hQ := rationalComparison_reduction M t t' α₀ hR hR'
  obtain ⟨a, ha, hAQ, hred⟩ :=
    M.formalGroupDerivative_finiteIntegralComparison t t' α₀ hR hR' hQ
  have hsur : Function.Surjective q := fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  have hker : RingHom.ker q = Ideal.span {h} := by
    ext x
    exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
  obtain ⟨φ, hφ, _⟩ := derived_arithmetic_glue_of_finite q h hsur hker
    (isLeftRegular_iff_isRegular.mp PowerSeries.X_mul_injective)
    (framedComplex_term_complete M t') (framedComplex_X_regular M t')
    (framed_quotient_integer_regular M t') α₀ a ha (arithmeticToRational h K ≫ aQ) hAQ hred
  refine ⟨φ, ?_⟩
  have heK : M.framedDerivedReductionHom t = D.comparison.app K ≫ DerivedCategory.Q.map eK.hom := by
    have he : eK.hom =
        (HomologicalComplex.mapHomologicalComplexExtendIso E (M.framedComplex t) ι).inv ≫
          HomologicalComplex.extendMap (M.framedComplexReductionHom t) ι := rfl
    rw [he, DerivedCategory.Q.map_comp]
    rfl
  have heL : M.framedDerivedReductionHom t' = D.comparison.app L ≫ DerivedCategory.Q.map eL.hom := by
    have he : eL.hom =
        (HomologicalComplex.mapHomologicalComplexExtendIso E (M.framedComplex t') ι).inv ≫
          HomologicalComplex.extendMap (M.framedComplexReductionHom t') ι := rfl
    rw [he, DerivedCategory.Q.map_comp]
    rfl
  rw [heK, heL]
  change D.functor.map φ ≫ (D.comparison.app L ≫ DerivedCategory.Q.map eL.hom) =
    (D.comparison.app K ≫ DerivedCategory.Q.map eK.hom) ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap α ι)
  erw [← Category.assoc, hφ, Category.assoc, ← DerivedCategory.Q.map_comp]
  have hred : α₀ ≫ eL.hom = eK.hom ≫ HomologicalComplex.extendMap α ι := by
    simp only [α₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [hred, DerivedCategory.Q.map_comp, Category.assoc]
  rfl

end ArithmeticDescent

section FrameCompleteness

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {B : Type u} [CommRing B]

private theorem framedComplex_derivedComplete {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsDerivedCompleteAt (M.framedDerivedComplex t) (PowerSeries.X (R := 𝓞 H)) := by
  let S := PowerSeries (𝓞 H)
  let I : Ideal S := Ideal.span {PowerSeries.X}
  let K := (M.framedComplex t).extend ComplexShape.embeddingUpNat
  let P : ObjectProperty (ModuleCat.{u} S) := fun N ↦ IsDerivedCompleteModule I N
  have hSerre := AdicWeakSerre.derivedCompleteModules_isWeakSerreClass_and_homology_iff.{u,u} S I
  let : P.IsWeakSerreClass := hSerre.1
  have hterms (i : ℤ) : P (K.X i) :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective S I (K.X i)).1
      (framedComplex_term_complete M t i)
  suffices h : IsDerivedComplete I (DerivedCategory.Q.obj K) from
    h _ (Ideal.subset_span (Set.mem_singleton _))
  apply (hSerre.2 _).mp
  intro i
  apply P.prop_of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).app K).symm
  exact P.prop_of_isColimit_cokernelCofork (K.homologyIsCokernel _ i rfl) (hterms _)
    (P.prop_of_isLimit_kernelFork (K.cyclesIsKernel i _ rfl) (hterms i) (hterms _))

-- A zero derived fibre makes multiplication by h invertible on a flat resolution.
private theorem param_isIso_of_zero_fibre (Z : DerivedCategory (ModuleCat.{u} (PowerSeries B)))
    (hz : IsZero ((derivedModH B).obj Z)) : IsIso (PowerSeries.X (R := B) • 𝟙 Z) := by
  let q := PowerSeries.constantCoeff (R := B)
  let h := PowerSeries.X (R := B)
  let D := totalDerivedExtensionScalars.{u,u,0} q
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage Z)
  let e : DerivedCategory.Q.obj P ≅ Z :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Z
  have hreg (i : ℤ) : IsSMulRegular (P.X i) h :=
    let := hf i
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp PowerSeries.X_mul_injective)
  obtain ⟨w, hs⟩ := constantTerm_shortExact P hreg
  have hi := D.comparison_isIso_of_kFlat P hP
  let E := (ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let U := ModuleCat.restrictScalars.{u} q
  have hEP : IsZero (DerivedCategory.Q.obj (E.obj P)) :=
    hz.of_iso (D.functor.mapIso e.symm ≪≫ asIso (D.comparison.app P)).symm
  have hC : IsZero (DerivedCategory.Q.obj ((U.mapHomologicalComplex _).obj (E.obj P))) :=
    (U.mapDerivedCategory.map_isZero hEP).of_iso (U.mapDerivedCategoryFactors.app _).symm
  have hmul : IsIso (DerivedCategory.Q.map (h • 𝟙 P)) :=
    ((DerivedCategory.triangleOfSES hs).isZero₃_iff_isIso₁
      (DerivedCategory.triangleOfSES_distinguished hs)).mp hC
  rw [Functor.map_smul, DerivedCategory.Q.map_id] at hmul
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp]
  exact IsIso.comp_isIso' hmul e.isIso_hom

private theorem isIso_of_complete_fibre
    {K L : DerivedCategory (ModuleCat.{u} (PowerSeries B))} (φ : K ⟶ L)
    (hk : IsDerivedCompleteAt K (PowerSeries.X (R := B)))
    (hl : IsDerivedCompleteAt L (PowerSeries.X (R := B)))
    (hφ : IsIso ((derivedModH B).map φ)) : IsIso φ := by
  obtain ⟨Z, a, b, ht⟩ := distinguished_cocone_triangle φ
  let T := Triangle.mk φ a b
  let D := totalDerivedExtensionScalars.{u,u,0} (PowerSeries.constantCoeff (R := B))
  let h := PowerSeries.X (R := B)
  have hz : IsZero (D.functor.obj Z) :=
    (D.functor.mapTriangle.obj T).isZero₃_of_isIso₁ (D.functor.map_distinguished T ht) hφ
  have hc : IsDerivedCompleteAt Z h :=
    isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang T ht))
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hk)
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hl)
  have : IsIso (h • 𝟙 Z) := param_isIso_of_zero_fibre Z hz
  have hbij : Function.Bijective (fun g : Z ⟶ Z ↦ (h • 𝟙 Z) ≫ g) :=
    ⟨fun _ _ e ↦ (cancel_epi _).mp e,
      fun g ↦ ⟨inv (h • 𝟙 Z) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  apply (T.isZero₃_iff_isIso₁ ht).mp
  exact (IsZero.iff_id_eq_zero Z).mpr
    (DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc hbij (𝟙 _))

end FrameCompleteness

/-- Paper: Complete Theorem III.4.1.2.1 (`3lt:ind`), p. 305 (independence-of-coordinates clause).
For two frames `f, f'` of the same smooth finitely presented `B`-algebra `R`, there exists an
isomorphism `C_{G,g}(R) ≅ C_{G,g'}(R)` in `D(S)` inducing the identity on `Ω•_{R/B}` modulo `h`. -/
theorem IntegralModel.formalGroupDerivative_frame_independence
    {d d' : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R] [Algebra.Smooth (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {f' : MvPolynomial (Fin d') (𝓞 H) →ₐ[𝓞 H] R} (t' : FrameTaylor f') :
    ∃ φ : M.framedDerivedComplex t ≅ M.framedDerivedComplex t',
      (derivedModH (𝓞 H)).map φ.hom ≫ M.framedDerivedReductionHom t' =
        M.framedDerivedReductionHom t := by
  obtain ⟨φ, hφ⟩ := M.formalGroupDerivative_lift_cochainMap t t' (𝟙 _)
  erw [HomologicalComplex.extendMap_id, DerivedCategory.Q.map_id, Category.comp_id] at hφ
  have hr := M.framedDerivedReductionHom_isIso t'
  have hs := M.framedDerivedReductionHom_isIso t
  have hm : IsIso ((derivedModH (𝓞 H)).map φ) := IsIso.of_isIso_fac_right hφ
  have := isIso_of_complete_fibre φ (framedComplex_derivedComplete M t)
    (framedComplex_derivedComplete M t') hm
  exact ⟨asIso φ, hφ⟩

/-- Paper: Complete Remark III.4.1.2.2, p. 307. The `S`-linear endomorphism of `B[x]⟦h⟧`
multiplying the `x^n` coefficient by `1 + h` and fixing all other monomials `x^m` (`m ≠ n`). -/
@[expose] def monomialScaleEnd (B : Type u) [CommRing B] (n : ℕ) :
    PowerSeries (MvPolynomial (Fin 1) B) →ₗ[PowerSeries B]
      PowerSeries (MvPolynomial (Fin 1) B) :=
  let proj : MvPolynomial (Fin 1) B →ₗ[B] MvPolynomial (Fin 1) B :=
    { toFun := fun p ↦ MvPolynomial.monomial (Finsupp.single 0 n) (p.coeff (Finsupp.single 0 n))
      map_add' := fun p q ↦ by
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      map_smul' := fun b p ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul, MvPolynomial.C_mul_monomial] }
  let liftProj :
      PowerSeries (MvPolynomial (Fin 1) B) →ₗ[PowerSeries B]
        PowerSeries (MvPolynomial (Fin 1) B) :=
    { toFun := fun a ↦ PowerSeries.mk fun k ↦ proj (PowerSeries.coeff k a)
      map_add' := fun a b ↦ PowerSeries.ext fun k ↦ by
        simp only [PowerSeries.coeff_mk, map_add]
      map_smul' := fun s a ↦ PowerSeries.ext fun k ↦ by
        simp only [PowerSeries.coeff_mk, RingHom.id_apply]
        change proj (PowerSeries.coeff k
            (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s * a)) =
          PowerSeries.coeff k
            (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s *
              PowerSeries.mk fun m ↦ proj (PowerSeries.coeff m a))
        simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
          map_sum, ← Algebra.smul_def, map_smul] }
  LinearMap.id + (PowerSeries.X : PowerSeries B) • liftProj

/-- Paper: Complete Remark III.4.1.2.2, p. 307. Degree-`k` component of the block-scaling
endomorphism on `C_{G,g}(B[x])` multiplying `x^p` (in degree `0`) and `x^{p-1} dx` (in degree `1`)
by `1 + h` and fixing all other monomials. -/
@[expose] def lineBlockScaleDeg (B : Type u) [CommRing B] (p k : ℕ) :
    ((Fin k ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) B)) →ₗ[PowerSeries B]
      ((Fin k ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) B)) :=
  match k with
  | 0 => LinearMap.pi fun I ↦ (monomialScaleEnd B p).comp (LinearMap.proj I)
  | 1 => LinearMap.pi fun I ↦ (monomialScaleEnd B (p - 1)).comp (LinearMap.proj I)
  | _ + 2 => LinearMap.id

section LineProjection

private def lineCoeffProjection (B : Type u) [CommRing B] (n : ℕ) :
    MvPolynomial (Fin 1) B →ₗ[B] MvPolynomial (Fin 1) B where
  toFun a := MvPolynomial.monomial (Finsupp.single 0 n) (a.coeff (Finsupp.single 0 n))
  map_add' a b := by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  map_smul' b a := by
    simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul, MvPolynomial.C_mul_monomial]

private def lineSeriesProjection (B : Type u) [CommRing B] (n : ℕ) :
    PowerSeries (MvPolynomial (Fin 1) B) →ₗ[PowerSeries B] PowerSeries (MvPolynomial (Fin 1) B) where
  toFun a := PowerSeries.mk fun k ↦ lineCoeffProjection B n (PowerSeries.coeff k a)
  map_add' a b := PowerSeries.ext fun k ↦ by simp only [PowerSeries.coeff_mk, map_add]
  map_smul' s a := PowerSeries.ext fun k ↦ by
    simp only [PowerSeries.coeff_mk, RingHom.id_apply]
    change lineCoeffProjection B n (PowerSeries.coeff k
        (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s * a)) =
      PowerSeries.coeff k (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s *
        PowerSeries.mk fun m ↦ lineCoeffProjection B n (PowerSeries.coeff m a))
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      map_sum, ← Algebra.smul_def, map_smul]

private theorem lineSeriesProjection_coeff (B : Type u) [CommRing B] (n k : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    PowerSeries.coeff k (lineSeriesProjection B n a) =
      lineCoeffProjection B n (PowerSeries.coeff k a) := by
  simp only [lineSeriesProjection, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]

private theorem monomialScaleEnd_apply_eq (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    monomialScaleEnd B n a = a + (PowerSeries.X : PowerSeries B) • lineSeriesProjection B n a := rfl

private theorem lineCoeffProjection_X_pow (B : Type u) [CommRing B] (n m : ℕ) :
    lineCoeffProjection B n ((MvPolynomial.X 0 : MvPolynomial (Fin 1) B) ^ m) =
      if m = n then (MvPolynomial.X 0) ^ m else 0 := by
  simp only [lineCoeffProjection, LinearMap.coe_mk, AddHom.coe_mk,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, Finsupp.unique_single_eq_iff]
  split_ifs with h
  · subst m
    rfl
  · rw [map_zero]

private def lineTaylorWeight
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j : ℕ) :
    Module.End (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)) :=
  ∑ r ∈ Finset.Icc 1 (j + 1),
    (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)) (M.newtonCoeff j r) *
      MvPolynomial.X 0 ^ (r - 1)) •
      (((PowerSeries.coeff r).restrictScalars (𝓞 H)).comp (t.lift 0).toLinearMap)

private theorem line_direction_coeff
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (k : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) :
    PowerSeries.coeff k (M.framedDirection t 0 a) =
      ∑ j ∈ Finset.range (k + 1), lineTaylorWeight M t j (PowerSeries.coeff (k-j) a) := by
  simp only [IntegralModel.framedDirection, PowerSeries.coeff_mk, lineTaylorWeight,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, AlgHom.id_apply, smul_eq_mul]

private theorem lineTaylorWeight_X_pow
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j m : ℕ) :
    lineTaylorWeight M t j (MvPolynomial.X 0 ^ (m + 1)) =
      PowerSeries.coeff j (M.scalarQuotient (m + 1 : ℕ)) •
        (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) (𝓞 H)) := by
  have h := congrArg (PowerSeries.coeff j) ((M.framedDirection_spec t 0).2 m)
  simp only [AlgHom.id_apply] at h
  rw [line_direction_coeff, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, Finset.sum_eq_single j] at h
  · simpa only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      Algebra.smul_def] using h
  · intro l hl hlj
    have hs : j-l ≠ 0 := by rw [Finset.mem_range] at hl; omega
    simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero]
  · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]

private theorem lineTaylorWeight_one
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j : ℕ) :
    lineTaylorWeight M t j 1 = 0 := by
  simp only [lineTaylorWeight, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_one]
  apply Finset.sum_eq_zero
  intro r hr
  have hr0 : r ≠ 0 := by
    have := (Finset.mem_Icc.mp hr).1
    omega
  simp only [PowerSeries.coeff_one, ite_eq_right hr0, smul_zero]

private theorem lineTaylorWeight_projection
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j p : ℕ) (hp : 1 ≤ p)
    (a : MvPolynomial (Fin 1) (𝓞 H)) :
    lineCoeffProjection (𝓞 H) (p - 1) (lineTaylorWeight M t j a) =
      lineTaylorWeight M t j (lineCoeffProjection (𝓞 H) p a) := by
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial s b =>
    rw [Finsupp.unique_single s]
    have hmul : MvPolynomial.monomial (Finsupp.single (0 : Fin 1) (s 0)) b =
        b • (MvPolynomial.X 0 ^ s 0 : MvPolynomial (Fin 1) (𝓞 H)) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial]
    rw [show (default : Fin 1) = 0 from rfl, hmul]
    simp only [map_smul]
    congr 1
    cases hm : s 0 with
    | zero =>
      rw [lineCoeffProjection_X_pow, ite_eq_right (by omega : 0 ≠ p), pow_zero,
        lineTaylorWeight_one, map_zero, map_zero]
    | succ m =>
      simp only [lineTaylorWeight_X_pow, map_smul, lineCoeffProjection_X_pow]
      by_cases h : m + 1 = p
      · rw [ite_eq_left h, ite_eq_left (by omega : m = p - 1), lineTaylorWeight_X_pow]
      · simp only [h, ite_eq_right (by omega : m ≠ p - 1), ite_false, smul_zero, map_zero]

private theorem line_framedDirection_seriesProjection
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (p : ℕ) (hp : 1 ≤ p)
    (a : PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) :
    lineSeriesProjection (𝓞 H) (p - 1) (M.framedDirection t 0 a) =
      M.framedDirection t 0 (lineSeriesProjection (𝓞 H) p a) := by
  apply PowerSeries.ext
  intro k
  simp only [lineSeriesProjection_coeff, line_direction_coeff, map_sum,
    lineTaylorWeight_projection M t _ p hp]

private theorem line_d_zero_apply
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (y : (Fin 0 ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) (I : Fin 1 ↪o Fin 1) :
    ((M.framedComplex t).d 0 1 y) I =
      M.framedDirection t 0 (y ((0 : Fin 1).succAboveOrderEmb.trans I)) := by
  have hd : (M.framedComplex t).d 0 1 = ModuleCat.ofHom (M.framedDifferential t 0) := rfl
  let D := (M.exists_framedLinear t).choose
  have hI : I 0 = 0 := Subsingleton.elim _ _
  rw [hd]
  change (∑ j : Fin 1, ((-1 : ℤ) ^ j.val) •
      ((D (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))) y = _
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, LinearMap.comp_apply, LinearMap.proj_apply, one_zsmul, hI]
  exact (M.exists_framedLinear t).choose_spec 0 _

private theorem monomialScaleEnd_comm_direction
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (p : ℕ) (hp : 1 ≤ p)
    (a : PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) :
    monomialScaleEnd (𝓞 H) (p - 1) (M.framedDirection t 0 a) =
      M.framedDirection t 0 (monomialScaleEnd (𝓞 H) p a) := by
  rw [monomialScaleEnd_apply_eq, monomialScaleEnd_apply_eq,
    line_framedDirection_seriesProjection M t p hp]
  simp only [← (M.exists_framedLinear t).choose_spec, map_add, map_smul]

end LineProjection

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For `p ≥ 1`, scaling `x^p` in degree `0` and
`x^{p-1} dx` in degree `1` by `1 + h` commutes with the formal-group derivative differential on
the polynomial line `B[x]`. -/
theorem IntegralModel.lineBlockScale_comm
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    (M.framedComplex t).d k (k + 1) ≫ ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p (k + 1)) =
      ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p k) ≫ (M.framedComplex t).d k (k + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext I
  cases k with
  | succ k =>
    have h := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at h
    omega
  | zero =>
    exact (congrArg (monomialScaleEnd (𝓞 H) (p - 1)) (line_d_zero_apply M t a I)).trans
      ((monomialScaleEnd_comm_direction M t p hp (a ((0 : Fin 1).succAboveOrderEmb.trans I))).trans
        (line_d_zero_apply M t (lineBlockScaleDeg (𝓞 H) p 0 a) I).symm)

/-- Paper: Complete Remark III.4.1.2.2, p. 307. The explicit self-comparison cochain map on the
polynomial line `C_{G,g}(B[x])` multiplying the block `x^p ↦ s_p x^{p-1} dx` by `1 + h` and
fixing all other blocks. -/
@[expose] def IntegralModel.lineBlockScale
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) :
    M.framedComplex t ⟶ M.framedComplex t :=
  CochainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p k))
    (fun k ↦ M.lineBlockScale_comm t p hp k)

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For `p ≥ 1`, the block-scaling map fixes every
constant power series `s ∈ S = B⟦h⟧` in degree `0`. -/
theorem IntegralModel.lineBlockScale_fixes_constants
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) (s : PowerSeries (𝓞 H)) (I : Fin 0 ↪o Fin 1) :
    ((M.lineBlockScale t p hp).f 0).hom
        (fun _ ↦ PowerSeries.map (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))) s) I =
      PowerSeries.map (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))) s := by
  let a := PowerSeries.map (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))) s
  change monomialScaleEnd (𝓞 H) p a = a
  have hp0 : Finsupp.single (0 : Fin 1) p ≠ 0 := by
    intro h
    have := Finsupp.single_eq_zero.mp h
    omega
  have hz : lineSeriesProjection (𝓞 H) p a = 0 := by
    apply PowerSeries.ext
    intro k
    rw [lineSeriesProjection_coeff, PowerSeries.coeff_map]
    simp only [lineCoeffProjection, LinearMap.coe_mk, AddHom.coe_mk,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hp0), map_zero]
  rw [monomialScaleEnd_apply_eq, hz, smul_zero, add_zero]

section LineScalingInverse

private theorem lineSeriesProjection_idempotent (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    lineSeriesProjection B n (lineSeriesProjection B n a) = lineSeriesProjection B n a := by
  apply PowerSeries.ext
  intro k
  simp only [lineSeriesProjection_coeff, lineCoeffProjection, LinearMap.coe_mk,
    AddHom.coe_mk, MvPolynomial.coeff_monomial, ite_true]

private theorem monomialScaleEnd_bijective (B : Type u) [CommRing B] (n : ℕ) :
    Function.Bijective (monomialScaleEnd B n) := by
  let X := PowerSeries.X (R := B)
  let P := lineSeriesProjection B n
  obtain ⟨u, hu⟩ : IsUnit (1 + X) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simpa only [X, map_add, map_one, PowerSeries.constantCoeff_X, add_zero] using
      (isUnit_one : IsUnit (1 : B))
  have huinv : (↑u : PowerSeries B) * ↑u⁻¹ = 1 := u.mul_inv
  have hinvu : (↑u⁻¹ : PowerSeries B) * ↑u = 1 := u.inv_mul
  have hPP (a) : P (P a) = P a := lineSeriesProjection_idempotent B n a
  have hproj (a) : P (monomialScaleEnd B n a) = (u : PowerSeries B) • P a := by
    rw [monomialScaleEnd_apply_eq, map_add]
    change P a + P (X • P a) = _
    rw [map_smul, hPP, hu, add_smul, one_smul]
  refine ⟨(injective_iff_map_eq_zero (monomialScaleEnd B n)).2 ?_, ?_⟩
  · intro a ha
    have hPa := hproj a
    rw [ha, map_zero] at hPa
    have hz := congrArg (fun b : PowerSeries (MvPolynomial (Fin 1) B) ↦
      (↑u⁻¹ : PowerSeries B) • b) hPa.symm
    rw [smul_smul, hinvu, one_smul, smul_zero] at hz
    rw [monomialScaleEnd_apply_eq] at ha
    change a + X • P a = 0 at ha
    simpa only [hz, smul_zero, add_zero] using ha
  · intro b
    let a := b - (X * ↑u⁻¹) • P b
    have hsc : 1 - X * ↑u⁻¹ = (↑u⁻¹ : PowerSeries B) := by
      rw [hu] at huinv
      linear_combination -huinv
    have ha : P a = (↑u⁻¹ : PowerSeries B) • P b := by
      dsimp only [a]
      rw [map_sub, map_smul, hPP]
      calc
        _ = (1 - X * ↑u⁻¹) • P b := by rw [sub_smul, one_smul]
        _ = _ := by rw [hsc]
    refine ⟨a, ?_⟩
    rw [monomialScaleEnd_apply_eq]
    change a + X • P a = b
    rw [ha, smul_smul]
    exact sub_add_cancel _ _

end LineScalingInverse

/-- Paper: Complete Remark III.4.1.2.2, p. 307. Because `1 + h ∈ Sˣ`, the block-scaling map
`M.lineBlockScale t p hp` is an automorphism of `C_{G,g}(B[x])`. -/
theorem IntegralModel.lineBlockScale_isIso
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) :
    IsIso (M.lineBlockScale t p hp) := by
  let (k : ℕ) : IsIso ((M.lineBlockScale t p hp).f k) := by
    change IsIso (ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p k))
    rw [ConcreteCategory.isIso_iff_bijective]
    cases k with
    | zero => exact Function.Bijective.piMap (fun _ ↦ monomialScaleEnd_bijective (𝓞 H) p)
    | succ k =>
      cases k with
      | zero => exact Function.Bijective.piMap (fun _ ↦ monomialScaleEnd_bijective (𝓞 H) (p-1))
      | succ k => exact Function.bijective_id
  exact HomologicalComplex.Hom.isIso_of_components _

section MonomialScaleReduction

private theorem monomialScaleEnd_constantCoeff (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    PowerSeries.constantCoeff (monomialScaleEnd B n a) = PowerSeries.constantCoeff a := by
  rw [monomialScaleEnd_apply_eq]
  change PowerSeries.constantCoeff (a +
    PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) PowerSeries.X *
      lineSeriesProjection B n a) = _
  rw [PowerSeries.map_X, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]

private theorem lineBlockScale_reduction_degree (p k : ℕ) :
    let B := 𝓞 H
    let f := AlgHom.id B (MvPolynomial (Fin 1) B)
    let q := PowerSeries.constantCoeff (R := B)
    (ModuleCat.extendScalars q).map (ModuleCat.ofHom (lineBlockScaleDeg B p k)) ≫
      framedDegreeReductionMap f k = framedDegreeReductionMap f k := by
  let B := 𝓞 H
  let f := AlgHom.id B (MvPolynomial (Fin 1) B)
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (PowerSeries.constantCoeff (R := B))
  let a := ModuleCat.ofHom (lineBlockScaleDeg B p k)
  let e := framedDegreeToRestrictedDeRham f k
  have hcoef (z : (Fin k ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) B)) (I : Fin k ↪o Fin 1) :
      PowerSeries.constantCoeff (lineBlockScaleDeg B p k z I) =
        PowerSeries.constantCoeff (z I) := by
    match k with
    | 0 => exact monomialScaleEnd_constantCoeff B p (z I)
    | 1 => exact monomialScaleEnd_constantCoeff B (p - 1) (z I)
    | _ + 2 => rfl
  have he : a ≫ e = e := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (∑ I, PowerSeries.constantCoeff (lineBlockScaleDeg B p k z I) •
        exteriorPower.ιMulti _ k (fun j ↦ KaehlerDifferential.D B _ (f (MvPolynomial.X (I j))))) =
      ∑ I, PowerSeries.constantCoeff (z I) •
        exteriorPower.ιMulti _ k (fun j ↦ KaehlerDifferential.D B _ (f (MvPolynomial.X (I j))))
    simp only [hcoef]
  exact (adj.homEquiv_naturality_left_symm a e).symm.trans (congrArg (adj.homEquiv _ _).symm he)

end MonomialScaleReduction

/-- Paper: Complete Remark III.4.1.2.2, p. 307. Modulo `h`, the block-scaling automorphism reduces
to the identity on `Ω•_{B[x]/B}`. -/
theorem IntegralModel.lineBlockScale_modH_eq_id
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) :
    (derivedModH (𝓞 H)).map
        (DerivedCategory.Q.map
          (HomologicalComplex.extendMap (M.lineBlockScale t p hp) ComplexShape.embeddingUpNat)) ≫
      M.framedDerivedReductionHom t =
      M.framedDerivedReductionHom t := by
  let B := 𝓞 H
  let q := PowerSeries.constantCoeff (R := B)
  let F := ModuleCat.extendScalars.{u, u, u} q
  let a := M.lineBlockScale t p hp
  let K := M.framedComplex t
  let red := M.framedComplexReductionHom t
  have hext : (F.mapHomologicalComplex (ComplexShape.up ℕ)).map a ≫ red = red := by
    ext k : 1
    exact lineBlockScale_reduction_degree (H := H) p k
  let e := ComplexShape.embeddingUpNat
  let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} q
  have hnat := T.comparison.naturality (HomologicalComplex.extendMap a e)
  change T.functor.map (DerivedCategory.Q.map (HomologicalComplex.extendMap a e)) ≫
      T.comparison.app (K.extend e) =
    T.comparison.app (K.extend e) ≫ DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (HomologicalComplex.extendMap a e)) at hnat
  let κ := HomologicalComplex.mapHomologicalComplexExtendIso F K e
  let comparison := T.comparison.app (K.extend e)
  change T.functor.map (DerivedCategory.Q.map (HomologicalComplex.extendMap a e)) ≫
      (comparison ≫ DerivedCategory.Q.map κ.inv ≫
        DerivedCategory.Q.map (HomologicalComplex.extendMap red e)) =
    comparison ≫ DerivedCategory.Q.map κ.inv ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap red e)
  rw [← Category.assoc]
  change (_ ≫ T.comparison.app (K.extend e)) ≫ _ = _
  rw [hnat]
  erw [Category.assoc, ← Functor.map_comp_assoc]
  dsimp only [κ]
  erw [HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality,
    Functor.map_comp, Category.assoc, ← Functor.map_comp]
  change _ ≫ _ ≫ DerivedCategory.Q.map
    ((e.extendFunctor _).map ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a) ≫
      (e.extendFunctor _).map red) = _
  rw [← Functor.map_comp (e.extendFunctor _), hext]
  rfl

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For every rational prime `p`, `h ∉ (s_p)` in
`S = B⟦h⟧`, so multiplication by `1 + h` acts nontrivially on the direct summand
`S / (s_p) ⊂ H^1(C_{G,g}(B[x]))`. -/
theorem IntegralModel.X_not_mem_span_intQuotient_prime
    (p : ℕ) (hp : Nat.Prime p) :
    PowerSeries.X ∉ Ideal.span ({M.intQuotient (p : ℤ)} : Set (PowerSeries (𝓞 H))) := by
  intro h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
  have h0 := congrArg (PowerSeries.constantCoeff (R := 𝓞 H)) hb
  rw [PowerSeries.constantCoeff_X, map_mul, M.intQuotient_constantCoeff, Int.cast_natCast] at h0
  have hb0 : PowerSeries.constantCoeff b = 0 :=
    (mul_eq_zero.mp h0.symm).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  have h1 := congrArg (PowerSeries.coeff 1) hb
  rw [PowerSeries.coeff_one_X, PowerSeries.coeff_one_mul, hb0, mul_zero, zero_add,
    M.intQuotient_constantCoeff, Int.cast_natCast] at h1
  have hu : IsUnit (p : 𝓞 H) := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1.symm)
  have hn := hu.map (Algebra.norm ℤ)
  rw [Algebra.norm_natCast] at hn
  have hn0 : Module.finrank ℤ (𝓞 H) ≠ 0 := Module.finrank_pos.ne'
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((isUnit_pow_iff hn0).mp hn)

section LineHomology

private theorem lineSeriesProjection_exists_smul (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    ∃ b : PowerSeries B, lineSeriesProjection B n a = b • PowerSeries.C (MvPolynomial.X 0 ^ n) := by
  refine ⟨PowerSeries.mk fun k ↦ (PowerSeries.coeff k a).coeff (Finsupp.single 0 n), ?_⟩
  apply PowerSeries.ext
  intro k
  change PowerSeries.coeff k (lineSeriesProjection B n a) =
    PowerSeries.coeff k (PowerSeries.map _ (PowerSeries.mk _) * PowerSeries.C _)
  rw [lineSeriesProjection_coeff, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
    PowerSeries.coeff_mk, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial]
  rfl

private theorem lineSeriesProjection_C_X_pow (B : Type u) [CommRing B] (n : ℕ) :
    lineSeriesProjection B n (PowerSeries.C ((MvPolynomial.X 0 : MvPolynomial (Fin 1) B) ^ n)) =
      PowerSeries.C (MvPolynomial.X 0 ^ n) := by
  apply PowerSeries.ext
  intro k
  rw [lineSeriesProjection_coeff, PowerSeries.coeff_C]
  split_ifs <;> simp only [lineCoeffProjection_X_pow, ite_true, map_zero]

private theorem homologyMap_eq_one_of_Q_extendMap {S : Type u} [CommRing S]
    {K : CochainComplex (ModuleCat.{u} S) ℕ} {a : K ⟶ K}
    (h : DerivedCategory.Q.map (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat) =
      𝟙 (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) :
    HomologicalComplex.homologyMap a 1 = 𝟙 _ := by
  let e := ComplexShape.embeddingUpNat
  let n : ℤ := 1
  let K' := K.extend e
  let F := DerivedCategory.homologyFunctor (ModuleCat.{u} S) n
  have hF := F.congr_map h
  rw [F.map_id] at hF
  have hZ : HomologicalComplex.homologyMap (HomologicalComplex.extendMap a e) n = 𝟙 _ := by
    apply (cancel_epi ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) n).hom.app K')).mp
    rw [← DerivedCategory.homologyFunctorFactors_hom_naturality, hF, Category.id_comp]
    exact (Category.comp_id ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) n).hom.app K')).symm
  apply (cancel_epi (K.extendHomologyIso e (j := 1) (j' := n) rfl).hom).mp
  rw [← HomologicalComplex.extendHomologyIso_hom_naturality, hZ, Category.id_comp, Category.comp_id]

private theorem lineBlockScale_difference_is_boundary
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (p : ℕ) (hp : 1 ≤ p)
    (hh : HomologicalComplex.homologyMap (M.lineBlockScale t p hp) 1 = 𝟙 _)
    (z : (M.framedComplex t).X 1) :
    ∃ y : (M.framedComplex t).X 0,
      (M.framedComplex t).d 0 1 y = (M.lineBlockScale t p hp).f 1 z - z := by
  let K := M.framedComplex t
  let a := M.lineBlockScale t p hp
  have hzero : K.d 1 2 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    have h := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at h
    omega
  let : IsIso (K.homologyι 1) := K.isIso_homologyι 1 2 (by simp) hzero
  have ho : HomologicalComplex.opcyclesMap a 1 = 𝟙 _ := by
    apply (cancel_epi (K.homologyι 1)).mp
    rw [← HomologicalComplex.homologyι_naturality, hh, Category.id_comp, Category.comp_id]
  have hc : a.f 1 ≫ K.pOpcycles 1 = K.pOpcycles 1 := by
    rw [← HomologicalComplex.p_opcyclesMap, ho, Category.comp_id]
  let i := (K.opcyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
  have hi : K.pOpcycles 1 ≫ i = (K.sc' 0 1 2).pOpcycles :=
    K.pOpcycles_opcyclesIsoSc'_hom 0 1 2 (by simp) (by simp)
  have hc' : a.f 1 ≫ (K.sc' 0 1 2).pOpcycles = (K.sc' 0 1 2).pOpcycles := by
    rw [← hi, ← Category.assoc, hc]
  exact LinearMap.mem_range.mp (((K.sc' 0 1 2).moduleCat_pOpcycles_eq_iff (a.f 1 z) z).mp
    (congrArg (fun m : K.X 1 ⟶ (K.sc' 0 1 2).opcycles ↦ m z) hc'))

end LineHomology

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For every rational prime `p`, the block-scaling
self-comparison on `C_{G,g}(B[x])` is not equal to the identity in `D(S)`, witnessing
nonuniqueness of individual self-comparisons fixing constants and reducing to the identity
modulo `h`. -/
theorem IntegralModel.lineBlockScale_derived_ne_id
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : Nat.Prime p) :
    DerivedCategory.Q.map
      (HomologicalComplex.extendMap (M.lineBlockScale t p hp.one_le) ComplexShape.embeddingUpNat) ≠
      𝟙 (M.framedDerivedComplex t) := by
  intro h
  let B := 𝓞 H
  let S := PowerSeries B
  let A := MvPolynomial (Fin 1) B
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let x : A := MvPolynomial.X 0
  let K := M.framedComplex t
  let a := M.lineBlockScale t (n + 1) hp.one_le
  let I : Fin 1 ↪o Fin 1 := (OrderIso.refl _).toOrderEmbedding
  let z : K.X 1 := fun _ ↦ PowerSeries.C (x ^ n)
  have hhom : HomologicalComplex.homologyMap a 1 = 𝟙 _ := homologyMap_eq_one_of_Q_extendMap h
  obtain ⟨y, hy⟩ := lineBlockScale_difference_is_boundary M t (n + 1) hp.one_le hhom z
  let y₀ : PowerSeries A := y ((0 : Fin 1).succAboveOrderEmb.trans I)
  have hy' := congrArg (fun b : K.X 1 ↦ lineSeriesProjection B n (b I)) hy
  have hd := line_d_zero_apply M t y I
  have hproj := line_framedDirection_seriesProjection M t (n + 1) hp.one_le y₀
  change lineSeriesProjection B n (M.framedDirection t 0 y₀) =
    M.framedDirection t 0 (lineSeriesProjection B (n + 1) y₀) at hproj
  change lineSeriesProjection B n ((K.d 0 1) y I) =
    lineSeriesProjection B n (monomialScaleEnd B n (z I) - z I) at hy'
  rw [hd] at hy'
  change lineSeriesProjection B n (M.framedDirection t 0 y₀) = _ at hy'
  rw [hproj, monomialScaleEnd_apply_eq, add_sub_cancel_left, map_smul,
    lineSeriesProjection_idempotent] at hy'
  change M.framedDirection t 0 (lineSeriesProjection B (n + 1) y₀) =
    (PowerSeries.X : S) • lineSeriesProjection B n (PowerSeries.C (x ^ n)) at hy'
  rcases lineSeriesProjection_exists_smul B (n + 1) y₀ with ⟨b, hb⟩
  rw [hb, lineSeriesProjection_C_X_pow] at hy'
  let D := (M.exists_framedLinear t).choose 0
  have hD (c : PowerSeries A) : D c = M.framedDirection t 0 c :=
    (M.exists_framedLinear t).choose_spec 0 c
  rw [← hD, map_smul, hD] at hy'
  have hmono := M.framedDirection_monomial_intQuotient t 0 n
  simp only [AlgHom.id_apply] at hmono
  change M.framedDirection t 0 (PowerSeries.C (MvPolynomial.X 0 ^ (n + 1))) =
    PowerSeries.map (algebraMap B A) (M.intQuotient (n + 1 : ℕ)) * PowerSeries.C (x ^ n) at hmono
  rw [hmono] at hy'
  change PowerSeries.map (algebraMap B A) b *
      (PowerSeries.map (algebraMap B A) (M.intQuotient (n + 1 : ℕ)) * PowerSeries.C (x ^ n)) =
    PowerSeries.map (algebraMap B A) PowerSeries.X * PowerSeries.C (x ^ n) at hy'
  rw [← mul_assoc, ← map_mul] at hy'
  have hX := (PowerSeries.map_injective _ (MvPolynomial.C_injective (σ := Fin 1) (R := B)))
    (mul_right_cancel₀ (fun hz ↦ pow_ne_zero n (MvPolynomial.X_ne_zero (R := B) 0)
      (PowerSeries.C_injective (hz.trans (map_zero PowerSeries.C).symm))) hy')
  exact M.X_not_mem_span_intQuotient_prime (n + 1) hp
    (Ideal.mem_span_singleton.mpr ⟨b, hX.symm.trans (mul_comm _ _)⟩)

end CoordinateIndependence

section DivisionPointReduction

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Vw" => w.adicCompletionIntegers H
local notation "Dw" => PowerSeries (w.adicCompletionIntegers H)

section LocalDivisionReduction

private theorem localDivisionFactor_constantCoeff_eq (j : ℕ) :
    (M.localDivisionFactor v w (j + 1)).constantCoeff =
      algebraMap (𝓞 H) Vw
        (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j) (c.pi v)) := by
  rw [IntegralModel.localDivisionFactor, localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, M.divisionFactor_constantCoeff]

private theorem localFrobenius_constantCoeff_eq (s : LocalGround g v w) (P : Dw) :
    (M.localFrobenius s P).constantCoeff = s.tauInt P.constantCoeff := by
  have h0 : (localDiscMap w (M.idealHom (primeIdeal v)).toPowerSeries).constantCoeff = 0 := by
    rw [localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (M.idealHom (primeIdeal v)).zero_constantCoeff,
      map_zero]
  rw [IntegralModel.localFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero' h0,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

end LocalDivisionReduction

/-- Paper: Complete III.4.1.2.4, p. 308. Modulo `t = d_{v,1}`, each higher division factor
`d_{v,j}` with `j ≥ 2` (written `j + 2`) reduces in `D_w = V_w⟦h⟧` to its constant term
`σ_v^{j+1}(π_v)`, because `Φ_v(h) = h · d_{v,1} ≡ 0 (mod d_{v,1})`. -/
theorem IntegralModel.localDivisionFactor_sub_constantCoeff_mem_span_first
    (s : LocalGround g v w) (j : ℕ) :
    M.localDivisionFactor v w (j + 2) -
        PowerSeries.C (algebraMap (𝓞 H) Vw
          (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ (j + 1)) (c.pi v))) ∈
      Ideal.span ({M.localDivisionFactor v w 1} : Set Dw) := by
  rw [← localDivisionFactor_constantCoeff_eq M (j + 1),
    ← M.localFrobenius_divisionFactor_succ s j, localFrobenius_constantCoeff_eq M s,
    ← M.localFrobenius_C, ← map_sub, Ideal.mem_span_singleton]
  have hd : (PowerSeries.X : Dw) ∣
      M.localDivisionFactor v w (j + 1) -
        PowerSeries.C (M.localDivisionFactor v w (j + 1)).constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hzero : M.localDivisionFactor v w 0 = (PowerSeries.X : Dw) :=
    PowerSeries.map_X (algebraMap (𝓞 H) Vw)
  have hf := map_dvd (M.localFrobenius s) hd
  rw [← hzero, M.localFrobenius_divisionFactor_zero s] at hf
  exact (dvd_mul_left _ _).trans hf

section CofactorValuation

private theorem localDivisionFactor_constantCoeff_irreducible
    (s : LocalGround g v w) (j : ℕ) :
    Irreducible (M.localDivisionFactor v w (j + 1)).constantCoeff := by
  induction j with
  | zero =>
    rw [localDivisionFactor_constantCoeff_eq M 0, pow_zero]
    exact primeGenerator_uniformizer c s.liesOver
  | succ j ih =>
    rw [← M.localFrobenius_divisionFactor_succ s j, localFrobenius_constantCoeff_eq M s]
    exact (MulEquiv.irreducible_iff s.tauInt.toMulEquiv).mpr ih

private theorem localDivisionFactors_cofactor_valuation (s : LocalGround g v w) :
    let e := v.asIdeal.ramificationIdx ℤ
    Valued.v (↑(∏ j ∈ Finset.Icc 2 e, (M.localDivisionFactor v w j).constantCoeff : Vw) :
      w.adicCompletion H) = WithZero.exp (-((e - 1 : ℕ) : ℤ)) := by
  dsimp only
  let e := v.asIdeal.ramificationIdx ℤ
  let val := Valued.v (R := w.adicCompletion H)
  change val ((w.adicCompletionIntegers H).subtype (∏ j ∈ Finset.Icc 2 e,
    (M.localDivisionFactor v w j).constantCoeff)) = _
  rw [map_prod, map_prod]
  calc
    _ = ∏ _j ∈ Finset.Icc 2 e, WithZero.exp (-1 : ℤ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
      exact w.valued_algebraMap_eq_exp_neg_one_of_irreducible
        (localDivisionFactor_constantCoeff_irreducible M s (n + 1))
    _ = _ := by
      rw [Finset.prod_const, Nat.card_Icc, show e + 1 - 2 = e - 1 by omega,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]

end CofactorValuation

/-- Paper: Complete III.4.1.2.4, p. 308. For `t = d_{v,1}`, writing
`s_p(h) = u · d_{v,1} · ∏_{j=2}^e d_{v,j}` in `D_w`, the cofactor `∏_{j=2}^e d_{v,j}` reduces
modulo `d_{v,1}` to an element of `V_w` of normalized `w`-valuation `e - 1` (written
`WithZero.exp (-(e - 1 : ℤ))` in the multiplicative convention), so the Bockstein scalar
`s_p / d_{v,1} mod d_{v,1}` is a unit in `D_w / (d_{v,1})` precisely when `e = 1`. -/
theorem IntegralModel.localBocksteinFactor_valuation_and_unit_iff
    (s : LocalGround g v w) :
    let e := v.asIdeal.ramificationIdx ℤ
    let cof : Dw := ∏ j ∈ Finset.Icc 2 e, M.localDivisionFactor v w j
    ∃ a : Vw,
      cof - PowerSeries.C a ∈ Ideal.span ({M.localDivisionFactor v w 1} : Set Dw) ∧
      Valued.v ((a : Vw) : w.adicCompletion H) = WithZero.exp (-((e - 1 : ℕ) : ℤ)) ∧
      (IsUnit (Ideal.Quotient.mk (Ideal.span ({M.localDivisionFactor v w 1} : Set Dw)) cof) ↔
        e = 1) := by
  dsimp only
  let e := v.asIdeal.ramificationIdx ℤ
  let I : Ideal Dw := Ideal.span {M.localDivisionFactor v w 1}
  let q := Ideal.Quotient.mk I
  let a : Vw := ∏ j ∈ Finset.Icc 2 e, (M.localDivisionFactor v w j).constantCoeff
  have hc : q (∏ j ∈ Finset.Icc 2 e, M.localDivisionFactor v w j) = q (PowerSeries.C a) := by
    dsimp only [a]
    rw [map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.mp hj).1
    have hh := M.localDivisionFactor_sub_constantCoeff_mem_span_first s (j - 2)
    rw [← localDivisionFactor_constantCoeff_eq M (j - 2 + 1)] at hh
    have heq : j - 2 + 2 = j := Nat.sub_add_cancel hj'
    rw [heq] at hh
    exact sub_eq_zero.mp ((map_sub q _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hh))
  refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp ?_, localDivisionFactors_cofactor_valuation M s, ?_⟩
  · rw [map_sub, hc, sub_self]
  · have he : 0 < e := v.asIdeal.ramificationIdx_pos ℤ
    constructor
    · intro h
      by_contra hne
      have htwo : 2 ∈ Finset.Icc 2 e := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      let r := (IsLocalRing.residue Vw).comp (PowerSeries.constantCoeff (R := Vw))
      have hr : I ≤ RingHom.ker r := by
        refine Ideal.span_le.mpr ?_
        rintro x (rfl : x = M.localDivisionFactor v w 1)
        exact (IsLocalRing.residue_eq_zero_iff _).mpr
          ((IsLocalRing.mem_maximalIdeal _).mpr (localDivisionFactor_constantCoeff_irreducible M s 0).not_isUnit)
      let qres := Ideal.Quotient.lift I r fun x hx ↦ hr hx
      have hu : IsUnit (IsLocalRing.residue Vw a) := by
        have h' : IsUnit (q (PowerSeries.C a)) := hc ▸ h
        have h'' := h'.map qres
        change IsUnit (r (PowerSeries.C a)) at h''
        simpa only [r, RingHom.comp_apply, PowerSeries.constantCoeff_C] using h''
      have hna : ¬ IsUnit a := fun ha ↦
        (localDivisionFactor_constantCoeff_irreducible M s 1).not_isUnit
          (isUnit_of_dvd_unit
            (Finset.dvd_prod_of_mem (fun j ↦ (M.localDivisionFactor v w j).constantCoeff) htwo) ha)
      rw [(IsLocalRing.residue_eq_zero_iff a).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hna)] at hu
      exact not_isUnit_zero hu
    · intro h
      rw [h, show Finset.Icc (2 : ℕ) 1 = ∅ from rfl, Finset.prod_empty, map_one]
      exact isUnit_one

-- TODO(later): needs §III.4.5 (Berthelot–Ogus / BMS décalage `Lη_t` and completed continuous
-- differentials on the formally étale Frobenius-twist lift `R_1`) for the full identification
-- (III.4.1.2.10)–(III.4.1.2.12) in §III.4.1.2.4.

end DivisionPointReduction

/-! ### Polynomial `B`-algebras, de Rham functor, and Theorem III.4.1.3.1 (`3lt:nofun`) -/

section ObstructionToFunctoriality

universe u

/-- Paper: Complete III.4.1.3, p. 308. The category of finitely generated polynomial `B`-algebras
`P_d = B[x_1, …, x_d]` (`d : ℕ`). -/
structure PolynomialAlg (B : Type u) [CommRing B] : Type where
  /-- The number of polynomial indeterminates `d` of `P_d = B[x_1, …, x_d]`. -/
  dim : ℕ

/-- Paper: Complete III.4.1.3, p. 308. Category structure on `PolynomialAlg B`: morphisms
`P_{d₁} ⟶ P_{d₂}` are `B`-algebra homomorphisms `B[x_1, …, x_{d₁}] →ₐ[B] B[x_1, …, x_{d₂}]`. -/
instance instCategoryPolynomialAlg (B : Type u) [CommRing B] :
    Category.{u} (PolynomialAlg B) where
  Hom X Y := MvPolynomial (Fin X.dim) B →ₐ[B] MvPolynomial (Fin Y.dim) B
  id X := AlgHom.id B (MvPolynomial (Fin X.dim) B)
  comp f g := g.comp f
  id_comp _ := AlgHom.comp_id _
  comp_id _ := AlgHom.id_comp _
  assoc _ _ _ := rfl

/-- Paper: Complete Example III.4.1.3.2, p. 309. The three-object full subcategory of
`PolynomialAlg B` spanned by the point (`d = 0`), affine line (`d = 1`), and affine plane
(`d = 2`). -/
structure SmallPolynomialAlg (B : Type u) [CommRing B] : Type where
  /-- Dimension `d ∈ {0, 1, 2}` (point, line, or plane). -/
  dim : Fin 3

/-- Paper: Complete Example III.4.1.3.2, p. 309. Category structure on `SmallPolynomialAlg B`,
with morphisms `B`-algebra homomorphisms between the polynomial rings in `≤ 2` variables. -/
instance instCategorySmallPolynomialAlg (B : Type u) [CommRing B] :
    Category.{u} (SmallPolynomialAlg B) where
  Hom X Y := MvPolynomial (Fin X.dim.val) B →ₐ[B] MvPolynomial (Fin Y.dim.val) B
  id X := AlgHom.id B (MvPolynomial (Fin X.dim.val) B)
  comp f g := g.comp f
  id_comp _ := AlgHom.comp_id _
  comp_id _ := AlgHom.id_comp _
  assoc _ _ _ := rfl

/-- Paper: Complete Example III.4.1.3.2, p. 309. The canonical fully faithful inclusion of the
point-line-plane subcategory into `PolynomialAlg B`. -/
@[expose] def SmallPolynomialAlg.incl (B : Type u) [CommRing B] :
    SmallPolynomialAlg B ⥤ PolynomialAlg B where
  obj X := ⟨X.dim.val⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete III.4.1.3, p. 308. The canonical Taylor lift on the standard polynomial frame
`id : B[x_1, …, x_d] →ₐ[B] B[x_1, …, x_d]`, translating `x_i ↦ x_i + z` and fixing `x_j`
(`j ≠ i`). -/
@[expose] def polyFrameTaylor (H : Type u) [Field H] [NumberField H] (d : ℕ) :
    FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin d) (𝓞 H))) where
  etale := RingHom.Etale.of_bijective Function.bijective_id
  lift i := MvPolynomial.aeval fun j ↦
    PowerSeries.C (MvPolynomial.X j) + if i = j then PowerSeries.X else 0
  origin i a := by
    have hcomp :
        (PowerSeries.constantCoeff (R := MvPolynomial (Fin d) (𝓞 H))).comp
          ((MvPolynomial.aeval (R := 𝓞 H) fun j ↦
            PowerSeries.C (MvPolynomial.X j) + if i = j then PowerSeries.X else 0).toRingHom) =
          RingHom.id (MvPolynomial (Fin d) (𝓞 H)) := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C,
          RingHom.id_apply, MvPolynomial.algebraMap_eq]
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, map_add, PowerSeries.constantCoeff_C, RingHom.id_apply]
        split_ifs <;> simp only [PowerSeries.constantCoeff_X, map_zero, add_zero]
    exact RingHom.congr_fun hcomp a
  shift i j := by
    simp only [AlgHom.id_apply, MvPolynomial.aeval_X]

/-- Paper: Complete III.4.1.3, p. 308. The pullback map on ordinary algebraic de Rham complexes
`Ω•_{A/B} ⟶ Ω•_{A'/B}` induced by a `B`-algebra homomorphism `φ : A →ₐ[B] A'`. -/
@[expose] def deRhamComplexAlgHom {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']
    [Algebra B A] [Algebra B A'] (φ : A →ₐ[B] A') :
    KaehlerDifferential.deRhamComplex B A ⟶ KaehlerDifferential.deRhamComplex B A' :=
  letI : Algebra A A' := φ.toRingHom.toAlgebra
  haveI : IsScalarTower B A A' :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (φ.commutes b).symm
  KaehlerDifferential.deRhamComplexMap B A A'

/-- Paper: Complete III.4.1.3, p. 308. The identity `B`-algebra homomorphism induces the identity
on `Ω•_{A/B}`. -/
theorem deRhamComplexAlgHom_id {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] :
    deRhamComplexAlgHom (AlgHom.id B A) = 𝟙 (KaehlerDifferential.deRhamComplex B A) := by
  have hD : (KaehlerDifferential.map B B A A).restrictScalars A = LinearMap.id := by
    refine LinearMap.ext_on (KaehlerDifferential.span_range_derivation B A) ?_
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.restrictScalars_apply, KaehlerDifferential.map_D, LinearMap.id_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hforms (k : ℕ) : KaehlerDifferential.mapExteriorPower B A A k = LinearMap.id := by
    refine LinearMap.ext_on (exteriorPower.ιMulti_span A k (Ω[A⁄B])) ?_
    rintro _ ⟨ω, rfl⟩
    rw [KaehlerDifferential.mapExteriorPower_ιMulti, LinearMap.id_apply]
    exact congrArg (exteriorPower.ιMulti A k)
      (funext fun i ↦ LinearMap.congr_fun hD (ω i))
  change KaehlerDifferential.deRhamComplexMap B A A = 𝟙 (KaehlerDifferential.deRhamComplex B A)
  ext k x
  exact LinearMap.congr_fun (hforms k) x

/-- Paper: Complete III.4.1.3, p. 308. Pullbacks of algebraic de Rham complexes compose
functorially along `B`-algebra homomorphisms. -/
theorem deRhamComplexAlgHom_comp {B A₁ A₂ A₃ : Type u} [CommRing B] [CommRing A₁] [CommRing A₂]
    [CommRing A₃] [Algebra B A₁] [Algebra B A₂] [Algebra B A₃]
    (φ : A₁ →ₐ[B] A₂) (ψ : A₂ →ₐ[B] A₃) :
    deRhamComplexAlgHom φ ≫ deRhamComplexAlgHom ψ = deRhamComplexAlgHom (ψ.comp φ) := by
  let : Algebra A₁ A₂ := φ.toRingHom.toAlgebra
  let : Algebra A₂ A₃ := ψ.toRingHom.toAlgebra
  let : Algebra A₁ A₃ := (ψ.comp φ).toRingHom.toAlgebra
  let : IsScalarTower B A₁ A₂ := IsScalarTower.of_algebraMap_eq fun b ↦ (φ.commutes b).symm
  let : IsScalarTower B A₂ A₃ := IsScalarTower.of_algebraMap_eq fun b ↦ (ψ.commutes b).symm
  let : IsScalarTower B A₁ A₃ :=
    IsScalarTower.of_algebraMap_eq fun b ↦ ((ψ.comp φ).commutes b).symm
  let : IsScalarTower A₁ A₂ A₃ := IsScalarTower.of_algebraMap_eq' rfl
  let m₁₂ := KaehlerDifferential.map B B A₁ A₂
  let m₂₃ := KaehlerDifferential.map B B A₂ A₃
  let m₁₃ := KaehlerDifferential.map B B A₁ A₃
  have hD : m₂₃.restrictScalars A₁ ∘ₗ m₁₂ = m₁₃ := by
    refine LinearMap.ext_on (KaehlerDifferential.span_range_derivation B A₁) ?_
    rintro _ ⟨x, rfl⟩
    simp only [m₁₂, m₂₃, m₁₃, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      KaehlerDifferential.map_D]
    rw [IsScalarTower.algebraMap_apply A₁ A₂ A₃]
  have hforms (k : ℕ) :
      (KaehlerDifferential.mapExteriorPower B A₂ A₃ k).restrictScalars A₁ ∘ₗ
        KaehlerDifferential.mapExteriorPower B A₁ A₂ k =
          KaehlerDifferential.mapExteriorPower B A₁ A₃ k := by
    refine LinearMap.ext_on (exteriorPower.ιMulti_span A₁ k (Ω[A₁⁄B])) ?_
    rintro _ ⟨ω, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      KaehlerDifferential.mapExteriorPower_ιMulti]
    exact congrArg (exteriorPower.ιMulti A₃ k)
      (funext fun i ↦ LinearMap.congr_fun hD (ω i))
  change KaehlerDifferential.deRhamComplexMap B A₁ A₂ ≫
      KaehlerDifferential.deRhamComplexMap B A₂ A₃ = KaehlerDifferential.deRhamComplexMap B A₁ A₃
  ext k x
  exact LinearMap.congr_fun (hforms k) x

/-- Paper: Complete III.4.1.3, p. 308. The ordinary algebraic de Rham complex as a functor
`PolynomialAlg B ⥤ CochainComplex (ModuleCat B) ℕ` with its usual pullbacks of differential
forms. -/
@[expose] def deRhamPolynomialFunctor (B : Type u) [CommRing B] :
    PolynomialAlg B ⥤ CochainComplex (ModuleCat.{u} B) ℕ where
  obj P := KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin P.dim) B)
  map φ := deRhamComplexAlgHom φ
  map_id P := deRhamComplexAlgHom_id (B := B) (A := MvPolynomial (Fin P.dim) B)
  map_comp φ ψ := (deRhamComplexAlgHom_comp φ ψ).symm

/-- Paper: Complete III.4.1.3, p. 308. The ordinary algebraic de Rham functor into the derived
category `D(B)`, sending `P_d = B[x_1, …, x_d]` to `Ω•_{P_d/B}` with its usual pullbacks. -/
@[expose] def deRhamDerivedPolynomialFunctor (B : Type u) [CommRing B] :
    PolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} B) :=
  deRhamPolynomialFunctor B ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} B) ⋙
    DerivedCategory.Q

end ObstructionToFunctoriality

section FrobeniusLiftProof

open FormalGroupDerivativeAux
open CategoryTheory.Limits HomologicalComplex CochainComplex.DerivedExtensionScalars
open Finsupp Submodule
open scoped Pointwise TensorProduct ChangeOfRings

section FrameDivisibility
open NumberField
universe u
variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]

private theorem polynomialH0_complete_regular
    (C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))))
    (hval : ∀ P : SmallPolynomialAlg (𝓞 H),
      Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim.val)))
    (p : ℕ) (hp : p.Prime) (P : SmallPolynomialAlg (𝓞 H)) :
    let s := M.intQuotient (p : ℤ)
    let T := PowerSeries (𝓞 H) ⧸ Ideal.span {s}
    let q := Ideal.Quotient.mk (Ideal.span {s})
    let E := (DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).obj
      ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj (C.obj P))
    IsAdicComplete (Ideal.span {q PowerSeries.X}) E ∧ IsSMulRegular E (q PowerSeries.X) := by
  let t := polyFrameTaylor H P.dim.val
  let s := M.intQuotient (p : ℤ)
  let A := MvPolynomial (Fin P.dim.val) (𝓞 H)
  have h0 : s.constantCoeff = (p : 𝓞 H) :=
    (M.intQuotient_constantCoeff (p : ℤ)).trans (Int.cast_natCast p)
  have hs : s ≠ 0 := fun h ↦ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 H) ≠ 0)
    (h0.symm.trans ((congrArg PowerSeries.constantCoeff h).trans (map_zero _)))
  have hi : Function.Injective (fun a : A ↦ algebraMap (𝓞 H) A s.constantCoeff * a) := by
    rw [h0, map_natCast]
    exact fun _ _ he ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) he
  exact quotientH0_complete s PowerSeries.X _ (extend_f_zero (M.framedComplex t))
    (IsRegular.of_ne_zero hs) (framedComplex_term_complete M t) (framedComplex_X_regular M t)
    (framed_term_div M t s hi) (hval P).some

end FrameDivisibility
section PolynomialDirection

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

variable {d : ℕ}
local notation "B" => 𝓞 H
local notation "P" => MvPolynomial (Fin d) B
local notation "t" => polyFrameTaylor H d

private def weight (i : Fin d) (j : ℕ) : Module.End B P :=
  ∑ r ∈ Finset.Icc 1 (j + 1),
    (algebraMap B P (M.newtonCoeff j r) * MvPolynomial.X i ^ (r - 1)) •
      (((PowerSeries.coeff r).restrictScalars B).comp ((t).lift i).toLinearMap)

private theorem direction_coeff (i : Fin d) (k : ℕ) (a : PowerSeries P) :
    PowerSeries.coeff k (M.framedDirection t i a) =
      ∑ j ∈ Finset.range (k + 1), weight M i j (PowerSeries.coeff (k-j) a) := by
  simp only [IntegralModel.framedDirection, PowerSeries.coeff_mk, weight,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, AlgHom.id_apply, smul_eq_mul]

private theorem lift_invariant_monomial (i : Fin d) (m : Fin d →₀ ℕ) (hm : m i = 0)
    (b : B) : (t).lift i (MvPolynomial.monomial m b) = PowerSeries.C (MvPolynomial.monomial m b) := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd]
  congr 1
  · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, PowerSeries.algebraMap_apply]
  · apply Finset.prod_congr rfl
    intro j hj
    have hij : i ≠ j := fun h ↦ (Finsupp.mem_support_iff.mp hj) (h ▸ hm)
    have hfix : (t).lift i (MvPolynomial.X j) = PowerSeries.C (MvPolynomial.X j) := by
      simpa only [AlgHom.id_apply, ite_eq_right hij, add_zero] using (t).shift i j
    simp only [map_pow, hfix]

private theorem weight_mul_invariant (i : Fin d) (j : ℕ) (b a : P)
    (hb : (t).lift i b = PowerSeries.C b) :
    weight M i j (b * a) = b * weight M i j a := by
  simp only [weight, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, smul_eq_mul, map_mul, hb,
    PowerSeries.coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem weight_one (i : Fin d) (j : ℕ) : weight M i j 1 = 0 := by
  simp only [weight, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_one]
  apply Finset.sum_eq_zero
  intro r hr
  have hr0 : r ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  simp only [PowerSeries.coeff_one, ite_eq_right hr0, smul_zero]

private theorem weight_X_pow (i : Fin d) (j n : ℕ) :
    weight M i j (MvPolynomial.X i ^ (n + 1)) =
      (PowerSeries.coeff j (M.intQuotient (n + 1 : ℕ))) • (MvPolynomial.X i ^ n : P) := by
  have h := congrArg (PowerSeries.coeff j) (M.framedDirection_monomial_intQuotient t i n)
  simp only [AlgHom.id_apply] at h
  rw [direction_coeff, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
    Finset.sum_eq_single j] at h
  · simpa only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      Algebra.smul_def] using h
  · intro l hl hlj
    have hs : j-l ≠ 0 := by rw [Finset.mem_range] at hl; omega
    simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero]
  · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]

private theorem weight_coeff (i : Fin d) (j : ℕ) (m : Fin d →₀ ℕ) (a : P) :
    (weight M i j a).coeff m =
      PowerSeries.coeff j (M.intQuotient (m i + 1 : ℕ)) *
        a.coeff (m + Finsupp.single i 1) := by
  classical
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, mul_add]
  | monomial s b =>
    let e := s.erase i
    have he : e i = 0 := Finsupp.erase_same
    have hsplit : e + Finsupp.single i (s i) = s := by
      ext k
      by_cases hk : k = i
      · subst k
        simp only [Finsupp.add_apply, he, Finsupp.single_eq_same, zero_add]
      · simp only [e, Finsupp.add_apply, Finsupp.erase_ne hk, Finsupp.single_eq_of_ne hk, add_zero]
    have hmul : MvPolynomial.monomial s b =
        MvPolynomial.monomial e b * (MvPolynomial.X i ^ s i : P) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, hsplit, mul_one]
    rw [hmul, weight_mul_invariant M i j _ _ (lift_invariant_monomial i e he b), ← hmul]
    cases hs : s i with
    | zero =>
      have hsm : s ≠ m + Finsupp.single i 1 := by
        intro h
        have hi := DFunLike.congr_fun h i
        simp only [hs, Finsupp.add_apply, Finsupp.single_eq_same] at hi
        omega
      simp only [pow_zero, weight_one, mul_zero, AddMonoidAlgebra.coeff_zero,
        MvPolynomial.coeff_monomial, ite_eq_right hsm, Finsupp.zero_apply]
    | succ n =>
      rw [weight_X_pow M i j n, mul_smul_comm, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, Algebra.smul_def, MvPolynomial.algebraMap_eq,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have heq : e + Finsupp.single i n = m ↔ s = m + Finsupp.single i 1 := by
        rw [← hsplit, hs, Finsupp.single_add, ← add_assoc, add_left_inj]
      by_cases h : e + Finsupp.single i n = m
      · have hn : m i = n := by
          rw [← h, Finsupp.add_apply, he, Finsupp.single_eq_same, zero_add]
        rw [ite_eq_left h, ite_eq_left (heq.mp h), hn]
      · rw [ite_eq_right h, ite_eq_right (mt heq.mpr h), mul_zero, mul_zero]

private theorem direction_monomialCoeff (i : Fin d) (m : Fin d →₀ ℕ)
    (a : PowerSeries P) :
    (PowerSeries.mk fun k ↦ (PowerSeries.coeff k (M.framedDirection t i a)).coeff m) =
      M.intQuotient (m i + 1 : ℕ) *
        (PowerSeries.mk fun k ↦ (PowerSeries.coeff k a).coeff (m + Finsupp.single i 1)) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mk, direction_coeff, MvPolynomial.coeff_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, weight_coeff]

end PolynomialDirection

section DivisionCoefficients

open IsDedekindDomain

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem scalarQuotient_mul (a b : 𝓞 F) :
    M.scalarQuotient (a * b) =
      M.scalarQuotient a * (M.scalarQuotient b).subst (M.action.act a).toPowerSeries := by
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec (a*b)).1, mul_comm a b, M.action.act_mul,
    TauCeti.FormalGroupHom.comp_toPowerSeries, ← (M.scalarQuotient_spec b).1,
    PowerSeries.subst_mul (M.action.act a).hasSubst, PowerSeries.subst_X (M.action.act a).hasSubst,
    ← (M.scalarQuotient_spec a).1, mul_assoc]

private theorem intQuotient_dvd (k n : ℕ) (hkn : k ∣ n) :
    M.intQuotient (k : ℤ) ∣ M.intQuotient (n : ℤ) := by
  obtain ⟨m, rfl⟩ := hkn
  rw [M.intQuotient_natCast_eq_scalarQuotient, M.intQuotient_natCast_eq_scalarQuotient,
    Nat.cast_mul, scalarQuotient_mul]
  exact dvd_mul_right _ _

end DivisionCoefficients

section CoprimeDivisionCoefficients

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem intQuotient_unit_mod_coprime (n p : ℕ) (hnp : n.Coprime p) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {M.intQuotient (p : ℤ)}) (M.intQuotient (n : ℤ))) := by
  have hcop : IsCoprime (n : ℤ) (p : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hnp)
  obtain ⟨a, b, hab⟩ := hcop
  let q := Ideal.Quotient.mk (Ideal.span {M.intQuotient (p : ℤ)})
  let z := PowerSeries.C (a : 𝓞 H) * M.intQuotient (n : ℤ) +
    PowerSeries.C (b : 𝓞 H) * M.intQuotient (p : ℤ)
  have hz : IsUnit z := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [show z.constantCoeff = (a : 𝓞 H) * (n : 𝓞 H) + (b : 𝓞 H) * (p : 𝓞 H) by
      simp only [z, map_add, map_mul, PowerSeries.constantCoeff_C,
        M.intQuotient_constantCoeff, Int.cast_natCast]]
    have hw := congrArg (Int.castRingHom (𝓞 H)) hab
    rw [map_add, map_mul, map_mul, map_one, map_natCast, map_natCast] at hw
    exact hw ▸ isUnit_one)
  have hqp : q (M.intQuotient (p : ℤ)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hq := hz.map q
  rw [show q z = q (PowerSeries.C (a : 𝓞 H)) * q (M.intQuotient (n : ℤ)) by
    simp only [z, map_add, map_mul, hqp, mul_zero, add_zero]] at hq
  exact isUnit_of_mul_isUnit_right hq

end CoprimeDivisionCoefficients

section PolynomialKernel

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem polynomial_kernel_mod_intQuotient
    {d p : ℕ} (hp : Nat.Prime p) (a : PowerSeries (MvPolynomial (Fin d) (𝓞 H))) :
    let s := M.intQuotient (p : ℤ)
    (∀ i : Fin d, ∃ b, M.framedDirection (polyFrameTaylor H d) i a = s • b) ↔
      ∀ m : Fin d →₀ ℕ, (∃ i, ¬ p ∣ m i) → s ∣ polynomialSeriesCoeff m a := by
  classical
  dsimp only
  let s := M.intQuotient (p : ℤ)
  have hs : Function.Injective fun b : 𝓞 H ↦ s.constantCoeff * b := by
    intro x y h
    apply mul_left_cancel₀ _ h
    simpa only [s, M.intQuotient_constantCoeff, Int.cast_natCast, Nat.cast_ne_zero] using hp.ne_zero
  have hD (i : Fin d) (m : Fin d →₀ ℕ) :
      polynomialSeriesCoeff m (M.framedDirection (polyFrameTaylor H d) i a) =
        M.intQuotient (m i + 1 : ℕ) * polynomialSeriesCoeff (m + Finsupp.single i 1) a :=
    direction_monomialCoeff M i m a
  constructor
  · intro h m hm
    obtain ⟨i, hi⟩ := hm
    have hpos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (fun hz ↦ hi (hz ▸ dvd_zero p))
    let n := m - Finsupp.single i 1
    have hsum : n + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
    have hn : n i + 1 = m i := by
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using DFunLike.congr_fun hsum i
    have hd := (smul_iff_forall_polynomialSeriesCoeff_dvd s hs _).mp (h i) n
    rw [hD, hsum, hn] at hd
    let J : Ideal (PowerSeries (𝓞 H)) := Ideal.span {s}
    let q := Ideal.Quotient.mk J
    have hr := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd : _ ∈ J)
    have hu : IsUnit (q (M.intQuotient (m i : ℤ))) :=
      intQuotient_unit_mod_coprime M _ _ (hp.coprime_iff_not_dvd.mpr hi).symm
    rw [map_mul] at hr
    have hq : q (polynomialSeriesCoeff m a) = 0 :=
      hu.mul_left_cancel (hr.trans (mul_zero _).symm)
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  · intro h i
    apply (smul_iff_forall_polynomialSeriesCoeff_dvd s hs _).mpr
    intro m
    rw [hD]
    by_cases hm : p ∣ m i + 1
    · exact (intQuotient_dvd M _ _ hm).trans (dvd_mul_right _ _)
    · have hne : ¬ p ∣ ((m + Finsupp.single i 1 : Fin d →₀ ℕ) i) := by
        simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using hm
      exact (h _ ⟨i, hne⟩).trans (dvd_mul_left _ _)

end PolynomialKernel

section LineRegular
open NumberField
universe u
variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "B" => 𝓞 H
local notation "P" => MvPolynomial (Fin 1) (𝓞 H)
local notation "D" => M.framedDirection (polyFrameTaylor H 1) 0
local notation "h₀" => PowerSeries.X (R := 𝓞 H)

private theorem line_const_smul (s : PowerSeries B) (a : PowerSeries P) :
    (s • a).constantCoeff = MvPolynomial.C s.constantCoeff * a.constantCoeff := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.algebraMap_eq]

private theorem line_bad_weight {p : ℕ} (hp : p.Prime) (a y z : PowerSeries P)
    (he : D a - h₀ • y = M.intQuotient (p : ℤ) • z)
    (m : Fin 1 →₀ ℕ) (hm : ¬ p ∣ m 0) :
    (M.intQuotient (p : ℤ)).constantCoeff ∣ a.constantCoeff.coeff m := by
  have hpos : 1 ≤ m 0 := Nat.one_le_iff_ne_zero.mpr (fun hz ↦ hm (by rw [hz]; exact dvd_zero p))
  let n := m - Finsupp.single 0 1
  have hsum : n + Finsupp.single 0 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
  have hn : n 0 + 1 = m 0 := by
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using DFunLike.congr_fun hsum 0
  have h := congrArg PowerSeries.constantCoeff he
  rw [map_sub, line_const_smul, line_const_smul, PowerSeries.constantCoeff_X, map_zero,
    zero_mul, sub_zero] at h
  have hd := congrArg (PowerSeries.coeff 0) (direction_monomialCoeff M 0 n a)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, M.intQuotient_constantCoeff,
    Int.cast_natCast, ← PowerSeries.coeff_zero_eq_constantCoeff_apply
      (PowerSeries.mk fun k ↦ (PowerSeries.coeff k a).coeff (n + Finsupp.single 0 1)),
    PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply, hsum, hn] at hd
  rw [h, MvPolynomial.coeff_C_mul] at hd
  have hcop : IsCoprime (p : ℤ) ((m 0 : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      simpa only [Int.natAbs_natCast] using hp.coprime_iff_not_dvd.mpr hm)
  have hc := hcop.map (Int.castRingHom B)
  rw [map_natCast, map_natCast] at hc
  rw [M.intQuotient_constantCoeff, Int.cast_natCast] at hd ⊢
  exact hc.dvd_of_dvd_mul_left ⟨_, hd.symm⟩

private theorem line_adjust_series {p : ℕ} (hp : p.Prime) (a y z : PowerSeries P)
    (he : D a - h₀ • y = M.intQuotient (p : ℤ) • z) :
    ∃ u v : PowerSeries P, D (a - h₀ • u) = M.intQuotient (p : ℤ) • v := by
  classical
  let s := M.intQuotient (p : ℤ)
  let good : P :=
    AddMonoidAlgebra.ofCoeff (a.constantCoeff.coeff.filter (fun m ↦ p ∣ m 0))
  have hc (m : Fin 1 →₀ ℕ) : good.coeff m =
      if p ∣ m 0 then a.constantCoeff.coeff m else 0 := Finsupp.filter_apply _ _ _
  have hd : MvPolynomial.C s.constantCoeff ∣ a.constantCoeff - good := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro m
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hc]
    split
    · rw [sub_self]; exact dvd_zero _
    · rename_i hm
      rw [sub_zero]
      exact line_bad_weight M hp a y z he m hm
  obtain ⟨b, hb⟩ := hd
  have ho : (a - (PowerSeries.C good + s • PowerSeries.C b)).constantCoeff = 0 := by
    rw [map_sub, map_add, line_const_smul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, ← hb, add_comm good, sub_add_cancel, sub_self]
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr ho
  have ht : a - h₀ • u = PowerSeries.C good + s • PowerSeries.C b := by
    have hx : h₀ • u = PowerSeries.X * u := by
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', PowerSeries.map_X]
    rw [hx, ← hu, sub_sub_cancel]
  have hk := (polynomial_kernel_mod_intQuotient M hp (PowerSeries.C good)).mpr
  have hg (m : Fin 1 →₀ ℕ) (hm : ∃ i, ¬ p ∣ m i) :
      polynomialSeriesCoeff m (PowerSeries.C good) = 0 := by
    obtain ⟨i, hi⟩ := hm
    rw [Subsingleton.elim i 0] at hi
    have hz : good.coeff m = 0 := (hc m).trans (ite_eq_right hi)
    apply PowerSeries.ext
    intro k
    by_cases h : k = 0
    · simp only [polynomialSeriesCoeff, PowerSeries.coeff_mk, PowerSeries.coeff_C,
        h, ite_true, hz, map_zero]
    · simp only [polynomialSeriesCoeff, PowerSeries.coeff_mk, PowerSeries.coeff_C,
        ite_eq_right h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]
  obtain ⟨v, hv⟩ := hk (fun m hm ↦ by rw [hg m hm]; exact dvd_zero _) 0
  obtain ⟨L, hL⟩ := M.exists_framedLinear (polyFrameTaylor H 1)
  refine ⟨u, v + L 0 (PowerSeries.C b), ?_⟩
  rw [ht, ← hL, map_add, map_smul, hL, hv, smul_add]

private theorem line_adjustable {p : ℕ} (hp : p.Prime) :
    Adjustable (M.intQuotient (p : ℤ)) h₀ ((M.framedComplex (polyFrameTaylor H 1)).d 0 1) := by
  let t := polyFrameTaylor H 1
  let I : Fin 1 ↪o Fin 1 := (OrderIso.refl _).toOrderEmbedding
  let J := (0 : Fin 1).succAboveOrderEmb.trans I
  intro x y z he
  have eq : ((M.framedComplex t).d 0 1 x) I - h₀ • (y I) =
      M.intQuotient (p : ℤ) • (z I) := congrFun he I
  have hdx := line_d_zero_apply M t x I
  rw [hdx] at eq
  obtain ⟨u, v, huv⟩ := line_adjust_series M hp (x J) (y I) (z I) eq
  let a : (M.framedComplex t).X 0 := fun _ ↦ u
  let b : (M.framedComplex t).X 1 := fun _ ↦ v
  refine ⟨a, b, ?_⟩
  funext L
  have hLI : L = I := DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  subst L
  exact (line_d_zero_apply M t (x - h₀ • a) I).trans huv

private theorem lineH1_regular
    (C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))))
    (hval : ∀ X : SmallPolynomialAlg (𝓞 H),
      Nonempty (C.obj X ≅ M.framedDerivedComplex (polyFrameTaylor H X.dim.val)))
    (p : ℕ) (hp : p.Prime) :
    let s := M.intQuotient (p : ℤ)
    let T := PowerSeries (𝓞 H) ⧸ Ideal.span {s}
    let q := Ideal.Quotient.mk (Ideal.span {s})
    IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) 1).obj
      ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj (C.obj ⟨1⟩))) (q PowerSeries.X) := by
  let t := polyFrameTaylor H 1
  let s := M.intQuotient (p : ℤ)
  have h0 : s.constantCoeff = (p : 𝓞 H) :=
    (M.intQuotient_constantCoeff (p : ℤ)).trans (Int.cast_natCast p)
  have hs : s ≠ 0 := fun h ↦ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 H) ≠ 0)
    (h0.symm.trans ((congrArg PowerSeries.constantCoeff h).trans (map_zero _)))
  have hi : Function.Injective (fun a : P ↦ algebraMap (𝓞 H) P s.constantCoeff * a) := by
    rw [h0, map_natCast]
    exact fun _ _ he ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) he
  exact quotientH1_regular s PowerSeries.X (M.framedComplex t) (line_adjustable M hp)
    (IsRegular.of_ne_zero hs) (framedComplex_term_complete M t) (framedComplex_X_regular M t)
    (framed_term_div M t s hi) (hval ⟨1⟩).some

end LineRegular

section Substitutions
open CategoryTheory MvPolynomial
universe u
variable {B T A : Type u} [CommRing B] [CommRing T] [CommRing A] [Algebra T A]
local notation "Line" => (SmallPolynomialAlg.mk (B := B) 1)
local notation "Plane" => (SmallPolynomialAlg.mk (B := B) 2)
local notation "x₁" => (MvPolynomial.X (R := B) (0 : Fin 1))
local notation "x₂" => (MvPolynomial.X (R := B) (0 : Fin 2))
local notation "y₂" => (MvPolynomial.X (R := B) (1 : Fin 2))

variable (E : SmallPolynomialAlg B ⥤ ModuleCat.{u} T)

private def actPoly (P Q : SmallPolynomialAlg B)
    (f : MvPolynomial (Fin P.dim.val) B →ₐ[B] MvPolynomial (Fin Q.dim.val) B) :
    E.obj P →ₗ[T] E.obj Q :=
  (E.map (X := P) (Y := Q) f).hom

private def evalLine (P : SmallPolynomialAlg B) (f : MvPolynomial (Fin P.dim.val) B) :
    E.obj Line →ₗ[T] E.obj P :=
  actPoly E Line P (MvPolynomial.aeval fun _ ↦ f)

private theorem act_evalLine (P Q : SmallPolynomialAlg B)
    (φ : MvPolynomial (Fin P.dim.val) B →ₐ[B] MvPolynomial (Fin Q.dim.val) B)
    (f : MvPolynomial (Fin P.dim.val) B) (v : E.obj Line) :
    actPoly E P Q φ (evalLine E P f v) = evalLine E Q (φ f) v := by
  let ψ : Line ⟶ P := MvPolynomial.aeval fun _ : Fin 1 ↦ f
  let θ : P ⟶ Q := φ
  let τ : Line ⟶ Q := MvPolynomial.aeval fun _ : Fin 1 ↦ φ f
  have h : ψ ≫ θ = τ := by
    apply MvPolynomial.algHom_ext
    intro i
    change φ ((MvPolynomial.aeval fun _ : Fin 1 ↦ f) (MvPolynomial.X i)) =
      (MvPolynomial.aeval fun _ : Fin 1 ↦ φ f) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  change (E.map θ).hom ((E.map ψ).hom v) = (E.map τ).hom v
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← E.map_comp, h]

-- Subtract the value at zero before making the adapted bases.
private def normValue (v : E.obj Line) (P : SmallPolynomialAlg B)
    (f : MvPolynomial (Fin P.dim.val) B) : E.obj P :=
  evalLine E P f v - evalLine E P 0 v

private theorem normValue_zero (v : E.obj Line) (P : SmallPolynomialAlg B) :
    normValue E v P 0 = 0 := sub_self _

private theorem act_normValue (v : E.obj Line) (P Q : SmallPolynomialAlg B)
    (φ : MvPolynomial (Fin P.dim.val) B →ₐ[B] MvPolynomial (Fin Q.dim.val) B)
    (f : MvPolynomial (Fin P.dim.val) B) :
    actPoly E P Q φ (normValue E v P f) = normValue E v Q (φ f) := by
  rw [normValue, map_sub, act_evalLine, act_evalLine, map_zero, normValue]

private def restrictPlane (a b : MvPolynomial (Fin 1) B) :
    E.obj Plane →ₗ[T] E.obj Line :=
  actPoly E Plane Line (MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then a else b)

private theorem restrict_monomial (v : E.obj Line) (i j : ℕ) (a b : MvPolynomial (Fin 1) B) :
    restrictPlane E a b (normValue E v Plane (x₂ ^ i * y₂ ^ j)) =
      normValue E v Line (a ^ i * b ^ j) := by
  rw [restrictPlane, act_normValue, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private theorem restrict_sum (v : E.obj Line) (a b : B) (x y : MvPolynomial (Fin 1) B) :
    restrictPlane E x y (normValue E v Plane (C a * x₂ + C b * y₂)) =
      normValue E v Line (C a * x + C b * y) := by
  rw [restrictPlane, act_normValue, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
    MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

private theorem act_line_mul (v : E.obj Line) (f : MvPolynomial (Fin 1) B) (a : B) :
    evalLine E Line f (normValue E v Line (C a * x₁)) = normValue E v Line (C a * f) := by
  rw [evalLine, act_normValue, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq]

private theorem act_line_pow (v : E.obj Line) (f : MvPolynomial (Fin 1) B) (n : ℕ) :
    evalLine E Line f (normValue E v Line (x₁ ^ n)) = normValue E v Line (f ^ n) := by
  rw [evalLine, act_normValue, map_pow, MvPolynomial.aeval_X]

private theorem extract_polynomial_functor (h : T) [IsHausdorff (Ideal.span {h}) T]
    (v : E.obj Line)
    (line : AdicBasis ℕ (Ideal.span {h}) (E.obj Line))
    (plane : AdicBasis (ℕ × ℕ) (Ideal.span {h}) (E.obj Plane))
    (hl : ∀ n, line.b n = normValue E v Line (x₁ ^ n))
    (hp : ∀ i j, plane.b (i,j) = normValue E v Plane (x₂ ^ i * y₂ ^ j)) :
    ∃ lam : B →+* T, ∀ a, lam a = line.coord 1 (normValue E v Line (C a * x₁)) := by
  let scaled (a : B) := evalLine E Line (C a * x₁)
  let powered (n : ℕ) := evalLine E Line (x₁ ^ n)
  have hs (a : B) : scaled a (line.b 1) = normValue E v Line (C a * x₁) := by
    rw [hl, act_line_pow, pow_one]
  have h₁ : line.b 1 = normValue E v Line x₁ := by rw [hl, pow_one]
  suffices ∃ lam : B →+* T, ∀ a, lam a = line.coord 1 (scaled a (line.b 1)) by
    simpa only [hs] using this
  refine extract_from_coefficients line plane scaled powered (restrictPlane E x₁ 0)
    (restrictPlane E 0 x₁) (restrictPlane E x₁ x₁)
    (fun a b ↦ normValue E v Plane (C a * x₂ + C b * y₂)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs, map_zero, zero_mul, normValue_zero]
  · rw [hs, map_one, one_mul, h₁]
  · intro a b
    rw [hs, hs, act_line_mul, map_mul, mul_comm (C a) (C b), mul_assoc]
  · intro n m
    rw [hl, act_line_pow, hl, pow_mul]
  · intro a n
    rw [hl, act_line_pow, hs, act_line_mul, mul_pow, map_pow]
  · intro i j
    rw [hp, restrict_monomial]
    by_cases hj : j = 0
    · rw [hj, pow_zero, mul_one, ite_eq_left rfl, hl]
    · rw [zero_pow hj, mul_zero, normValue_zero, ite_eq_right hj]
  · intro i j
    rw [hp, restrict_monomial]
    by_cases hi : i = 0
    · rw [hi, pow_zero, one_mul, ite_eq_left rfl, hl]
    · rw [zero_pow hi, zero_mul, normValue_zero, ite_eq_right hi]
  · intro i j
    rw [hp, restrict_monomial, hl, pow_add]
  · intro a b
    rw [restrict_sum, mul_zero, add_zero, hs]
  · intro a b
    rw [restrict_sum, mul_zero, zero_add, hs]
  · intro a b
    rw [restrict_sum, hs, map_add, add_mul]

-- This is the module-theoretic content of (III.4.1.3.1), with the p-divisible
-- monomials indexed by their exponents divided by p.
private theorem frobenius_of_polynomial_fibre (h : T)
    [IsAdicComplete (Ideal.span {h}) T]
    [IsAdicComplete (Ideal.span {h}) (E.obj Line)]
    [IsAdicComplete (Ideal.span {h}) (E.obj Plane)]
    (hr₁ : IsSMulRegular (E.obj Line) h) (hr₂ : IsSMulRegular (E.obj Plane) h)
    (hs : Function.Surjective (algebraMap T A))
    (hk : RingHom.ker (algebraMap T A) = Ideal.span {h})
    (ρ : E.obj Line →ₗ[T] (ℕ →₀ A)) (σ : E.obj Plane →ₗ[T] ((ℕ × ℕ) →₀ A))
    (kρ : ∀ x, ρ x = 0 ↔ x ∈ (Ideal.span {h} • ⊤ : Submodule T (E.obj Line)))
    (kσ : ∀ x, σ x = 0 ↔ x ∈ (Ideal.span {h} • ⊤ : Submodule T (E.obj Plane)))
    (v : E.obj Line) (p : ℕ) (ι : B →+* T)
    (hl : ∀ n : ℕ, ρ (normValue E v Line (x₁ ^ n)) = Finsupp.single n 1)
    (hp : ∀ i j : ℕ, σ (normValue E v Plane (x₂ ^ i * y₂ ^ j)) = Finsupp.single (i,j) 1)
    (ha : ∀ a : B, ρ (normValue E v Line (C a * x₁)) 1 = algebraMap T A (ι a ^ p)) :
    ∃ lam : B →+* T, ∀ a, lam a - ι a ^ p ∈ Ideal.span {h} := by
  obtain ⟨line, he⟩ := basis_of_fibre h hr₁ hs hk ρ kρ
    (fun n : ℕ ↦ normValue E v Line (x₁ ^ n)) hl
  obtain ⟨plane, he'⟩ := basis_of_fibre h hr₂ hs hk σ kσ
    (fun ij : ℕ × ℕ ↦ normValue E v Plane (x₂ ^ ij.1 * y₂ ^ ij.2))
    (fun ij ↦ hp ij.1 ij.2)
  obtain ⟨lam, hlam⟩ := extract_polynomial_functor E h v line plane (congrFun he)
    (fun i j ↦ congrFun he' (i,j))
  refine ⟨lam, fun a ↦ hk.le ?_⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hlam]
  exact (coord_residue hk ρ kρ line (fun n ↦ by rw [he]; exact hl n) _ 1).trans (ha a)

end Substitutions
section PolynomialZero

universe u
variable {B : Type u} [CommRing B]

private theorem deRhamMap_zero_apply {d e : ℕ}
    (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B)
    (x : (KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin d) B)).X 0) :
    exteriorPower.zeroEquiv _ _
      ((deRhamComplexAlgHom φ).f 0 x) =
    φ (exteriorPower.zeroEquiv _ _ x) := by
  let P := MvPolynomial (Fin d) B
  let Q := MvPolynomial (Fin e) B
  let : Algebra P Q := φ.toRingHom.toAlgebra
  let : IsScalarTower B P Q := IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  let eP := exteriorPower.zeroEquiv P (KaehlerDifferential B P)
  let eQ := exteriorPower.zeroEquiv Q (KaehlerDifferential B Q)
  change eQ (KaehlerDifferential.mapExteriorPower B P Q 0 x) = φ (eP x)
  obtain ⟨a, rfl⟩ := eP.symm.surjective x
  have h : eP.symm a = a • exteriorPower.ιMulti P 0 (fun i ↦ Fin.elim0 i) := by
    apply eP.injective
    rw [eP.apply_symm_apply, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  rw [h, map_smul, KaehlerDifferential.mapExteriorPower_ιMulti]
  rw [← IsScalarTower.algebraMap_smul Q a, map_smul, map_smul,
    exteriorPower.zeroEquiv_ιMulti, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one]
  rfl

end PolynomialZero
section GlobalFibre

universe u

variable {B : Type u} [CommRing B] (s : PowerSeries B)

local notation "J" => Ideal.span (Singleton.singleton s : Set (PowerSeries B))
local notation "I" => Ideal.span (Singleton.singleton s.constantCoeff : Set B)
local notation "q" => Ideal.Quotient.mk J
local notation "b" => Ideal.Quotient.mk I

private def fibreConstantCoeff : (PowerSeries B ⧸ J) →+* (B ⧸ I) :=
  Ideal.Quotient.lift J ((b).comp PowerSeries.constantCoeff) (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

private theorem fibreConstantCoeff_comp :
    (fibreConstantCoeff s).comp q = (b).comp PowerSeries.constantCoeff := by
  exact Ideal.Quotient.lift_comp_mk J ((b).comp PowerSeries.constantCoeff) _

private theorem fibreConstantCoeff_ker :
    RingHom.ker (fibreConstantCoeff s) = Ideal.span {q PowerSeries.X} := by
  ext y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hq (z : PowerSeries B) :
      fibreConstantCoeff s (q z) = b (PowerSeries.constantCoeff z) :=
    RingHom.congr_fun (fibreConstantCoeff_comp s) z
  rw [RingHom.mem_ker, hq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hz : PowerSeries.constantCoeff (a - s * PowerSeries.C c) = 0 := by
      rw [map_sub, map_mul, PowerSeries.constantCoeff_C, hc, sub_self]
    obtain ⟨z, hz⟩ := PowerSeries.X_dvd_iff.mpr hz
    have h := congrArg q hz
    have hs : q s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_mul, hs, zero_mul, sub_zero, map_mul] at h
    exact ⟨q z, h⟩
  · rintro ⟨z, hz⟩
    have h := congrArg (fibreConstantCoeff s) hz
    rw [map_mul, hq, hq, PowerSeries.constantCoeff_X, map_zero, zero_mul] at h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

open CategoryTheory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

private def fibreComparison :
    (totalDerivedExtensionScalars.{u,u,0} q).functor ⋙
      (totalDerivedExtensionScalars.{u,u,0} (fibreConstantCoeff s)).functor ≅
    derivedModH B ⋙ (totalDerivedExtensionScalars.{u,u,0} b).functor :=
  totalDerivedExtensionScalarsComp q (fibreConstantCoeff s) ≪≫
    eqToIso (congrArg (fun f ↦ (totalDerivedExtensionScalars.{u,u,0} f).functor)
      (fibreConstantCoeff_comp s)) ≪≫
    (totalDerivedExtensionScalarsComp PowerSeries.constantCoeff b).symm

private def globalFibreFunctorComparison
    (C : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B)))
    (e : C ⋙ derivedModH B ≅ SmallPolynomialAlg.incl B ⋙ deRhamDerivedPolynomialFunctor B) :
    (C ⋙ (totalDerivedExtensionScalars.{u,u,0} q).functor) ⋙
        (totalDerivedExtensionScalars.{u,u,0} (fibreConstantCoeff s)).functor ≅
    (SmallPolynomialAlg.incl B ⋙ deRhamDerivedPolynomialFunctor B) ⋙
        (totalDerivedExtensionScalars.{u,u,0} b).functor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft C (fibreComparison s) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _

private def polynomialH0
    (D : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B))) :
    SmallPolynomialAlg B ⥤ ModuleCat.{u} (PowerSeries B ⧸ J) :=
  D ⋙ (totalDerivedExtensionScalars.{u,u,0} q).functor ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} (PowerSeries B ⧸ J)) 0

local notation "Line" => (SmallPolynomialAlg.mk (B := B) 1)
local notation "Plane" => (SmallPolynomialAlg.mk (B := B) 2)
local notation "x₁" => (MvPolynomial.X (R := B) (0 : Fin 1))
local notation "x₂" => (MvPolynomial.X (R := B) (0 : Fin 2))
local notation "y₂" => (MvPolynomial.X (R := B) (1 : Fin 2))

private def polynomialH0Residue
    (D : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B))) (p : ℕ) : Prop :=
  let T := PowerSeries B ⧸ J
  let A := B ⧸ I
  letI : Algebra T A := (fibreConstantCoeff s).toAlgebra
  let E := polynomialH0 s D
  let h := q PowerSeries.X
  let K := Ideal.span {h}
  ∃ (ρ : E.obj Line →ₗ[T] (ℕ →₀ A)) (σ : E.obj Plane →ₗ[T] ((ℕ × ℕ) →₀ A))
    (v : E.obj Line),
    (∀ x, ρ x = 0 ↔ x ∈ (K • ⊤ : Submodule T (E.obj Line))) ∧
    (∀ x, σ x = 0 ↔ x ∈ (K • ⊤ : Submodule T (E.obj Plane))) ∧
    (∀ n : ℕ, ρ (normValue E v Line (x₁ ^ n)) = Finsupp.single n 1) ∧
    (∀ i j : ℕ, σ (normValue E v Plane (x₂ ^ i * y₂ ^ j)) = Finsupp.single (i,j) 1) ∧
    (∀ a : B, ρ (normValue E v Line (MvPolynomial.C a * x₁)) 1 = b (a ^ p))

private def ordinaryFibre :
    SmallPolynomialAlg B ⥤ ModuleCat.{u} (PowerSeries B ⧸ J) :=
  (SmallPolynomialAlg.incl B ⋙ deRhamDerivedPolynomialFunctor B) ⋙
    (totalDerivedExtensionScalars.{u,u,0} b).functor ⋙
    (ModuleCat.restrictScalars.{u} (fibreConstantCoeff s)).mapDerivedCategory ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} (PowerSeries B ⧸ J)) 0

section OrdinaryComparison
open CategoryTheory.Limits HomologicalComplex
local notation "T" => PowerSeries B ⧸ J
local notation "A" => B ⧸ I
local notation "E" => ModuleCat.extendScalars b
local notation "U" => ModuleCat.restrictScalars (fibreConstantCoeff s)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "K" => SmallPolynomialAlg.incl B ⋙ deRhamPolynomialFunctor B

private def ordinaryCochains : SmallPolynomialAlg B ⥤ CochainComplex (ModuleCat.{u} T) ℕ :=
  K ⋙ (E).mapHomologicalComplex (ComplexShape.up ℕ) ⋙ (U).mapHomologicalComplex (ComplexShape.up ℕ)

private def ordinaryComparison (P : SmallPolynomialAlg B) :
    (ordinaryFibre s).obj P ≅ ((ordinaryCochains s).obj P).homology 0 := by
  let D := totalDerivedExtensionScalars.{u,u,0} b
  let L := (K).obj P
  let L₀ := L.extend ι
  let L₁ := ((E).mapHomologicalComplex (ComplexShape.up ℤ)).obj L₀
  let L₂ := ((U).mapHomologicalComplex (ComplexShape.up ℤ)).obj L₁
  let L₃ := ((E).mapHomologicalComplex (ComplexShape.up ℕ)).obj L
  let L₄ := (ordinaryCochains s).obj P
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0
  have : Algebra.Smooth B (MvPolynomial (Fin P.dim.val) B) := inferInstance
  have hflat : CochainComplex.KFlat.{u,u} L₀ :=
    Masullo.ADIV.PrimeComparison.deRhamComplex_kFlat B (MvPolynomial (Fin P.dim.val) B)
  have hIso : IsIso (D.comparison.app L₀) := D.comparison_isIso_of_kFlat _ hflat
  let : (ModuleCat.extendScalars.{u,u,u} b).Additive := (ModuleCat.extendRestrictScalarsAdj b).left_adjoint_additive
  exact H.mapIso ((U).mapDerivedCategory.mapIso (@asIso _ _ _ _ (D.comparison.app L₀) hIso)) ≪≫
    H.mapIso ((U).mapDerivedCategoryFactors.app L₁) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} T) 0).app L₂ ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} T) (ComplexShape.up ℤ) 0).mapIso
      (((U).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (HomologicalComplex.mapHomologicalComplexExtendIso E L ι).symm ≪≫
        (HomologicalComplex.mapHomologicalComplexExtendIso U L₃ ι).symm) ≪≫
    L₄.extendHomologyIso ι (j := 0) (j' := (0 : ℤ)) rfl

private theorem ordinaryComparison_naturality {P Q : SmallPolynomialAlg B} (f : P ⟶ Q) :
    (ordinaryFibre s).map f ≫ (ordinaryComparison s Q).hom =
      (ordinaryComparison s P).hom ≫ homologyMap ((ordinaryCochains s).map f) 0 := by
  let D := totalDerivedExtensionScalars.{u,u,0} b
  let E₀ := ModuleCat.extendScalars.{u,u,u} b
  let U₀ := ModuleCat.restrictScalars.{u} (fibreConstantCoeff s)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0
  let Hc := homologyFunctor (ModuleCat.{u} T) (ComplexShape.up ℤ) 0
  let L := (K).obj P
  let L' := (K).obj Q
  let g := (K).map f
  let g₀ := extendMap g ι
  let g₁ := (E₀.mapHomologicalComplex (ComplexShape.up ℤ)).map g₀
  let g₂ := (U₀.mapHomologicalComplex (ComplexShape.up ℤ)).map g₁
  let g₃ := (E₀.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  let g₄ := (U₀.mapHomologicalComplex (ComplexShape.up ℕ)).map g₃
  let : E₀.Additive := (ModuleCat.extendRestrictScalarsAdj b).left_adjoint_additive
  have h₁ := congrArg (fun m ↦ H.map (U₀.mapDerivedCategory.map m))
    (D.comparison.naturality g₀)
  have h₂ := congrArg H.map (U₀.mapDerivedCategoryFactors.hom.naturality g₁)
  have h₃ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} T) 0).hom.naturality g₂
  have h₄ := congrArg (fun m ↦ Hc.map ((U₀.mapHomologicalComplex (ComplexShape.up ℤ)).map m))
    (mapHomologicalComplexExtendIso_inv_naturality E₀ L g ι)
  have h₅ := congrArg Hc.map
    (mapHomologicalComplexExtendIso_inv_naturality U₀ _ g₃ ι)
  have h₆ := extendHomologyIso_hom_naturality g₄ ι (j := 0) (j' := (0 : ℤ)) rfl
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃ h₄ h₅
  dsimp only [ordinaryComparison, ordinaryFibre, ordinaryCochains, deRhamDerivedPolynomialFunctor]
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom,
    Category.assoc, Functor.map_comp]
  erw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅]
  erw [h₆]
  rfl

-- Canonical embedding into the polynomial coefficients of the reduced complex.
private def ordinaryCycleEmbedding (P : SmallPolynomialAlg B) :
    (ordinaryFibre s).obj P ⟶ ((ordinaryCochains s).obj P).X 0 :=
  let L := (ordinaryCochains s).obj P
  (ordinaryComparison s P).hom ≫ L.isoHomologyπ₀.inv ≫ L.iCycles 0

private theorem ordinaryCycleEmbedding_injective (P : SmallPolynomialAlg B) :
    Function.Injective (ordinaryCycleEmbedding s P) := by
  let L := (ordinaryCochains s).obj P
  have : Mono (ordinaryCycleEmbedding s P) := by
    dsimp only [ordinaryCycleEmbedding]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem ordinaryCycleEmbedding_naturality {P Q : SmallPolynomialAlg B} (f : P ⟶ Q) :
    (ordinaryFibre s).map f ≫ ordinaryCycleEmbedding s Q =
      ordinaryCycleEmbedding s P ≫ ((ordinaryCochains s).map f).f 0 := by
  dsimp only [ordinaryCycleEmbedding]
  erw [reassoc_of% (ordinaryComparison_naturality s f),
    CochainComplex.isoHomologyπ₀_inv_naturality_assoc, cyclesMap_i]
  simp only [Category.assoc]

private def ordinaryValue (P : SmallPolynomialAlg B) :
    (ordinaryFibre s).obj P ⟶ (U).obj (ModuleCat.of A (MvPolynomial (Fin P.dim.val) A)) :=
  ordinaryCycleEmbedding s P ≫ (U).map (polynomialDegreeZeroIso b P.dim.val).hom

private theorem ordinaryValue_injective (P : SmallPolynomialAlg B) :
    Function.Injective (ordinaryValue s P) :=
  (ConcreteCategory.bijective_of_isIso ((U).map (polynomialDegreeZeroIso b P.dim.val).hom)).injective.comp
    (ordinaryCycleEmbedding_injective s P)

private theorem ordinaryValue_closed (P : SmallPolynomialAlg B) (x : (ordinaryFibre s).obj P)
    (i : Fin P.dim.val) :
    MvPolynomial.pderiv i (ordinaryValue s P x : MvPolynomial (Fin P.dim.val) A) = 0 := by
  let L := (ordinaryCochains s).obj P
  let y : L.X 0 := ordinaryCycleEmbedding s P x
  have h : L.d 0 1 y = 0 := by
    have hc : ordinaryCycleEmbedding s P ≫ L.d 0 1 = 0 := by
      dsimp only [ordinaryCycleEmbedding]
      rw [Category.assoc, Category.assoc, L.iCycles_d, comp_zero, comp_zero]
    exact congrArg (fun (f : (ordinaryFibre s).obj P ⟶ L.X 1) ↦ f x) hc
  exact quotientPolynomial_closed s.constantCoeff P.dim.val y h i

private theorem ordinaryValue_pow (p : ℕ) (hp : s.constantCoeff = (p : B)) :
    ∃ x : (ordinaryFibre s).obj (SmallPolynomialAlg.mk (B := B) 1),
      (ordinaryValue s ⟨1⟩ x : MvPolynomial (Fin 1) A) = MvPolynomial.X (R := A) (0 : Fin 1) ^ p := by
  let P := SmallPolynomialAlg.mk (B := B) 1
  let L := (ordinaryCochains s).obj P
  let z : L.X 0 := (polynomialDegreeZeroIso b 1).inv (MvPolynomial.X 0 ^ p)
  have hz : L.d 0 1 z = 0 := quotientPolynomial_pow_cycle s.constantCoeff p hp
  have hn : (ComplexShape.up ℕ).next 0 = 1 :=
    (ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 0 1 rfl)
  let cy : (L.sc 0).moduleCatLeftHomologyData.K :=
    ⟨z, show (L.sc 0).g.hom z = 0 from by
      change L.d 0 ((ComplexShape.up ℕ).next 0) z = 0
      rw [hn]
      exact hz⟩
  let w : L.cycles 0 := (L.sc 0).moduleCatCyclesIso.inv cy
  have hw : L.iCycles 0 w = z := by
    change ((L.sc 0).iCycles) ((L.sc 0).moduleCatCyclesIso.inv cy) = z
    exact congrArg (fun f : (L.sc 0).moduleCatLeftHomologyData.K ⟶ (L.sc 0).X₂ ↦ f cy)
      (L.sc 0).moduleCatCyclesIso_inv_iCycles
  let x := (ordinaryComparison s P).inv (L.isoHomologyπ₀.hom w)
  refine ⟨x, ?_⟩
  have h : ordinaryCycleEmbedding s P x = z := by
    change L.iCycles 0 (L.isoHomologyπ₀.inv ((ordinaryComparison s P).hom
      ((ordinaryComparison s P).inv (L.isoHomologyπ₀.hom w)))) = z
    rw [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply, hw]
  change (polynomialDegreeZeroIso b 1).hom (ordinaryCycleEmbedding s P x) = _
  rw [h]
  exact (polynomialDegreeZeroIso b 1).toLinearEquiv.apply_symm_apply _

private theorem mapPolynomial_subst {d e : ℕ}
    (f : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B)
    (x : MvPolynomial (Fin d) B) :
    MvPolynomial.map b (f x) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.map b (f (MvPolynomial.X i))) (MvPolynomial.map b x) := by
  have h : (MvPolynomial.map b).comp f.toRingHom =
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.map b (f (MvPolynomial.X i)))).toRingHom.comp
        (MvPolynomial.map b) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.map b (f (MvPolynomial.C a)) =
        MvPolynomial.aeval _ (MvPolynomial.map b (MvPolynomial.C a))
      rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.map_C,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    · intro i
      change MvPolynomial.map b (f (MvPolynomial.X i)) =
        MvPolynomial.aeval _ (MvPolynomial.map b (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
  exact RingHom.congr_fun h x

private theorem ordinaryValue_naturality {P Q : SmallPolynomialAlg B} (f : MvPolynomial (Fin P.dim.val) B →ₐ[B] MvPolynomial (Fin Q.dim.val) B)
    (x : (ordinaryFibre s).obj P) :
    (ordinaryValue s Q ((ordinaryFibre s).map (X := P) (Y := Q) f x) : MvPolynomial (Fin Q.dim.val) A) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.map b (f (MvPolynomial.X i)))
        (ordinaryValue s P x : MvPolynomial (Fin P.dim.val) A) := by
  let L := (ordinaryCochains s).obj P
  let L' := (ordinaryCochains s).obj Q
  let y : L.X 0 := ordinaryCycleEmbedding s P x
  have hy : ordinaryCycleEmbedding s Q ((ordinaryFibre s).map (X := P) (Y := Q) f x) =
      ((ordinaryCochains s).map (X := P) (Y := Q) f).f 0 y :=
    congrArg (fun m : (ordinaryFibre s).obj P ⟶ L'.X 0 ↦ m x)
      (ordinaryCycleEmbedding_naturality s (P := P) (Q := Q) f)
  change (polynomialDegreeZeroIso b Q.dim.val).hom
      (ordinaryCycleEmbedding s Q ((ordinaryFibre s).map (X := P) (Y := Q) f x)) =
    MvPolynomial.aeval _ ((polynomialDegreeZeroIso b P.dim.val).hom y)
  rw [hy]
  let N := (KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin P.dim.val) B)).X 0
  obtain ⟨z, hz⟩ := polyQuotientUnit_surj s.constantCoeff N y
  change ((1 : A) ⊗ₜ[B,b] z) = y at hz
  let g : MvPolynomial (Fin P.dim.val) B →ₐ[B] MvPolynomial (Fin Q.dim.val) B := f
  change (polynomialDegreeZeroIso b Q.dim.val).hom
        ((ModuleCat.extendScalars.{u,u,u} b).map ((deRhamComplexAlgHom g).f 0) y) =
    MvPolynomial.aeval _ ((polynomialDegreeZeroIso b P.dim.val).hom y)
  erw [← hz, ModuleCat.ExtendScalars.map_tmul, polynomialDegreeZeroIso_tmul,
    polynomialDegreeZeroIso_tmul, deRhamMap_zero_apply]
  exact mapPolynomial_subst s g _

end OrdinaryComparison

private theorem natural_fibre_exact
    (C : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B)))
    (e : C ⋙ derivedModH B ≅ SmallPolynomialAlg.incl B ⋙ deRhamDerivedPolynomialFunctor B)
    (hr : IsRegular (q PowerSeries.X)) :
    ∃ ρ : polynomialH0 s C ⟶ ordinaryFibre s, ∀ P,
      Function.Exact (fun x : (polynomialH0 s C).obj P ↦ q PowerSeries.X • x) (ρ.app P) ∧
      (IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} (PowerSeries B ⧸ J)) 1).obj
        ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj (C.obj P))) (q PowerSeries.X) →
        Function.Surjective (ρ.app P)) := by
  let T := PowerSeries B ⧸ J
  let E := C ⋙ (totalDerivedExtensionScalars.{u,u,0} q).functor
  let u₀ := fibreConstantCoeff s
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0
  let U := (ModuleCat.restrictScalars.{u} u₀).mapDerivedCategory
  let η := fibreDerivedUnit u₀
  let κ := globalFibreFunctorComparison s C e
  let ρ : polynomialH0 s C ⟶ ordinaryFibre s :=
    Functor.whiskerRight (Functor.whiskerLeft E η) H ≫
      Functor.whiskerRight κ.hom (U ⋙ H)
  have hu : Function.Surjective u₀ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨q (PowerSeries.C x), (RingHom.congr_fun (fibreConstantCoeff_comp s)
      (PowerSeries.C x)).trans (congrArg b (PowerSeries.constantCoeff_C x))⟩
  refine ⟨ρ, fun P ↦ ?_⟩
  let f := H.map (η.app (E.obj P))
  let g := H.map (U.map (κ.hom.app P))
  have hg := ConcreteCategory.bijective_of_isIso (H.map (U.map (κ.hom.app P)))
  obtain ⟨hex, hs⟩ := derived_unit_exact u₀ _ hu (fibreConstantCoeff_ker s) hr (E.obj P)
  refine ⟨fun x ↦ ?_, fun hreg ↦ hg.surjective.comp (hs hreg)⟩
  have hz : g (f x) = 0 ↔ f x = 0 :=
    ⟨fun h ↦ hg.injective (h.trans g.hom.map_zero.symm),
      fun h ↦ (congrArg g.hom h).trans g.hom.map_zero⟩
  exact hz.trans (hex x)

private theorem regular_fibre (hs : Function.Injective (fun x : B ↦ s.constantCoeff * x)) :
    IsRegular (q PowerSeries.X) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : q (PowerSeries.X * x) = q (PowerSeries.X * y) := by
    rw [map_mul, map_mul]
    exact hxy
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  rw [← mul_sub] at hd
  obtain ⟨z, hz⟩ := hd
  have hc := congrArg PowerSeries.constantCoeff hz
  rw [map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hc
  obtain ⟨a, ha⟩ := PowerSeries.X_dvd_iff.mpr (hs (hc.symm.trans (mul_zero _).symm))
  rw [ha, mul_left_comm s] at hz
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨a, PowerSeries.X_mul_cancel hz⟩)

private theorem nat_normValue {T : Type u} [CommRing T]
    {E Y : SmallPolynomialAlg B ⥤ ModuleCat.{u} T} (ρ : E ⟶ Y)
    (v : E.obj Line) (P : SmallPolynomialAlg B) (f : MvPolynomial (Fin P.dim.val) B) :
    (ρ.app P).hom (normValue E v P f) = normValue Y ((ρ.app Line).hom v) P f := by
  have h (a : MvPolynomial (Fin P.dim.val) B) :
      (ρ.app P).hom (evalLine E P a v) = evalLine Y P a ((ρ.app Line).hom v) := by
    let ψ : Line ⟶ P := MvPolynomial.aeval fun _ : Fin 1 ↦ a
    exact congrArg (fun m : E.obj Line ⟶ Y.obj P ↦ m v) (ρ.naturality ψ)
  rw [normValue, map_sub, h, h, normValue]

section OrdinaryCoordinates
local notation "T" => PowerSeries B ⧸ J
local notation "A" => B ⧸ I
local notation "U" => ModuleCat.restrictScalars (fibreConstantCoeff s)
private theorem polynomial_closed_coeff {p : ℕ} (hp : p.Prime) (hp0 : (p : A) = 0)
    {d : ℕ} (f : MvPolynomial (Fin d) A) (hf : ∀ i, MvPolynomial.pderiv i f = 0)
    (m : Fin d →₀ ℕ) (i : Fin d) (hi : ¬ p ∣ m i) : f.coeff m = 0 := by
  have hm : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (fun hz ↦ hi (by rw [hz]; exact dvd_zero p))
  let n := m - Finsupp.single i 1
  have hs : n + Finsupp.single i 1 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hm)
  have hn : n i + 1 = m i := by
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using DFunLike.congr_fun hs i
  have h := MvPolynomial.coeff_pderiv (i := i) f n
  rw [hf i, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hs, ← Nat.cast_add_one, hn] at h
  have hc : IsCoprime (p : ℤ) ((m i : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      simpa only [Int.natAbs_natCast] using hp.coprime_iff_not_dvd.mpr hi)
  have hu := hc.map (Int.castRingHom A)
  rw [map_natCast, map_natCast, hp0, isCoprime_zero_left] at hu
  exact hu.mul_right_cancel (h.symm.trans (zero_mul _).symm)

private def ordinaryCoordinates {J' : Type} (P : SmallPolynomialAlg B)
    (e : J' → (Fin P.dim.val →₀ ℕ)) (he : Function.Injective e) :
    letI : Algebra T A := (fibreConstantCoeff s).toAlgebra
    (ordinaryFibre s).obj P →ₗ[T] (J' →₀ A) := by
  letI : Algebra T A := (fibreConstantCoeff s).toAlgebra
  let f : MvPolynomial (Fin P.dim.val) A →ₗ[A] (J' →₀ A) :=
    (Finsupp.lcomapDomain (R := A) e he).comp (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap
  exact (ordinaryValue s P ≫ (U).map (ModuleCat.ofHom f)).hom

private theorem ordinaryCoordinates_apply {J' : Type} (P : SmallPolynomialAlg B)
    (e : J' → (Fin P.dim.val →₀ ℕ)) (he : Function.Injective e)
    (x : (ordinaryFibre s).obj P) (k : J') :
    ordinaryCoordinates s P e he x k = (ordinaryValue s P x : MvPolynomial (Fin P.dim.val) A).coeff (e k) := rfl

private theorem ordinaryCoordinates_injective {J' : Type} (P : SmallPolynomialAlg B)
    (e : J' → (Fin P.dim.val →₀ ℕ)) (he : Function.Injective e) {p : ℕ}
    (hp : p.Prime) (hp0 : (p : A) = 0)
    (hr : ∀ m : Fin P.dim.val →₀ ℕ, (∀ i, p ∣ m i) → ∃ k, e k = m) :
    Function.Injective (ordinaryCoordinates s P e he) := by
  let : Algebra T A := (fibreConstantCoeff s).toAlgebra
  apply (injective_iff_map_eq_zero (ordinaryCoordinates s P e he)).mpr
  intro x hx
  apply ordinaryValue_injective s P
  change (ordinaryValue s P x : MvPolynomial (Fin P.dim.val) A) = ordinaryValue s P 0
  rw [map_zero]
  apply MvPolynomial.ext
  intro m
  change (ordinaryValue s P x : MvPolynomial (Fin P.dim.val) A).coeff m = (0 : A)
  by_cases hm : ∀ i, p ∣ m i
  · obtain ⟨k, rfl⟩ := hr m hm
    simpa only [ordinaryCoordinates_apply, Finsupp.zero_apply] using DFunLike.congr_fun hx k
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    exact polynomial_closed_coeff s hp hp0 _ (ordinaryValue_closed s P x) m i hi

private def lineExponent (p n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 (p * n)
private def planeExponent (p : ℕ) (m : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (p * m.1) + Finsupp.single 1 (p * m.2)

private theorem lineExponent_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (lineExponent p) := by
  intro a₀ b₀ h
  have h' := DFunLike.congr_fun h 0
  simp only [lineExponent, Finsupp.single_eq_same] at h'
  exact Nat.eq_of_mul_eq_mul_left hp.pos h'

private theorem planeExponent_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (planeExponent p) := by
  intro a₀ b₀ h
  have h0 := DFunLike.congr_fun h (0 : Fin 2)
  have h1 := DFunLike.congr_fun h (1 : Fin 2)
  simp only [planeExponent, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0), add_zero] at h0
  simp only [planeExponent, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' (by decide : (0 : Fin 2) ≠ 1), zero_add] at h1
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos h0) (Nat.eq_of_mul_eq_mul_left hp.pos h1)

private theorem lineExponent_range (p : ℕ) (m : Fin 1 →₀ ℕ) (hm : ∀ i, p ∣ m i) :
    ∃ n, lineExponent p n = m := by
  obtain ⟨n, hn⟩ := hm 0
  refine ⟨n, ?_⟩
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i 0, lineExponent, Finsupp.single_eq_same, hn]

private theorem planeExponent_range (p : ℕ) (m : Fin 2 →₀ ℕ) (hm : ∀ i, p ∣ m i) :
    ∃ ij, planeExponent p ij = m := by
  obtain ⟨i, hi⟩ := hm 0
  obtain ⟨j, hj⟩ := hm 1
  refine ⟨(i,j), ?_⟩
  apply Finsupp.ext
  intro k
  fin_cases k
  · change planeExponent p (i,j) 0 = m 0
    simp only [planeExponent, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0), add_zero, hi]
  · change planeExponent p (i,j) 1 = m 1
    simp only [planeExponent, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' (by decide : (0 : Fin 2) ≠ 1), zero_add, hj]

private theorem ordinaryValue_normValue {p : ℕ} (hp : p.Prime) (w : (ordinaryFibre s).obj Line)
    (hw : (ordinaryValue s Line w : MvPolynomial (Fin 1) A)  = MvPolynomial.X (R := A) (0 : Fin 1) ^ p)
    (P : SmallPolynomialAlg B) (f : MvPolynomial (Fin P.dim.val) B) :
    (ordinaryValue s P (normValue (ordinaryFibre s) w P f) : MvPolynomial (Fin P.dim.val) A) =
      MvPolynomial.map b (f ^ p) := by
  have h (g : MvPolynomial (Fin P.dim.val) B) :
      (ordinaryValue s P (evalLine (ordinaryFibre s) P g w) : MvPolynomial (Fin P.dim.val) A) =
        MvPolynomial.map b g ^ p := by
    have hn := ordinaryValue_naturality s (P := Line) (Q := P) (MvPolynomial.aeval fun _ ↦ g) w
    rw [hw, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hn
    exact hn
  rw [normValue, map_sub, h f, h 0, map_zero, zero_pow hp.ne_zero]
  change (MvPolynomial.map b f) ^ p - 0 = MvPolynomial.map b (f ^ p)
  rw [sub_zero, map_pow]

private def ordinaryFibreCoordinates (p : ℕ) : Prop :=
  letI : Algebra T A := (fibreConstantCoeff s).toAlgebra
  let Y := ordinaryFibre s
  ∃ (α : Y.obj Line →ₗ[T] (ℕ →₀ A)) (β : Y.obj Plane →ₗ[T] ((ℕ × ℕ) →₀ A))
    (w : Y.obj Line), Function.Injective α ∧ Function.Injective β ∧
    (∀ n : ℕ, α (normValue Y w Line (x₁ ^ n)) = Finsupp.single n 1) ∧
    (∀ i j : ℕ, β (normValue Y w Plane (x₂ ^ i * y₂ ^ j)) = Finsupp.single (i,j) 1) ∧
    (∀ a : B, α (normValue Y w Line (MvPolynomial.C a * x₁)) 1 = b (a ^ p))

private theorem ordinary_coordinates {p : ℕ} (hp : p.Prime) (hs : s.constantCoeff = (p : B)) :
    ordinaryFibreCoordinates s p := by
  let : Algebra T A := (fibreConstantCoeff s).toAlgebra
  have hp0 : (p : A) = 0 := by
    rw [← map_natCast b, ← hs]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨w, hw⟩ := ordinaryValue_pow s p hs
  let α := ordinaryCoordinates s Line (lineExponent p) (lineExponent_injective hp)
  let β := ordinaryCoordinates s Plane (planeExponent p) (planeExponent_injective hp)
  refine ⟨α, β, w, ordinaryCoordinates_injective s Line _ _ hp hp0 (lineExponent_range p),
    ordinaryCoordinates_injective s Plane _ _ hp hp0 (planeExponent_range p), ?_, ?_, ?_⟩
  · intro n
    ext k
    change ordinaryCoordinates s Line _ _ _ k = _
    rw [ordinaryCoordinates_apply, ordinaryValue_normValue s hp w hw, ← pow_mul, map_pow,
      MvPolynomial.map_X, MvPolynomial.X_pow_eq_monomial]
    rw [MvPolynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : k = n
    · subst k
      rw [lineExponent, mul_comm n p, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right]
      intro he
      apply h
      exact lineExponent_injective hp (by simpa only [lineExponent, mul_comm n p] using he.symm)
  · intro i j
    ext k
    change ordinaryCoordinates s Plane _ _ _ k = _
    rw [ordinaryCoordinates_apply, ordinaryValue_normValue s hp w hw, mul_pow, ← pow_mul, ← pow_mul,
      map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : k = (i,j)
    · subst k
      rw [planeExponent, mul_comm i p, mul_comm j p, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right]
      intro he
      apply h
      exact planeExponent_injective hp (by simpa only [planeExponent, mul_comm i p, mul_comm j p] using he.symm)
  · intro a
    change ordinaryCoordinates s Line _ _ _ 1 = _
    rw [ordinaryCoordinates_apply, ordinaryValue_normValue s hp w hw, mul_pow, map_mul, map_pow,
      map_pow, MvPolynomial.map_C, MvPolynomial.map_X, ← map_pow,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      lineExponent, mul_one, ite_eq_left rfl, mul_one, map_pow]

end OrdinaryCoordinates

private theorem kernel_from_exact {T V : Type u} [CommRing T] [AddCommGroup V] [Module T V]
    (h : T) {Y Z : ModuleCat.{u} T} (f : Y ⟶ Z)
    (hf : Function.Exact (fun x : Y ↦ h • x) f)
    (g : Z →ₗ[T] V) (hg : Function.Injective g) (x : Y) :
    g.comp f.hom x = 0 ↔ x ∈ (Ideal.span {h} • ⊤ : Submodule T Y) := by
  have hz : g (f x) = 0 ↔ f x = 0 :=
    ⟨fun e ↦ hg (e.trans g.map_zero.symm), fun e ↦ by rw [e, map_zero]⟩
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  exact hz.trans (hf x)

private theorem residue_from_ordinary
    (C : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B)))
    (e : C ⋙ derivedModH B ≅ SmallPolynomialAlg.incl B ⋙ deRhamDerivedPolynomialFunctor B)
    (hs : Function.Injective (fun x : B ↦ s.constantCoeff * x))
    (h₁ : IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{u} (PowerSeries B ⧸ J)) 1).obj
      ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj (C.obj Line))) (q PowerSeries.X))
    (p : ℕ) (ho : ordinaryFibreCoordinates s p) : polynomialH0Residue s C p := by
  let T := PowerSeries B ⧸ J
  let A := B ⧸ I
  let : Algebra T A := (fibreConstantCoeff s).toAlgebra
  obtain ⟨ρ, hρ⟩ := natural_fibre_exact s C e (regular_fibre s hs)
  obtain ⟨α, β, w, hα, hβ, hl, hp, ha⟩ := ho
  obtain ⟨v, hv⟩ := (hρ Line).2 h₁ w
  have hv' : (ρ.app Line).hom v = w := hv
  refine ⟨α.comp (ρ.app Line).hom, β.comp (ρ.app Plane).hom, v,
    kernel_from_exact _ _ (hρ Line).1 α hα, kernel_from_exact _ _ (hρ Plane).1 β hβ, ?_, ?_, ?_⟩
  · intro n
    rw [LinearMap.comp_apply, nat_normValue, hv', hl]
  · intro i j
    rw [LinearMap.comp_apply, nat_normValue, hv', hp]
  · intro a
    rw [LinearMap.comp_apply, nat_normValue, hv', ha]

private def polynomialH0Fibre
    (D : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B))) (p : ℕ) : Prop :=
  let T := PowerSeries B ⧸ J
  let A := B ⧸ I
  letI : Algebra T A := (fibreConstantCoeff s).toAlgebra
  let E := polynomialH0 s D
  let h := q PowerSeries.X
  let K := Ideal.span {h}
  IsAdicComplete K (E.obj Line) ∧ IsAdicComplete K (E.obj Plane) ∧
  IsSMulRegular (E.obj Line) h ∧ IsSMulRegular (E.obj Plane) h ∧
  ∃ (ρ : E.obj Line →ₗ[T] (ℕ →₀ A)) (σ : E.obj Plane →ₗ[T] ((ℕ × ℕ) →₀ A))
    (v : E.obj Line),
    (∀ x, ρ x = 0 ↔ x ∈ (K • ⊤ : Submodule T (E.obj Line))) ∧
    (∀ x, σ x = 0 ↔ x ∈ (K • ⊤ : Submodule T (E.obj Plane))) ∧
    (∀ n : ℕ, ρ (normValue E v Line (x₁ ^ n)) = Finsupp.single n 1) ∧
    (∀ i j : ℕ, σ (normValue E v Plane (x₂ ^ i * y₂ ^ j)) = Finsupp.single (i,j) 1) ∧
    (∀ a : B, ρ (normValue E v Line (MvPolynomial.C a * x₁)) 1 = b (a ^ p))

private theorem lift_of_polynomialH0Fibre
    (D : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B))) (p : ℕ)
    (hs : Function.Injective fun x : B ↦ s.constantCoeff * x)
    (hD : polynomialH0Fibre s D p) :
    ∃ lam : B →+* (PowerSeries B ⧸ J), ∀ a : B,
      lam a - q (PowerSeries.C a) ^ p ∈ Ideal.span {q PowerSeries.X} := by
  let T := PowerSeries B ⧸ J
  let A := B ⧸ I
  let : Algebra T A := (fibreConstantCoeff s).toAlgebra
  let E := polynomialH0 s D
  let h := q PowerSeries.X
  let : IsAdicComplete (Ideal.span {h}) T := complete_mod_series s hs
  obtain ⟨hc₁, hc₂, hr₁, hr₂, ρ, σ, v, kρ, kσ, hl, hp, ha⟩ := hD
  have hq (z : PowerSeries B) : algebraMap T A (q z) = b (PowerSeries.constantCoeff z) :=
    RingHom.congr_fun (fibreConstantCoeff_comp s) z
  have surj : Function.Surjective (algebraMap T A) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨q (PowerSeries.C a), by rw [hq, PowerSeries.constantCoeff_C]⟩
  refine frobenius_of_polynomial_fibre E h hr₁ hr₂ surj (fibreConstantCoeff_ker s) ρ σ
    kρ kσ v p ((q).comp PowerSeries.C) hl hp ?_
  intro a
  rw [ha, RingHom.comp_apply, map_pow (algebraMap T A), hq, PowerSeries.constantCoeff_C, map_pow]

private theorem local_lift_of_polynomialH0Fibre
    (D : SmallPolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries B))) (p : ℕ)
    (hs : Function.Injective fun x : B ↦ s.constantCoeff * x)
    (hD : polynomialH0Fibre s D p) {V : Type*} [CommRing V] (i : B →+* V) :
    let L := Ideal.span {PowerSeries.map i s}
    let π := Ideal.Quotient.mk L
    ∃ lam : B →+* PowerSeries V ⧸ L, ∀ a : B,
      lam a - π (PowerSeries.C (i a)) ^ p ∈ Ideal.span {π PowerSeries.X} := by
  let L := Ideal.span {PowerSeries.map i s}
  let π := Ideal.Quotient.mk L
  let μ := π.comp (PowerSeries.map i)
  have hμ : J ≤ RingHom.ker μ := by
    have hz : μ s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (PowerSeries.map i s))
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [RingHom.mem_ker, map_mul, hz, zero_mul]
  let e := Ideal.Quotient.lift J μ hμ
  have he (a : PowerSeries B) : e (q a) = π (PowerSeries.map i a) :=
    RingHom.congr_fun (Ideal.Quotient.lift_comp_mk J μ hμ) a
  obtain ⟨lam, hlam⟩ := lift_of_polynomialH0Fibre s D p hs hD
  refine ⟨e.comp lam, fun a ↦ Ideal.mem_span_singleton.mpr ?_⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hlam a)
  have ht := congrArg e hz
  rw [map_sub, map_pow, he, PowerSeries.map_C, map_mul, he, PowerSeries.map_X] at ht
  exact ⟨e z, ht⟩

end GlobalFibre

section LocalApplication
open CategoryTheory NumberField IsDedekindDomain
attribute [local instance] HasDerivedCategory.standard
universe u
variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem local_frobenius_of_fibre
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (_s : LocalGround g v w)
    (C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))))
    (hD : polynomialH0Fibre (M.intQuotient (residueChar v : ℤ)) C (residueChar v)) :
    let Vw := w.adicCompletionIntegers H
    let Dw := PowerSeries Vw
    let I : Ideal Dw := Ideal.span {localDiscMap w (M.intQuotient (residueChar v : ℤ))}
    let qT : Dw →+* Dw ⧸ I := Ideal.Quotient.mk I
    ∃ lam : 𝓞 H →+* Dw ⧸ I,
      ∀ a : 𝓞 H,
        lam a - qT (PowerSeries.C (algebraMap (𝓞 H) Vw a)) ^ residueChar v ∈
          Ideal.span ({qT PowerSeries.X} : Set (Dw ⧸ I)) := by
  apply local_lift_of_polynomialH0Fibre _ C (residueChar v) _ hD
    (algebraMap (𝓞 H) (w.adicCompletionIntegers H))
  intro x y he
  apply mul_left_cancel₀ _ he
  simpa only [M.intQuotient_constantCoeff, Int.cast_natCast, Nat.cast_ne_zero]
    using (residueChar_prime v).ne_zero

private theorem local_frobenius_of_residue
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))))
    (hval : ∀ P : SmallPolynomialAlg (𝓞 H),
      Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim.val)))
    (hD : polynomialH0Residue (M.intQuotient (residueChar v : ℤ)) C (residueChar v)) :
    let Vw := w.adicCompletionIntegers H
    let Dw := PowerSeries Vw
    let I : Ideal Dw := Ideal.span {localDiscMap w (M.intQuotient (residueChar v : ℤ))}
    let qT : Dw →+* Dw ⧸ I := Ideal.Quotient.mk I
    ∃ lam : 𝓞 H →+* Dw ⧸ I,
      ∀ a : 𝓞 H,
        lam a - qT (PowerSeries.C (algebraMap (𝓞 H) Vw a)) ^ residueChar v ∈
          Ideal.span ({qT PowerSeries.X} : Set (Dw ⧸ I)) := by
  obtain ⟨hc₁, hr₁⟩ := polynomialH0_complete_regular M C hval _ (residueChar_prime v) ⟨1⟩
  obtain ⟨hc₂, hr₂⟩ := polynomialH0_complete_regular M C hval _ (residueChar_prime v) ⟨2⟩
  exact local_frobenius_of_fibre M s C ⟨hc₁, hc₂, hr₁, hr₂, hD⟩

open CochainComplex.DerivedExtensionScalars
private theorem local_frobenius_of_ordinary
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))))
    (hval : ∀ P : SmallPolynomialAlg (𝓞 H),
      Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim.val)))
    (hred : Nonempty (C ⋙ derivedModH (𝓞 H) ≅
      SmallPolynomialAlg.incl (𝓞 H) ⋙ deRhamDerivedPolynomialFunctor (𝓞 H)))
    (hD : ordinaryFibreCoordinates (M.intQuotient (residueChar v : ℤ)) (residueChar v)) :
    let Vw := w.adicCompletionIntegers H
    let Dw := PowerSeries Vw
    let I : Ideal Dw := Ideal.span {localDiscMap w (M.intQuotient (residueChar v : ℤ))}
    let qT : Dw →+* Dw ⧸ I := Ideal.Quotient.mk I
    ∃ lam : 𝓞 H →+* Dw ⧸ I,
      ∀ a : 𝓞 H,
        lam a - qT (PowerSeries.C (algebraMap (𝓞 H) Vw a)) ^ residueChar v ∈
          Ideal.span ({qT PowerSeries.X} : Set (Dw ⧸ I)) := by
  apply local_frobenius_of_residue M s C hval
  refine residue_from_ordinary _ C hred.some ?_ (lineH1_regular M C hval _ (residueChar_prime v)) _ hD
  intro x y h
  apply mul_left_cancel₀ _ h
  simpa only [M.intQuotient_constantCoeff, Int.cast_natCast, Nat.cast_ne_zero]
    using (residueChar_prime v).ne_zero

end LocalApplication

end FrobeniusLiftProof

section ObstructionToFunctoriality

universe u

variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.1.3, (III.4.1.3.2), pp. 308–309. Any functor
`C : SmallPolynomialAlg B ⥤ D(S)` (on the point, line, and plane) whose values are isomorphic to
`C_{G,g}(P_d)` and whose derived reduction modulo `h` is naturally isomorphic to ordinary de Rham
forces, at every finite place `w ∣ v` of `H`, a unital ring homomorphism
`λ : B → T = V_w⟦h⟧ / (s_p)` satisfying `λ(a) ≡ a^p (mod h)`. -/
theorem IntegralModel.exists_frobeniusLift_of_functorial_formalGroupDerivative
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))))
    (hval : ∀ P : SmallPolynomialAlg (𝓞 H),
      Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim.val)))
    (hred : Nonempty (C ⋙ derivedModH (𝓞 H) ≅
      SmallPolynomialAlg.incl (𝓞 H) ⋙ deRhamDerivedPolynomialFunctor (𝓞 H))) :
    let Vw := w.adicCompletionIntegers H
    let Dw := PowerSeries Vw
    let I : Ideal Dw := Ideal.span {localDiscMap w (M.intQuotient (residueChar v : ℤ))}
    let qT : Dw →+* Dw ⧸ I := Ideal.Quotient.mk I
    ∃ lam : 𝓞 H →+* Dw ⧸ I,
      ∀ a : 𝓞 H,
        lam a - qT (PowerSeries.C (algebraMap (𝓞 H) Vw a)) ^ residueChar v ∈
          Ideal.span ({qT PowerSeries.X} : Set (Dw ⧸ I)) := by
  exact local_frobenius_of_ordinary M s C hval hred
    (ordinary_coordinates _ (residueChar_prime v) (by
      rw [M.intQuotient_constantCoeff, Int.cast_natCast]))

section RamifiedLift

open scoped ENat

-- Work with the full division product in place of adjoining roots of its first two factors.
-- If A represents the image of π, the relation p = π^e b bounds the order of A modulo π
-- from below. The strict inequality below forces A ≡ C(π) Y modulo the first factor with
-- π dividing Y(0). Cancelling C(π)^e in the relation modulo that factor then forces π ∣ b.
private theorem divisionDegrees_sum_gt {Q e : ℕ} (hQ : 1 < Q) (he : 2 ≤ e) :
    e * (Q - 1) < ∑ j ∈ Finset.Icc 1 e, Q ^ (j - 1) * (Q - 1) := by
  have hcard : (Finset.Icc 1 e).card = e := by rw [Nat.card_Icc]; omega
  calc
    _ = ∑ _j ∈ Finset.Icc 1 e, (Q - 1) := by rw [Finset.sum_const, hcard, smul_eq_mul]
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro j _
        exact Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < Q) _)
      · refine ⟨2, Finset.mem_Icc.mpr ⟨by decide, he⟩, ?_⟩
        rw [show 2 - 1 = (1 : ℕ) from rfl, pow_one]
        exact lt_mul_of_one_lt_left (by omega) hQ

-- Reduction of all the factors forces the order strictly above the first degree.
private theorem residue_order_gt_first {k : Type*} [CommRing k] [IsDomain k] {e m N : ℕ}
    {A U : PowerSeries k} (hlt : e * m < N) (hu : IsUnit U)
    (hd : PowerSeries.X ^ N ∣ A ^ e * U) : (m : ℕ∞) < A.order := by
  obtain ⟨z, hz⟩ := hd
  have ho := congrArg PowerSeries.order hz
  rw [PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit hu, add_zero,
    PowerSeries.order_pow, PowerSeries.order_mul, PowerSeries.order_X_pow] at ho
  by_contra! h
  have hle : (N : ℕ∞) ≤ e • (m : ℕ∞) := calc
    _ ≤ (N : ℕ∞) + z.order := le_self_add
    _ = e • A.order := ho.symm
    _ ≤ _ := by rw [nsmul_eq_mul, nsmul_eq_mul]; exact mul_le_mul_right h _
  rw [nsmul_eq_mul, ← Nat.cast_mul] at hle
  exact hlt.not_ge (Nat.cast_le.mp hle)

variable {V : Type*} [CommRing V] [IsDomain V]

private theorem cancel_prime_pow_dvd {A : Type*} [CommRing A] [IsDomain A]
    {r d z : A} (hr : Prime r) (hd : ¬r ∣ d) {e : ℕ} (h : d ∣ r ^ e * z) : d ∣ z := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := hr.pow_dvd_of_dvd_mul_left e hd (show r ^ e ∣ d * b from ⟨z, hb.symm⟩)
  rw [hc, mul_left_comm d] at hb
  exact ⟨c, mul_left_cancel₀ (pow_ne_zero _ hr.ne_zero) hb⟩

-- Modulo the first factor, A is a multiple of C π by a series of nonunit constant term.
private theorem lift_multiple_on_first {π : V} (hπ : Prime π)
    {D A : PowerSeries V} {p m : ℕ} (hp : 2 ≤ p) (ha : A.constantCoeff = π ^ p)
    (hd : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) D = PowerSeries.X ^ m)
    (ho : (m : ℕ∞) < (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) A).order) :
    ∃ Y : PowerSeries V, π ∣ Y.constantCoeff ∧ D ∣ A - PowerSeries.C π * Y := by
  let q := Ideal.Quotient.mk (Ideal.span {π})
  have hdiv : PowerSeries.X ^ (m+1) ∣ PowerSeries.map q A := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    exact PowerSeries.coeff_of_lt_order j
      (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)) ho)
  obtain ⟨z, hz⟩ := hdiv
  obtain ⟨Z, rfl⟩ := PowerSeries.map_surjective q Ideal.Quotient.mk_surjective z
  have hm : PowerSeries.C π ∣ A - D * (PowerSeries.X * Z) := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub, map_mul, hd, map_mul,
      PowerSeries.map_X, hz, pow_succ, mul_assoc, sub_self]
  obtain ⟨Y, hY⟩ := hm
  refine ⟨Y, ?_, PowerSeries.X * Z, by rw [← hY, sub_sub_cancel]⟩
  have hc := congrArg PowerSeries.constantCoeff hY
  rw [map_sub, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, mul_zero, sub_zero,
    ha, map_mul, PowerSeries.constantCoeff_C] at hc
  obtain ⟨t, ht⟩ := pow_dvd_pow π hp
  rw [ht, pow_two, mul_assoc] at hc
  exact ⟨t, (mul_left_cancel₀ hπ.ne_zero hc).symm⟩

private theorem first_division_contradiction {π b : V} (hπ : Prime π) (hb : IsUnit b)
    {A U D : PowerSeries V} {e m p : ℕ} (he : 0 < e) (hp : 2 ≤ p)
    (ha : A.constantCoeff = π ^ p) (hd₀ : π ∣ D.constantCoeff)
    (hd : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) D = PowerSeries.X ^ m)
    (ho : (m : ℕ∞) < (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) A).order)
    (h : D ∣ A ^ e * U - PowerSeries.C (π ^ e * b)) : False := by
  have : (Ideal.span ({π} : Set V)).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  obtain ⟨Y, hy, hdY⟩ := lift_multiple_on_first hπ hp ha hd ho
  have hpow := (hdY.trans (sub_dvd_pow_sub_pow A (PowerSeries.C π * Y) e)).mul_right U
  have hD : D ∣ PowerSeries.C π ^ e * (Y ^ e * U - PowerSeries.C b) := by
    rw [map_mul, map_pow] at h
    rw [sub_mul, mul_pow] at hpow
    rw [mul_sub, ← mul_assoc]
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h hpow
  have hnd : ¬ PowerSeries.C π ∣ D := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, hd]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  have hz := map_dvd PowerSeries.constantCoeff
    (cancel_prime_pow_dvd (PowerSeries.prime_C_iff.mpr hπ) hnd hD)
  rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C] at hz
  have hdiv := (hy.pow he.ne').mul_right U.constantCoeff
  exact hπ.not_isUnit (isUnit_of_dvd_unit ((dvd_sub_right hdiv).mp (hd₀.trans hz)) hb)

private theorem division_product_contradiction {π b : V} (hπ : Prime π) (hb : IsUnit b)
    {A U : PowerSeries V} {e Q p : ℕ} (he : 2 ≤ e) (hQ : 1 < Q) (hp : 2 ≤ p)
    (ha : A.constantCoeff = π ^ p) (hu : IsUnit U) (D : ℕ → PowerSeries V)
    (hd₀ : π ∣ (D 1).constantCoeff)
    (hd : ∀ j : ℕ, PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) (D (j + 1)) =
      PowerSeries.X ^ (Q ^ j * (Q - 1)))
    (h : (∏ j ∈ Finset.Icc 1 e, D j) ∣ A ^ e * U - PowerSeries.C (π ^ e * b)) : False := by
  have : (Ideal.span ({π} : Set V)).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let ρ := PowerSeries.map q
  have hπ₀ : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hzero : ρ (PowerSeries.C (π ^ e * b)) = 0 := by
    dsimp only [ρ]
    rw [PowerSeries.map_C, map_mul, map_pow, hπ₀, zero_pow (by omega : e ≠ 0), zero_mul, map_zero]
  have hprod : ρ (∏ j ∈ Finset.Icc 1 e, D j) =
      PowerSeries.X ^ (∑ j ∈ Finset.Icc 1 e, Q ^ (j - 1) * (Q - 1)) := by
    rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    rw [Nat.add_sub_cancel]
    exact hd n
  have hr := map_dvd ρ h
  rw [hprod, map_sub, hzero, sub_zero, map_mul, map_pow] at hr
  have ho := residue_order_gt_first (divisionDegrees_sum_gt hQ he) (hu.map ρ) hr
  have hd₁ := hd 0
  rw [pow_zero, one_mul] at hd₁
  exact first_division_contradiction hπ hb (by omega : 0 < e) hp ha hd₀ hd₁ ho
    ((Finset.dvd_prod_of_mem D (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans h)

private theorem lift_series_representative {B : Type*} [CommRing B] (i : B →+* V)
    (I : Ideal (PowerSeries V)) (p : ℕ) (lam : B →+* PowerSeries V ⧸ I) (a : B)
    (ha : lam a - Ideal.Quotient.mk I (PowerSeries.C (i a)) ^ p ∈
      Ideal.span {Ideal.Quotient.mk I PowerSeries.X}) :
    ∃ A : PowerSeries V, Ideal.Quotient.mk I A = lam a ∧ A.constantCoeff = i a ^ p := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨Z, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨PowerSeries.X * Z + PowerSeries.C (i a) ^ p, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, ← hz, sub_add_cancel]
  · rw [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add, map_pow,
      PowerSeries.constantCoeff_C]

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "Vw" => w.adicCompletionIntegers H

-- The chosen global generator divides p to exactly the specified exponent at w.
private theorem residueChar_pi_factor (M : IntegralModel c) (s : LocalGround g v w) :
    ∃ b : 𝓞 H, (residueChar v : 𝓞 H) = c.pi v ^ v.asIdeal.ramificationIdx ℤ * b ∧
      IsUnit (algebraMap (𝓞 H) Vw b) := by
  let e := v.asIdeal.ramificationIdx ℤ
  let π := algebraMap (𝓞 H) Vw (c.pi v)
  have hπ : Irreducible π := primeGenerator_uniformizer c s.liesOver
  have hmem : (residueChar v : 𝓞 F) ∈ v.asIdeal ^ e := by
    dsimp only [e]
    rw [ramificationIdx_eq_multiplicity_residueChar]
    exact Ideal.le_of_dvd (pow_multiplicity_dvd _ _) (Ideal.mem_span_singleton_self _)
  have h := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 H)) hmem
  rw [map_natCast, Ideal.map_pow, ← c.generates, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨b, hb, ?_⟩
  obtain ⟨u, hu⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod s.liesOver
  have h₀ := congrArg PowerSeries.constantCoeff hu
  rw [localDiscMap, PowerSeries.constantCoeff_map, M.intQuotient_constantCoeff,
    Int.cast_natCast, hb, map_mul, map_pow, map_mul, map_prod] at h₀
  have ha := Associated.prod (Finset.Icc 1 e)
    (fun j ↦ (M.localDivisionFactor v w j).constantCoeff) (fun _ ↦ π) (by
      intro j hj
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
      exact IsDiscreteValuationRing.associated_of_irreducible _
        (localDivisionFactor_constantCoeff_irreducible M s n) hπ)
  rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at ha
  have hass : Associated (π ^ e * algebraMap (𝓞 H) Vw b) (π ^ e) := by
    rw [h₀]
    exact (associated_unit_mul_left _ _ (u.isUnit.map PowerSeries.constantCoeff)).trans ha
  obtain ⟨a, ha'⟩ := hass.symm
  exact ⟨a, mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) ha'⟩

private theorem localDivisionFactor_reduce_pi (s : LocalGround g v w) (j : ℕ) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {algebraMap (𝓞 H) Vw (c.pi v)}))
      (M.localDivisionFactor v w (j + 1)) =
        PowerSeries.X ^ (v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1)) := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  rw [← (primeGenerator_uniformizer c s.liesOver).maximalIdeal_eq,
    ← localUniformizer_span_eq_maximalIdeal s a ha]
  exact M.localDivisionFactor_mod_uniformizer s a ha j

end RamifiedLift

/-- Paper: Complete III.4.1.3, (III.4.1.3.2), p. 309. If `v` is ramified over `p` (`e_v ≥ 2`),
there is no unital ring homomorphism `λ : B → V_w⟦h⟧ / (s_p)` satisfying `λ(a) ≡ a^p (mod h)`,
because evaluating `λ(ϖ) = ϖ^p + h z(h)` at roots `t_1, t_2` of `d_{v,1}, d_{v,2}` forces the
first unit coefficient of `z` to lie simultaneously at the distinct indices `m_1 - 1` and
`m_2 - 1`. -/
theorem IntegralModel.no_frobeniusLift_of_ramified
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (hv : 2 ≤ v.asIdeal.ramificationIdx ℤ) :
    let Vw := w.adicCompletionIntegers H
    let Dw := PowerSeries Vw
    let I : Ideal Dw := Ideal.span {localDiscMap w (M.intQuotient (residueChar v : ℤ))}
    let qT : Dw →+* Dw ⧸ I := Ideal.Quotient.mk I
    ¬ ∃ lam : 𝓞 H →+* Dw ⧸ I,
      ∀ a : 𝓞 H,
        lam a - qT (PowerSeries.C (algebraMap (𝓞 H) Vw a)) ^ residueChar v ∈
          Ideal.span ({qT PowerSeries.X} : Set (Dw ⧸ I)) := by
  let V := w.adicCompletionIntegers H
  let i := algebraMap (𝓞 H) V
  let p := residueChar v
  let e := v.asIdeal.ramificationIdx ℤ
  let S := localDiscMap w (M.intQuotient (p : ℤ))
  let I : Ideal (PowerSeries V) := Ideal.span {S}
  let q := Ideal.Quotient.mk I
  dsimp only
  rintro ⟨lam, hlam⟩
  obtain ⟨b, hb, hbu⟩ := residueChar_pi_factor M s
  obtain ⟨A, hA, ha⟩ := lift_series_representative i I p lam (c.pi v) (hlam _)
  obtain ⟨U, hU, hu⟩ := lift_series_representative i I p lam b (hlam _)
  have hrel : q (A ^ e * U) = q (PowerSeries.C (i (c.pi v) ^ e * i b)) := by
    have h₁ := congrArg lam hb
    have h₂ := congrArg i hb
    rw [map_natCast, map_mul, map_pow] at h₁ h₂
    rw [map_mul, map_pow, hA, hU, ← h₁, ← h₂, map_natCast, map_natCast]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hrel)
  obtain ⟨u, hS⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod s.liesOver
  have hπ : Irreducible (i (c.pi v)) := primeGenerator_uniformizer c s.liesOver
  have hQ : 1 < v.asIdeal.absNorm :=
    lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
      (fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  refine division_product_contradiction hπ.prime hbu hv hQ (residueChar_prime v).two_le ha
    (U := U) (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact hbu.pow p))
    (M.localDivisionFactor v w) ?_ (localDivisionFactor_reduce_pi M s) ?_
  · exact (IsDiscreteValuationRing.associated_of_irreducible _ hπ
      (localDivisionFactor_constantCoeff_irreducible M s 0)).dvd
  · exact (show (∏ j ∈ Finset.Icc 1 e, M.localDivisionFactor v w j) ∣ S from
      ⟨u, hS.trans (mul_comm _ _)⟩).trans hd

/-- Paper: Complete Theorem III.4.1.3.1 (`3lt:nofun`), p. 308; Example III.4.1.3.2, p. 309.
Sharpened obstruction already on the point, line, and plane (`SmallPolynomialAlg B`): if some
finite place `v` of `F` is ramified over `p`, there is no functor from `{B, B[x], B[x_1, x_2]}`
to `D(S)` whose values are isomorphic to `C_{G,g}(P_d)` and whose derived reduction modulo `h` is
naturally isomorphic to ordinary de Rham with its usual pullbacks. -/
theorem IntegralModel.no_functorial_formalGroupDerivative_small
    (v : HeightOneSpectrum (𝓞 F)) (hv : 2 ≤ v.asIdeal.ramificationIdx ℤ) :
    ¬ ∃ C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))),
      (∀ P : SmallPolynomialAlg (𝓞 H),
        Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim.val))) ∧
      Nonempty (C ⋙ derivedModH (𝓞 H) ≅
        SmallPolynomialAlg.incl (𝓞 H) ⋙ deRhamDerivedPolynomialFunctor (𝓞 H)) := by
  rintro ⟨C, hval, hred⟩
  let : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hPv⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) v.asIdeal
  let : P.IsMaximal := hP
  let w : HeightOneSpectrum (𝓞 H) := ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  let s := (localGround_nonempty g (w := w) hPv).some
  exact M.no_frobeniusLift_of_ramified s hv
    (M.exists_frobeniusLift_of_functorial_formalGroupDerivative s C hval hred)

/-- Paper: Complete Theorem III.4.1.3.1 (`3lt:nofun`), p. 308 (Ramification and pullbacks).
Suppose some finite place `v` of `F` is ramified over `p` (`e_v ≥ 2`). There is no functor from
polynomial `B`-algebras to `D(S)` whose values are isomorphic to `C_{G,g}(P_d)` in polynomial
coordinates and whose derived reduction modulo `h` is naturally isomorphic to ordinary de Rham
with its usual pullbacks. No multiplication on the complexes is required. -/
theorem IntegralModel.no_functorial_formalGroupDerivative
    (v : HeightOneSpectrum (𝓞 F)) (hv : 2 ≤ v.asIdeal.ramificationIdx ℤ) :
    ¬ ∃ C : PolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))),
      (∀ P : PolynomialAlg (𝓞 H),
        Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim))) ∧
      Nonempty (C ⋙ derivedModH (𝓞 H) ≅ deRhamDerivedPolynomialFunctor (𝓞 H)) := by
  rintro ⟨C, hval, ⟨hred⟩⟩
  let incl := SmallPolynomialAlg.incl (𝓞 H)
  refine M.no_functorial_formalGroupDerivative_small v hv
    ⟨incl ⋙ C, fun P ↦ hval (incl.obj P), ⟨?_⟩⟩
  exact Functor.associator incl C (derivedModH (𝓞 H)) ≪≫ Functor.isoWhiskerLeft incl hred

/-- Paper: Complete III.4.1.3, p. 309 (Minkowski discriminant bound, citing Neukirch Ch. III,
(2.17)–(2.18)). Every number field `F ≠ ℚ` (i.e. `[F : ℚ] > 1`) has at least one ramified finite
prime `v` (`e_v ≥ 2`). -/
theorem exists_ramified_place_of_one_lt_finrank
    (K : Type*) [Field K] [NumberField K] (hK : 1 < Module.finrank ℚ K) :
    ∃ v : HeightOneSpectrum (𝓞 K), 2 ≤ v.asIdeal.ramificationIdx ℤ := by
  obtain ⟨P, hP, hram⟩ :=
    NumberField.exists_not_isUnramifiedAt_int (K := K) (𝒪 := 𝓞 K) hK.ne'
  let : P.IsMaximal := hP
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hpos := P.ramificationIdx_pos ℤ
  have hne : P.ramificationIdx ℤ ≠ 1 :=
    fun he ↦ hram (Ideal.ramificationIdx_eq_one_iff.mp he)
  exact ⟨v, by change 2 ≤ P.ramificationIdx ℤ; omega⟩

/-- Paper: Complete III.4.1.3, p. 309 (corollary of Theorem III.4.1.3.1 via Minkowski's bound).
Over the full ring of integers of any number field `F ≠ ℚ` (`[F : ℚ] > 1`), there is no functor
from polynomial `B`-algebras to `D(S)` lifting the formal-group derivative complexes with natural
ordinary de Rham pullbacks modulo `h`. -/
theorem IntegralModel.no_functorial_formalGroupDerivative_of_ne_rat
    (hF : 1 < Module.finrank ℚ F) :
    ¬ ∃ C : PolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))),
      (∀ P : PolynomialAlg (𝓞 H),
        Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim))) ∧
      Nonempty (C ⋙ derivedModH (𝓞 H) ≅ deRhamDerivedPolynomialFunctor (𝓞 H)) := by
  obtain ⟨v, hv⟩ := exists_ramified_place_of_one_lt_finrank F hF
  exact M.no_functorial_formalGroupDerivative v hv

end ObstructionToFunctoriality

/-! ### Example III.4.1.3.2 ("The smallest two levels") and non-vacuity witnesses -/

section Witnesses

/-- Paper: Complete III.4.1.2, Theorem III.4.1.2.1, and Remark III.4.1.2.2, pp. 305–307.
Joint-hypothesis non-vacuity witness on the rational affine line `R = 𝓞 ℚ[x]` (`F = H = ℚ`):
exhibits two distinct étale frames `f₁ = id` and `f₂ : x ↦ x + 1` of the smooth `𝓞 ℚ`-algebra `R`,
a nonzero non-constant formal-group derivative `D_0(h)(x^2) = (2 - h) x ≠ 0`, and the nontrivial
self-comparison automorphism `lineBlockScale t₁ 2` reducing to the identity modulo `h` yet
distinct from `𝟙` in `D(S)`. -/
theorem formalGroupDerivative_rationalLine_witness :
    let R := MvPolynomial (Fin 1) (𝓞 ℚ)
    let f₁ : R →ₐ[𝓞 ℚ] R := AlgHom.id (𝓞 ℚ) R
    let f₂ : R →ₐ[𝓞 ℚ] R := MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + 1
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (t₁ : FrameTaylor f₁) (t₂ : FrameTaylor f₂),
      Algebra.Smooth (𝓞 ℚ) R ∧
      f₁ ≠ f₂ ∧
      M.intQuotient 2 = 2 - PowerSeries.X ∧
      M.framedDirectionAt t₁ PowerSeries.X 0 (PowerSeries.C (MvPolynomial.X 0 ^ 2)) =
        (2 - PowerSeries.X : PowerSeries (𝓞 ℚ)) • PowerSeries.C (MvPolynomial.X 0) ∧
      M.framedDirectionAt t₁ PowerSeries.X 0 (PowerSeries.C (MvPolynomial.X 0 ^ 2)) ≠ 0 ∧
      DerivedCategory.Q.map
        (HomologicalComplex.extendMap (M.lineBlockScale t₁ 2 (by decide))
          ComplexShape.embeddingUpNat) ≠
        𝟙 (M.framedDerivedComplex t₁) := by
  obtain ⟨g, c, M, t₁, htwo, _, _, _⟩ := rationalFrameWitness
  let B := 𝓞 ℚ
  let R := MvPolynomial (Fin 1) B
  let x := MvPolynomial.X (R := B) (0 : Fin 1)
  let f₂ : R →ₐ[B] R := MvPolynomial.aeval fun _ ↦ x + 1
  let inv : R →ₐ[B] R := MvPolynomial.aeval fun _ ↦ x - 1
  have hplus : f₂ x = x + 1 := MvPolynomial.aeval_X _ _
  have hminus : inv x = x - 1 := MvPolynomial.aeval_X _ _
  have hleft : inv.comp f₂ = AlgHom.id B R := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change inv (f₂ x) = x
    rw [hplus, map_add, hminus, map_one, sub_add_cancel]
  have hright : f₂.comp inv = AlgHom.id B R := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change f₂ (inv x) = x
    rw [hminus, map_sub, hplus, map_one, add_sub_cancel_right]
  have hf₂ : f₂.toRingHom.Etale :=
    RingHom.Etale.of_bijective
      ⟨(show Function.LeftInverse inv.toRingHom f₂.toRingHom from
          fun y ↦ AlgHom.congr_fun hleft y).injective,
        (show Function.RightInverse inv.toRingHom f₂.toRingHom from
          fun y ↦ AlgHom.congr_fun hright y).surjective⟩
  obtain ⟨⟨t₂⟩, _⟩ := frameTaylor_existsUnique f₂ hf₂
  have hq : M.intQuotient (2 : ℕ) = 2 - PowerSeries.X :=
    (M.intQuotient_natCast_eq_scalarQuotient 2).trans htwo
  have hd : M.framedDirectionAt t₁ PowerSeries.X 0 (PowerSeries.C (x ^ 2)) =
      (2 - PowerSeries.X : PowerSeries B) • PowerSeries.C x := by
    rw [M.framedDirectionAt_X]
    change _ = PowerSeries.map (algebraMap B R) (2 - PowerSeries.X) * PowerSeries.C x
    simpa only [AlgHom.id_apply, Nat.reduceAdd, pow_one, hq] using
      M.framedDirection_monomial_intQuotient t₁ 0 1
  refine ⟨g, c, M, t₁, t₂, inferInstance, ?_, hq, hd, ?_, M.lineBlockScale_derived_ne_id t₁ 2
    Nat.prime_two⟩
  · intro he
    have hx := AlgHom.congr_fun he x
    change x = f₂ x at hx
    rw [hplus] at hx
    exact one_ne_zero (add_left_cancel (by simpa only [add_zero] using hx.symm : x + 1 = x + 0))
  · intro hz
    rw [hd] at hz
    change PowerSeries.map (algebraMap B R) (2 - PowerSeries.X) * PowerSeries.C x = 0 at hz
    have hc := congrArg (PowerSeries.constantCoeff (R := R)) hz
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C, map_sub,
      PowerSeries.constantCoeff_X, sub_zero, map_ofNat, map_ofNat, map_zero] at hc
    exact mul_ne_zero (by norm_num) (MvPolynomial.X_ne_zero _) hc

section DyadicExample

variable {K : Type} [Field K] [NumberField K]

-- Discriminant 8 is below the principal ideal bound 16 for a real quadratic field.
private theorem sqrtTwo_pid {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : IsPrincipalIdealRing (𝓞 K) := by
  have := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by decide)
  have hD := discr_eq_four_mul_of_mod_four_ne_one hmin hgen Int.prime_two.squarefree (by decide)
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, hD, finrank_rat_eq_two hmin hgen]
  norm_num [Nat.factorial]

private theorem sqrtTwo_field :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (x : 𝓞 L),
      Module.finrank ℚ L = 2 ∧ x ^ 2 = 2 ∧ IsPrincipalIdealRing (𝓞 L) := by
  have : Fact (¬ IsSquare (((2 : ℤ) : ℚ))) :=
    ⟨not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)⟩
  let L := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0
  have hL : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  have hz : (QuadraticAlgebra.omega : L) ^ 2 = ((2 : ℤ) : L) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero,
      map_intCast]
  have hirr : (QuadraticAlgebra.omega : L) ∉ Set.range (algebraMap ℚ L) := by
    rintro ⟨q, hq⟩
    exact zero_ne_one (congrArg QuadraticAlgebra.im hq : (0 : ℚ) = 1)
  obtain ⟨x, hmin, hgen⟩ := exists_gen_of_sq_eq_intCast hz hirr
  refine ⟨L, inferInstance, inferInstance, x, hL, ?_, sqrtTwo_pid hmin hgen⟩
  rw [gen_sq hmin, map_ofNat]

omit [NumberField K] in
private theorem self_gal_subsingleton : Subsingleton Gal(K/K) :=
  ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    have hσ := σ.commutes x
    have hτ := τ.commutes x
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hσ hτ
    rw [hσ, hτ]⟩

private theorem self_classGroup_subsingleton [IsPrincipalIdealRing (𝓞 K)] :
    Subsingleton (ClassGroup (𝓞 K)) := by
  refine ⟨fun x y ↦ ?_⟩
  have h1 : ∀ z : ClassGroup (𝓞 K), z = 1 := fun z ↦ by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective z
    exact (ClassGroup.mk0_eq_one_iff I.property).mpr (IsPrincipalIdealRing.principal I.val)
  rw [h1 x, h1 y]

private def selfGround [IsPrincipalIdealRing (𝓞 K)] : Ground K K where
  abelian :=
    have : Subsingleton Gal(K/K) := self_gal_subsingleton
    { is_comm.comm := fun _ _ ↦ Subsingleton.elim _ _ }
  unramified w := by
    refine Algebra.FormallyUnramified.iff_comp_injective.mpr fun Q _ _ I _ f₁ f₂ _ ↦ ?_
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext w.asIdeal.primeCompl ?_
    ext x
    have h1 := f₁.commutes x
    have h2 := f₂.commutes x
    exact h1.trans h2.symm
  infinitePlaces := IsUnramifiedAtInfinitePlaces.id K
  artin :=
    have : Subsingleton (ClassGroup (𝓞 K)) := self_classGroup_subsingleton
    have : Subsingleton Gal(K/K) := self_gal_subsingleton
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  arithmetic v w _ := by
    intro x
    have hphi : (RingOfIntegers.mapAlgEquiv (1 : Gal(K/K))).toAlgHom x = x := rfl
    change (RingOfIntegers.mapAlgEquiv (1 : Gal(K/K))).toAlgHom x -
      x ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) ∈ w.asIdeal
    rw [hphi]
    have hunder : w.asIdeal.under (𝓞 K) = w.asIdeal := Ideal.comap_id w.asIdeal
    rw [hunder]
    have : w.asIdeal.IsMaximal := w.isMaximal
    let : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let : Fintype (𝓞 K ⧸ w.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card,
      FiniteField.pow_card, sub_self]

private theorem generators_at_self_prime [IsPrincipalIdealRing (𝓞 K)] (g : Ground K K)
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx : Ideal.span {x} = v.asIdeal) :
    ∃ c : CoherentGenerators g, c.pi v = x := by
  classical
  have hgen (u : HeightOneSpectrum (𝓞 K)) :
      ∃ y : 𝓞 K, Ideal.span {y} = u.asIdeal ∧ (u = v → y = x) := by
    by_cases h : u = v
    · subst u
      exact ⟨x, hx, fun _ ↦ rfl⟩
    obtain ⟨y, hy⟩ := Submodule.IsPrincipal.principal u.asIdeal
    exact ⟨y, hy.symm, fun he ↦ (h he).elim⟩
  choose π hπ hfix using hgen
  refine ⟨{ pi := π, generates := ?_, commute := ?_ }, hfix v rfl⟩
  · intro u
    rw [hπ]
    exact (Ideal.map_id u.asIdeal).symm
  · intro u t
    have : Subsingleton Gal(K/K) := self_gal_subsingleton
    rw [show g.sigma (primeIdeal u) = 1 from Subsingleton.elim _ _,
      show g.sigma (primeIdeal t) = 1 from Subsingleton.elim _ _]
    exact mul_comm (π u) (π t)

private theorem sqrtTwo_prime {x : 𝓞 K} (hK : Module.finrank ℚ K = 2) (hx : x ^ 2 = 2) :
    ∃ v : HeightOneSpectrum (𝓞 K), Ideal.span {x} = v.asIdeal ∧ residueChar v = 2 ∧
      v.asIdeal.absNorm = 2 ∧ v.asIdeal.ramificationIdx ℤ = 2 := by
  let I := Ideal.span ({x} : Set (𝓞 K))
  have hI : I ^ 2 = Ideal.span {((2 : ℕ) : 𝓞 K)} := by
    rw [Ideal.span_singleton_pow, hx, Nat.cast_ofNat]
  have hnorm := congrArg Ideal.absNorm hI
  rw [map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK] at hnorm
  have hn : I.absNorm = 2 := by nlinarith
  have hI_prime : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hn ▸ Nat.prime_two)
  have hI_ne : I ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.absNorm_bot] at hn
    omega
  let v : HeightOneSpectrum (𝓞 K) := ⟨I, hI_prime, hI_ne⟩
  have hres : residueChar v = 2 := by
    have hp_zero : ((2 : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem,
        Nat.cast_ofNat, ← hx]
      exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self x) 2 (by decide)
    have hdvd := (CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) (residueChar v) 2).mp hp_zero
    exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime v) Nat.prime_two).mp hdvd
  refine ⟨v, rfl, hres, hn, ?_⟩
  rw [ramificationIdx_eq_multiplicity_residueChar v, hres, ← hI]
  change multiplicity I (I ^ 2) = 2
  refine multiplicity_eq_of_dvd_of_not_dvd (dvd_refl _) ?_
  rintro ⟨J, hJ⟩
  have hnorm' := congrArg Ideal.absNorm hJ
  rw [map_mul, map_pow, map_pow, hn] at hnorm'
  norm_num at hnorm'
  omega

-- The product is nonzero modulo π, whereas its constant coefficient reduces to zero.
private theorem intQuotient_residueChar_ne_constant {g : Ground K K}
    {c : CoherentGenerators g} (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 K)}
    (s : LocalGround g v v) :
    M.intQuotient (residueChar v : ℤ) ≠
      PowerSeries.C (M.intQuotient (residueChar v : ℤ)).constantCoeff := by
  let V := v.adicCompletionIntegers K
  let π := algebraMap (𝓞 K) V (c.pi v)
  let q := Ideal.Quotient.mk (Ideal.span {π})
  have hπ : Prime π := (primeGenerator_uniformizer c s.liesOver).prime
  have : (Ideal.span ({π} : Set V)).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  obtain ⟨u, hu⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod s.liesOver
  have hne : PowerSeries.map q (localDiscMap v (M.intQuotient (residueChar v : ℤ))) ≠ 0 := by
    rw [hu, map_mul, map_prod]
    refine mul_ne_zero (u.isUnit.map _).ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
    intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    rw [localDivisionFactor_reduce_pi M s n]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  intro hh
  apply hne
  obtain ⟨b, hb, _⟩ := residueChar_pi_factor M s
  have hπ₀ : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [hh, M.intQuotient_constantCoeff, Int.cast_natCast, hb, localDiscMap, PowerSeries.map_C,
    PowerSeries.map_C, map_mul, map_pow, map_mul, map_pow, hπ₀,
    zero_pow (v.asIdeal.ramificationIdx_pos ℤ).ne', zero_mul, map_zero]

end DyadicExample

/-- Paper: Complete Example III.4.1.3.2 ("The smallest two levels"), p. 309.
Concrete witness over `F = H = ℚ(√2)` at the dyadic place `v ∣ 2` with `ϖ = π_v = √2`, serving
both as Example III.4.1.3.2 and as a joint-hypothesis non-vacuity witness for Theorem III.4.1.3.1:
* `[F : ℚ] = 2`, `ϖ^2 = 2`, `(ϖ) = 𝔭_v`, `c.pi v = ϖ`, `p = 2`, `Q = 2`, `e = 2`;
* the first two local division factors `d_{v,1}, d_{v,2}` are units times monic Eisenstein
  polynomials of degrees `m_1 = 1` and `m_2 = 2` (so their roots have `w`-valuations `1` and
  `1/2`, forcing `z` in `λ(ϖ) = ϖ^2 + h z(h)` to have unit constant term and first unit
  coefficient in degree `1`);
* `s_2(h)` is non-constant;
* no unital Frobenius lift `λ : 𝓞 F →+* V_v⟦h⟧ / (s_2)` exists, and no functor
  `C : SmallPolynomialAlg (𝓞 F) ⥤ D(S)` exists already on the point, line, and plane. -/
theorem smallestTwoLevels_example :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F)
      (g : Ground F F) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 F)) (s : LocalGround g v v) (ϖ : 𝓞 F),
      Module.finrank ℚ F = 2 ∧
      ϖ ^ 2 = 2 ∧
      Ideal.span ({ϖ} : Set (𝓞 F)) = v.asIdeal ∧
      c.pi v = ϖ ∧
      residueChar v = 2 ∧
      v.asIdeal.absNorm = 2 ∧
      v.asIdeal.ramificationIdx ℤ = 2 ∧
      M.intQuotient 2 ≠ PowerSeries.C (M.intQuotient 2).constantCoeff ∧
      (∃ (P₁ P₂ : Polynomial (v.adicCompletionIntegers F))
        (u₁ u₂ : (PowerSeries (v.adicCompletionIntegers F))ˣ),
        P₁.Monic ∧ P₁.IsEisensteinAt (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ∧
        P₁.natDegree = 1 ∧ M.localDivisionFactor v v 1 = (u₁ : _) * (P₁ : _) ∧
        P₂.Monic ∧ P₂.IsEisensteinAt (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ∧
        P₂.natDegree = 2 ∧ M.localDivisionFactor v v 2 = (u₂ : _) * (P₂ : _)) ∧
      (let Vv := v.adicCompletionIntegers F
       let Dv := PowerSeries Vv
       let I : Ideal Dv := Ideal.span {localDiscMap v (M.intQuotient 2)}
       let qT : Dv →+* Dv ⧸ I := Ideal.Quotient.mk I
       ¬ ∃ lam : 𝓞 F →+* Dv ⧸ I,
         ∀ a : 𝓞 F,
           lam a - qT (PowerSeries.C (algebraMap (𝓞 F) Vv a)) ^ 2 ∈
             Ideal.span ({qT PowerSeries.X} : Set (Dv ⧸ I))) ∧
      ¬ ∃ C : SmallPolynomialAlg (𝓞 F) ⥤ DerivedCategory (ModuleCat.{0} (PowerSeries (𝓞 F))),
        (∀ P : SmallPolynomialAlg (𝓞 F),
          Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor F P.dim.val))) ∧
        Nonempty (C ⋙ derivedModH (𝓞 F) ≅
          SmallPolynomialAlg.incl (𝓞 F) ⋙ deRhamDerivedPolynomialFunctor (𝓞 F)) := by
  obtain ⟨K, _, _, x, hK, hx, _⟩ := sqrtTwo_field
  obtain ⟨v, hspan, hp, hn, he⟩ := sqrtTwo_prime hK hx
  let g : Ground K K := selfGround
  obtain ⟨c, hc⟩ := generators_at_self_prime g v x hspan
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  let s := (localGround_nonempty g hw).some
  let M := (globalRelativeFormalModule c).some
  refine ⟨K, inferInstance, inferInstance, g, c, M, v, s, x, hK, hx, hspan, hc, hp, hn, he,
    ?_, ?_, ?_, M.no_functorial_formalGroupDerivative_small v he.ge⟩
  · simpa only [hp, Nat.cast_ofNat] using intQuotient_residueChar_ne_constant M s
  · obtain ⟨P, u, hP, hE, hD, hF⟩ := M.localDivisionFactor_exists_eisenstein hw 0
    obtain ⟨P', u', hP', hE', hD', hF'⟩ := M.localDivisionFactor_exists_eisenstein hw 1
    rw [hn] at hD hD'
    exact ⟨P, P', u, u', hP, hE, hD, hF, hP', hE', hD', hF'⟩
  · have h := M.no_frobeniusLift_of_ramified s he.ge
    rw [hp] at h
    exact h

end Witnesses

end Masullo.ADIII
