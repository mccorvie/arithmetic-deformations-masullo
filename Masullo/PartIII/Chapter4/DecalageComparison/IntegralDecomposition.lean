module

public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibre
public import Masullo.PartIII.Chapter4.DecalageComparison.CompletionAtPlace
public import Masullo.PartIII.Chapter4.DecalageComparison.Decalage
public import Masullo.PartIII.Chapter4.DecalageComparison.PlaceParameters
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Imports

/-! Complete, Part III, Chapter 4, §III.4.5.2, pp. 345–347. The local calculation at a place `w ∣ v`:
the completed special fibre `C_{0,w} = LΛ_w C_0(R)` as an object of `D(V)`, the completion
`R_0 = R̂_w` of a smooth framed chart together with the formally étale Frobenius-twist lifts
`R_J` of (III.4.5.2.4), the continuous de Rham complexes `(Ω̂•_{R_J/V}, ϖ^s d)`, and

* **Theorem III.4.5.2.1** (`3lt:coresplit`, "The integral decomposition at a place", p. 346):
  `C_{0,w} ≃ (Ω̂•_{R_J/V}, ϖ^s d) ⊕ T` in `D(V)` with `ϖ^c H^n(T) = 0` for all `n`, and for
  `R = B[x]` and `c > 0` every `H^{2m}(C_{0,w})`, `m ≥ 1`, contains `V/ϖ^c` as a direct summand;
* **Example III.4.5.2.2** (p. 347, "A ramified quadratic place").

The lifts `R_J` are *constructed* (`exists_frobeniusTwistLift`, the goal `liftGoal`); the
decomposition theorems quantify over every lift with the properties of `IsFrobeniusTwistLift`.

**Forward proof.** The functorial pullbacks of Theorem III.4.5.1.1 that use these decompositions
(`3lt:fun`, `3lt:set`) are proved in §III.4.6 (not yet digested); the sheaf-level comparison
(Theorem III.4.5.3.1, pp. 349–351) and the graded comparison (Theorem III.4.5.5.1, p. 354) are
proved on the pages cited in `GeneralComparison`.

All standing hypotheses (`g : Ground F H`, `M : IntegralModel c`, `sg : LocalGround g v w`,
`hϖ : Irreducible ϖ_w`, the framed chart `ch`, and the lift `R_J`) are explicit arguments, never
proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

/-! ### The completion `R_0 = R̂_w` of a chart at a place -/

section ChartCompletionSection

variable {H : Type} [Field H] [NumberField H]

/-- Paper: Complete §III.4.5.2.1, p. 345. The ideal `(ϖ_w) ⊆ V ⊗_B R` along which `R_0 = R̂_w` is
completed. -/
@[expose] def chartUniformizerIdeal (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Ideal (w.adicCompletionIntegers H ⊗[𝓞 H] R) :=
  Ideal.span {(algebraMap (w.adicCompletionIntegers H) (w.adicCompletionIntegers H ⊗[𝓞 H] R)) ϖ_w}

/-- Characterizing equation for `chartUniformizerIdeal`. -/
theorem chartUniformizerIdeal_def (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    chartUniformizerIdeal w ϖ_w R =
      Ideal.span {(algebraMap (w.adicCompletionIntegers H)
        (w.adicCompletionIntegers H ⊗[𝓞 H] R)) ϖ_w} := by rfl

/-- Paper: Complete §III.4.5.2.1, p. 345. The completion `R_0 = R̂_w` of a smooth `B`-algebra `R` at
`w`, realized as the `ϖ_w`-adic completion of `V ⊗_B R` for `V = 𝒪_{H_w}` (equivalently the
`w`-adic completion of `R`, since `(V ⊗_B R)/ϖ^n = R/w^n R`). A `def` with the instances derived
by `inferInstanceAs`. -/
def ChartCompletion (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] : Type :=
  AdicCompletion (chartUniformizerIdeal w ϖ_w R) (w.adicCompletionIntegers H ⊗[𝓞 H] R)

/-- Characterizing equation for `ChartCompletion`. -/
theorem chartCompletion_def (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    ChartCompletion w ϖ_w R =
      AdicCompletion (chartUniformizerIdeal w ϖ_w R) (w.adicCompletionIntegers H ⊗[𝓞 H] R) := by
  rfl

instance instCommRingChartCompletion (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    CommRing (ChartCompletion w ϖ_w R) :=
  inferInstanceAs (CommRing (AdicCompletion (chartUniformizerIdeal w ϖ_w R)
    (w.adicCompletionIntegers H ⊗[𝓞 H] R)))

instance instAlgebraChartCompletion (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Algebra (w.adicCompletionIntegers H) (ChartCompletion w ϖ_w R) :=
  inferInstanceAs (Algebra (w.adicCompletionIntegers H)
    (AdicCompletion (chartUniformizerIdeal w ϖ_w R) (w.adicCompletionIntegers H ⊗[𝓞 H] R)))

/-- The tensor algebra `V ⊗_B R` acts on its `ϖ_w`-adic completion `R_0`. -/
instance instAlgebraTensorChartCompletion (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Algebra (w.adicCompletionIntegers H ⊗[𝓞 H] R) (ChartCompletion w ϖ_w R) :=
  inferInstanceAs (Algebra (w.adicCompletionIntegers H ⊗[𝓞 H] R)
    (AdicCompletion (chartUniformizerIdeal w ϖ_w R) (w.adicCompletionIntegers H ⊗[𝓞 H] R)))

/-- Paper: Complete §III.4.5.2.1, p. 345. The canonical ring homomorphism `R → R_0 = R̂_w`
(`r ↦ 1 ⊗ r`). -/
@[expose] def chartCompletionMap (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] : R →+* ChartCompletion w ϖ_w R :=
  (algebraMap (w.adicCompletionIntegers H ⊗[𝓞 H] R)
      (ChartCompletion w ϖ_w R)).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[𝓞 H] w.adicCompletionIntegers H ⊗[𝓞 H] R).toRingHom

/-- Characterizing equation for `chartCompletionMap`. -/
theorem chartCompletionMap_apply (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (R : Type) [CommRing R] [Algebra (𝓞 H) R] (r : R) :
    chartCompletionMap w ϖ_w R r =
      algebraMap (w.adicCompletionIntegers H ⊗[𝓞 H] R) (ChartCompletion w ϖ_w R)
        (1 ⊗ₜ[𝓞 H] r) := by rfl

/-- Paper: Complete §III.4.5.2.1, (III.4.5.2.4), p. 345. The coordinates `x_i ∈ R_0` of a framed
chart `(R, g)`: the images of the generators `x_i ∈ B[x_1, …, x_l]` of the presentation `ch.pres`
under `R → R_0`. -/
@[expose] def chartCoordinates (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (ch : FramedChart H) : Fin ch.dim → ChartCompletion w ϖ_w ch.ring.obj :=
  fun i ↦ chartCompletionMap w ϖ_w ch.ring.obj (ch.pres (MvPolynomial.X i))

/-- Characterizing equation for `chartCoordinates`. -/
theorem chartCoordinates_def (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (ch : FramedChart H) (i : Fin ch.dim) :
    chartCoordinates w ϖ_w ch i =
      chartCompletionMap w ϖ_w ch.ring.obj (ch.pres (MvPolynomial.X i)) := by rfl

end ChartCompletionSection


/-! ### The formally étale lift `R_J` of the relative Frobenius twist -/

section FrobeniusTwistLiftSection

variable {V : Type} [CommRing V]

/-- The composite `(V/ϖ)[X_1, …, X_l] → R_J/ϖ` sending `X_i` to the class of `coord X_i`, the
reduction modulo `ϖ` of the coordinate homomorphism `V[X_1, …, X_l] → R_J`. -/
@[expose] def reducedCoordinateMap (ϖ : V) {l : ℕ} {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin l) V →ₐ[V] RJ) :
    MvPolynomial (Fin l) (V ⧸ Ideal.span {ϖ}) →+*
      RJ ⧸ Ideal.span {algebraMap V RJ ϖ} :=
  MvPolynomial.eval₂Hom
    (Ideal.quotientMap (Ideal.span {algebraMap V RJ ϖ}) (algebraMap V RJ)
      (by rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_span_singleton_self _))
    (fun i ↦ Ideal.Quotient.mk _ (coord (MvPolynomial.X i)))

/-- Characterizing equation for `reducedCoordinateMap` on the generators. -/
theorem reducedCoordinateMap_X (ϖ : V) {l : ℕ} {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin l) V →ₐ[V] RJ) (i : Fin l) :
    reducedCoordinateMap ϖ coord (MvPolynomial.X i) =
      Ideal.Quotient.mk _ (coord (MvPolynomial.X i)) := by
  simp only [reducedCoordinateMap, MvPolynomial.eval₂Hom_X']

/-- Paper: Complete §III.4.5.2.1, (III.4.5.2.4), p. 345. `R_J` is the formally étale lift, with
coordinates `X_i ↦ x_{i,J}`, of the relative `p^J`-Frobenius twist of `R_0/p` over `V/p`, viewed
inside `R_0` through `x_{i,J} = x_i^{p^J}`.

Here `x : Fin l → R₀` are the coordinates of `R_0`, `coord : V[X_1, …, X_l] → R_J` records the
coordinates `x_{i,J}` and `incl : R_J → R_0` the inclusion. The predicate packages the properties
that characterize this lift:

* `R_J` is `ϖ`-adically complete and `ϖ`-torsion free;
* `R_J/ϖ` is étale over `(V/ϖ)[X_1, …, X_l]` through `coord`, i.e. `R_J` is a formally étale lift
  of a smooth `V/ϖ`-algebra (and hence of its Frobenius twist, by the base change assertion below);
* `incl (x_{i,J}) = x_i^{p^J}`;
* the decomposition `R_0 = ⊕_{0 ≤ a_i < p^J} x^a R_J` of (III.4.5.2.4), iterated from
  `R_j = ⊕_{0 ≤ a_i < p} x_j^a R_{j+1}`: this is the base change assertion modulo `p` for the
  relative Frobenius of an étale morphism;
* the identification of `R_J/p` with the relative `p^J`-Frobenius twist of `R_0/p` over `V/p`
  (`twist`), under which the reduction of `incl` takes `r ⊗ b` to `r^{p^J} · b`. This is a
  statement over `V/p`, not only over the residue field `V/ϖ` (for `e = 2`, `V/p` has the nonzero
  square-zero element `ϖ`, invisible over `V/ϖ`).

The lift is unique up to unique isomorphism by formal étaleness. -/
structure IsFrobeniusTwistLift (ϖ : V) (p J : ℕ) {l : ℕ} {R₀ : Type} [CommRing R₀] [Algebra V R₀]
    (x : Fin l → R₀) {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin l) V →ₐ[V] RJ) (incl : RJ →ₐ[V] R₀) : Prop where
  /-- `R_J` is `ϖ`-adically complete. -/
  complete : IsAdicComplete (Ideal.span {algebraMap V RJ ϖ}) RJ
  /-- `R_J` is `ϖ`-torsion free. -/
  torsionFree : Function.Injective (fun r : RJ ↦ algebraMap V RJ ϖ * r)
  /-- `R_J/ϖ` is étale over `(V/ϖ)[X_1, …, X_l]` through the coordinates `x_{i,J}`. -/
  etale : (reducedCoordinateMap ϖ coord).Etale
  /-- The coordinate `x_{i,J}` maps to `x_i^{p^J}` in `R_0`. -/
  incl_coord : ∀ i, incl (coord (MvPolynomial.X i)) = x i ^ (p ^ J)
  /-- `R_0 = ⊕_{0 ≤ a_i < p^J} x^a R_J`. -/
  basis : Function.Bijective
    (fun c : (Fin l → Fin (p ^ J)) → RJ ↦ ∑ a : Fin l → Fin (p ^ J), incl (c a) * ∏ i, x i ^ (a i : ℕ))
  /-- The base-change identification **over `V/p`** (not only over `V/ϖ`, which cannot see the
  nilpotent `ϖ` of `V/p` when `e > 1`): `R_J/p` is the relative `p^J`-Frobenius twist
  `(R_0/p) ⊗_{V/p, φ^J} V/p` of `R_0/p`. Concretely, there is a ring homomorphism
  `α : R_0/p → R_J/p` (the map `r ↦ r ⊗ 1`) such that
  * the composite `R_0/p → R_J/p → R_0/p` (the reduction of `incl`) is `r ↦ r^{p^J}`, so that
    `incl (r ⊗ b) = r^{p^J} · b` through the base algebra map;
  * `α` is linear for the twisted action: in the base change along `c ↦ c^{p^J}` one has
    `c ⊗ 1 = 1 ⊗ c^{p^J}`, i.e. `α(c) = c^{p^J}` in `R_J/p`, for `c ∈ V`;
  * `(α, V → R_J/p)` is universal for ring homomorphisms `(α', β')` out of `R_0/p` and `V` with
    `α'(c) = β'(c^{p^J})`, i.e. `R_J/p` is the pushout `(R_0/p) ⊗_{V/p, φ^J} V/p`. -/
  twist : ∃ α : (R₀ ⧸ Ideal.span {(p : R₀)}) →+* (RJ ⧸ Ideal.span {(p : RJ)}),
    (∀ (r : R₀) (y : RJ), α (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ y →
        Ideal.Quotient.mk (Ideal.span {(p : R₀)}) (incl y) =
          Ideal.Quotient.mk (Ideal.span {(p : R₀)}) (r ^ (p ^ J))) ∧
      (∀ c : V, α (Ideal.Quotient.mk _ (algebraMap V R₀ c)) =
        Ideal.Quotient.mk _ (algebraMap V RJ (c ^ (p ^ J)))) ∧
      ∀ (B : Type) [CommRing B] (α' : (R₀ ⧸ Ideal.span {(p : R₀)}) →+* B) (β' : V →+* B),
        (∀ c : V, α' (Ideal.Quotient.mk _ (algebraMap V R₀ c)) = β' (c ^ (p ^ J))) →
          ∃! γ : (RJ ⧸ Ideal.span {(p : RJ)}) →+* B,
            γ.comp α = α' ∧ γ.comp ((Ideal.Quotient.mk _).comp (algebraMap V RJ)) = β'

end FrobeniusTwistLiftSection

section LiftExistence

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H}

/-- Paper: Complete Theorem III.4.5.2.1, (III.4.5.2.4), pp. 345–346. The existence goal for the
formally étale lifts `R_j`: for a smooth framed chart `ch = (R, g)` at `w ∣ v` there are a
`ϖ`-adically complete `ϖ`-torsion-free algebra `R_j`, étale modulo `ϖ` over `V[X_1, …, X_l]`, with
coordinates `x_{i,j} = x_i^{p^j}` inside `R_0 = R̂_w`, the decomposition
`R_0 = ⊕ x^a R_j` and the identification of `R_j/p` with the relative `p^j`-Frobenius twist of
`R_0/p` over `V/p`. -/
def liftGoal {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (_sg : LocalGround g v w) (π : w.adicCompletionIntegers H) (_hπ : Irreducible π)
    (ch : FramedChart H) (j : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra (w.adicCompletionIntegers H) A)
    (f : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H] A)
    (i : A →ₐ[w.adicCompletionIntegers H] ChartCompletion w π ch.ring.obj),
    IsFrobeniusTwistLift π (residueChar v) j (chartCoordinates w π ch) f i

/-- Characterizing equation for `liftGoal`. -/
theorem liftGoal_def {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (π : w.adicCompletionIntegers H) (hπ : Irreducible π)
    (ch : FramedChart H) (j : ℕ) :
    liftGoal sg π hπ ch j ↔
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra (w.adicCompletionIntegers H) A)
        (f : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H] A)
        (i : A →ₐ[w.adicCompletionIntegers H] ChartCompletion w π ch.ring.obj),
        IsFrobeniusTwistLift π (residueChar v) j (chartCoordinates w π ch) f i := by rfl

/-- Paper: Complete Theorem III.4.5.2.1, (III.4.5.2.4), pp. 345–346. For every `j` the formally
étale lift `R_j` of the `p^j`-Frobenius twist of `R_0/p` exists: étale lifts of `R_j/ϖ` exist and
are unique, and the base change of the Frobenius of an étale morphism gives the decomposition
`R_0 = ⊕ x^a R_j` and the twist identification over `V/p`. -/
theorem exists_frobeniusTwistLift {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (π : w.adicCompletionIntegers H) (hπ : Irreducible π)
    (ch : FramedChart H) (j : ℕ) : liftGoal sg π hπ ch j := by
  sorry

end LiftExistence

/-! ### Continuous de Rham complexes `(Ω̂•_{A/V}, a d)` and the completion `C_{0,w}` -/

section ContinuousDeRham

/-- The complex `K` with every differential multiplied by the scalar `a`: `(K, a d)`. It is a
complex because `(a d)(a d) = a² d d = 0`. -/
@[expose] def scaledDifferentialComplex {Λ : Type*} [CommRing Λ] {𝒜 : Type*} [Category* 𝒜]
    [Preadditive 𝒜] [Linear Λ 𝒜] (a : Λ) (K : CochainComplex 𝒜 ℤ) : CochainComplex 𝒜 ℤ where
  X := K.X
  d i j := a • K.d i j
  shape i j h := by rw [K.shape i j h, smul_zero]
  d_comp_d' i j k _ _ := by
    rw [Linear.smul_comp, Linear.comp_smul, K.d_comp_d, smul_zero, smul_zero]

/-- Characterizing equations for `scaledDifferentialComplex`. -/
theorem scaledDifferentialComplex_X {Λ : Type*} [CommRing Λ] {𝒜 : Type*} [Category* 𝒜]
    [Preadditive 𝒜] [Linear Λ 𝒜] (a : Λ) (K : CochainComplex 𝒜 ℤ) (i : ℤ) :
    (scaledDifferentialComplex a K).X i = K.X i := by rfl

/-- The differential of `(K, a d)` is `a • d`. -/
theorem scaledDifferentialComplex_d {Λ : Type*} [CommRing Λ] {𝒜 : Type*} [Category* 𝒜]
    [Preadditive 𝒜] [Linear Λ 𝒜] (a : Λ) (K : CochainComplex 𝒜 ℤ) (i j : ℤ) :
    (scaledDifferentialComplex a K).d i j = a • K.d i j := by rfl

variable {V : Type} [CommRing V]

/-- Termwise `I`-adic completion of `V`-modules, as a functor: `X ↦ lim_n X/Iⁿ X`
(`AdicCompletion`), acting on maps by `AdicCompletion.map`. -/
@[expose] def termCompletion (I : Ideal V) : ModuleCat.{0} V ⥤ ModuleCat.{0} V where
  obj X := ModuleCat.of V (AdicCompletion I X)
  map f := ModuleCat.ofHom ((AdicCompletion.map I f.hom).restrictScalars V)
  map_id X := by
    change ModuleCat.ofHom ((AdicCompletion.map I (LinearMap.id (M := X))).restrictScalars V) = _
    rw [AdicCompletion.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicCompletion.map_comp_apply I f.hom g.hom x).symm

/-- Characterizing equation for the objects of `termCompletion`. -/
theorem termCompletion_obj (I : Ideal V) (X : ModuleCat.{0} V) :
    (termCompletion I).obj X = ModuleCat.of V (AdicCompletion I X) := by rfl

/-- Termwise completion preserves zero morphisms. -/
instance instPreservesZeroMorphismsTermCompletionSec7 (I : Ideal V) :
    (termCompletion I).PreservesZeroMorphisms where
  map_zero X Y := by
    change ModuleCat.ofHom ((AdicCompletion.map I (0 : X →ₗ[V] Y)).restrictScalars V) = _
    rw [map_zero]
    rfl

/-- Paper: Complete §III.4.5.2.1, p. 345. The complex of continuous differential forms `Ω̂•_{A/V}`
of a `ϖ`-adically complete `V`-algebra `A` which is formally étale over `V⟨X_1, …, X_l⟩`: the
Kähler de Rham complex with every term completed `ϖ`-adically, `AdicCompletion.map` on the
differentials, on universe-lifted `V`-modules. Since the terms `Ω^a_{A/V}` are
(`ϖ`-adically completions of) finite free modules over `A`, this is the complex of continuous
differentials. The completion is applied termwise to the *forms*; it is not a derived completion
of the whole complex (whose Milnor mapping cocone carries extra differentials). -/
@[expose] def completedForms (ϖ : V) (A : Type) [CommRing A] [Algebra V A] :
    CochainComplex (ModuleCat.{1} (ULift.{1} V)) ℤ :=
  (((termCompletion (Ideal.span {ϖ}) ⋙ moduleCatLift V).mapHomologicalComplex
    (ComplexShape.up ℤ))).obj
    ((KaehlerDifferential.deRhamComplex V A).extend ComplexShape.embeddingUpNat)

/-- Characterizing equation for `completedForms`. -/
theorem completedForms_def (ϖ : V) (A : Type) [CommRing A] [Algebra V A] :
    completedForms ϖ A =
      (((termCompletion (Ideal.span {ϖ}) ⋙ moduleCatLift V).mapHomologicalComplex
        (ComplexShape.up ℤ))).obj
        ((KaehlerDifferential.deRhamComplex V A).extend ComplexShape.embeddingUpNat) := by rfl

/-- Paper: Complete §III.4.5.2.1, p. 345. The complex of continuous differentials `Ω̂•_{A/V}`
(`completedForms`). -/
@[expose] def completedDeRhamComplex (ϖ : V) (A : Type) [CommRing A] [Algebra V A] :
    CochainComplex (ModuleCat.{1} (ULift.{1} V)) ℤ :=
  completedForms ϖ A

/-- Characterizing equation for `completedDeRhamComplex`. -/
theorem completedDeRhamComplex_def (ϖ : V) (A : Type) [CommRing A] [Algebra V A] :
    completedDeRhamComplex ϖ A = completedForms ϖ A := by rfl

/-- Paper: Complete Theorem III.4.5.2.1, (III.4.5.2.6), p. 346. The complex
`(Ω̂•_{A/V}, ϖ^s d)` of continuous differential forms with the differential multiplied by `ϖ^s`,
as an object of `D(V)` (on universe-lifted modules). -/
@[expose] def scaledContinuousDeRham (ϖ : V) (s : ℕ) (A : Type) [CommRing A] [Algebra V A] :
    DerivedCategory (ModuleCat.{1} (ULift.{1} V)) :=
  DerivedCategory.Q.obj
    (scaledDifferentialComplex (ULift.up (ϖ ^ s)) (completedDeRhamComplex ϖ A))

/-- Characterizing equation for `scaledContinuousDeRham`. -/
theorem scaledContinuousDeRham_def (ϖ : V) (s : ℕ) (A : Type) [CommRing A] [Algebra V A] :
    scaledContinuousDeRham ϖ s A =
      DerivedCategory.Q.obj
        (scaledDifferentialComplex (ULift.up (ϖ ^ s)) (completedDeRhamComplex ϖ A)) := by rfl

end ContinuousDeRham

section CompletionOfSpecialFibre

variable {H : Type} [Field H] [NumberField H]

/-- Paper: Complete §III.4.5.2.1, p. 345. Completion `LΛ_w K` at a place `w` of a complex of
`B`-modules: flat extension of scalars `B → V` followed by the derived `ϖ_w`-adic completion, on
universe-lifted modules. -/
@[expose] def completedAtPlaceB (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ℤ :=
  derivedElemCompletion (ULift.up ϖ_w)
    (((ModuleCat.extendScalars.{1, 1, 1}
      (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)

/-- Characterizing equation for `completedAtPlaceB`. -/
theorem completedAtPlaceB_def (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ) :
    completedAtPlaceB w ϖ_w K =
      derivedElemCompletion (ULift.up ϖ_w)
        (((ModuleCat.extendScalars.{1, 1, 1}
          (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) := by rfl

/-- Paper: Complete §III.4.5.2.1, p. 345. `L` is the completion `LΛ_w Z` at `w` of the object
`Z ∈ D(B)`: for some cochain model `K` of `Z`, the completion of `K` at `w` represents `L`. The
change of scalars `B → V` is flat, so the relation is independent of the model, and `L` is
determined by `Z` up to isomorphism. -/
def IsCompletedAtPlace (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (Z : DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (L : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) : Prop :=
  ∃ K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ,
    Nonempty (DerivedCategory.Q.obj K ≅ Z) ∧
      Nonempty (DerivedCategory.Q.obj (completedAtPlaceB w ϖ_w K) ≅ L)

/-- Characterizing equation for `IsCompletedAtPlace`. -/
theorem isCompletedAtPlace_def (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (Z : DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (L : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) :
    IsCompletedAtPlace w ϖ_w Z L ↔
      ∃ K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ,
        Nonempty (DerivedCategory.Q.obj K ≅ Z) ∧
          Nonempty (DerivedCategory.Q.obj (completedAtPlaceB w ϖ_w K) ≅ L) := by rfl

end CompletionOfSpecialFibre

/-! ### Theorem III.4.5.2.1: the integral decomposition at a place -/

section IntegralDecompositionProofs

open IntegralTate

section TateCompletionAtPlace
variable {H : Type} [Field H] [NumberField H]

private theorem flatCompletionMap (w : HeightOneSpectrum (𝓞 H)) :
    (algebraMap (𝓞 H) (w.adicCompletionIntegers H)).Flat :=
  RingHom.flat_algebraMap_iff.mpr inferInstance

private theorem flatLift {B V : Type} [CommRing B] [CommRing V] (f : B →+* V)
    (hf : f.Flat) : (uliftRingHom f).Flat :=
  RingHom.Flat.ulift_iff.{1,1}.mpr hf

private theorem completedAtPlaceB_iso (w : HeightOneSpectrum (𝓞 H))
    (π : w.adicCompletionIntegers H)
    {K L : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ}
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (DerivedCategory.Q.obj (completedAtPlaceB w π K) ≅
      DerivedCategory.Q.obj (completedAtPlaceB w π L)) := by
  rw [completedAtPlaceB_def, completedAtPlaceB_def]
  exact completionAfterFlat_iso _ (flatLift _ (flatCompletionMap w)) _ e

end TateCompletionAtPlace

section ChartTate
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- The exponent ℓ_j in the completed Tate relation. -/
private def tateOrder (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) : ℕ :=
  v.asIdeal.ramificationIdx ℤ - (if v.asIdeal.inertiaDeg ℤ ∣ j + 1 then 1 else 0)

private theorem tateOrder_le (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    tateOrder v j ≤ placeExponentC v := by
  rw [tateOrder, placeExponentC_def, placeC_def]
  by_cases h : v.asIdeal.inertiaDeg ℤ = 1
  · simp only [h, one_dvd, ite_true, le_refl]
  · rw [ite_eq_right h]
    exact Nat.sub_le _ _

private theorem placeOrderU_mono (v : HeightOneSpectrum (𝓞 F)) :
    Monotone (placeOrderU v) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [placeOrderU_def, placeOrderU_def,
    placeU_succ (residueChar_prime v) (v.asIdeal.inertiaDeg_pos ℤ)]
  exact Nat.le_add_right_of_le
    (Nat.le_mul_of_pos_left _ (residueChar_prime v).pos)

/-- Paper: Complete Theorem III.4.5.2.1, p. 346. The integrality inequalities for the
weight-zero section and its kernel homotopy at a lower Tate index. -/
private theorem tateLowerWeightBounds (v : HeightOneSpectrum (𝓞 F)) (j : ℕ)
    (hj : j < placeIndexJ v) :
    (residueChar v - 1) * placeOrderU v j < placeExponentC v ∧
      (residueChar v - 1) * placeOrderU v j ≤ tateOrder v j := by
  have hlt : (residueChar v - 1) * placeOrderU v j < placeExponentC v := by
    rw [placeIndexJ_def, placeJ_def] at hj
    have hn := Nat.notMem_of_lt_sInf hj
    exact not_le.mp hn
  refine ⟨hlt, ?_⟩
  have hle : placeExponentC v ≤ tateOrder v j + 1 := by
    rw [placeExponentC_def, placeC_def, tateOrder]
    split_ifs <;> omega
  omega

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. The reversed integrality inequality
after the first J indices have been removed. -/
private theorem tateUpperWeightBounds (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    tateOrder v (placeIndexJ v + j) ≤
      (residueChar v - 1) * placeOrderU v (placeIndexJ v + j) := by
  have hJ : placeExponentC v ≤ (residueChar v - 1) * placeOrderU v (placeIndexJ v) := by
    rw [placeExponentC_def, placeIndexJ_def, placeOrderU_def]
    exact placeJ_spec (residueChar_prime v) (v.asIdeal.inertiaDeg_pos ℤ) _
  exact (tateOrder_le v _).trans (hJ.trans (Nat.mul_le_mul_left _
    (placeOrderU_mono v (Nat.le_add_right _ _))))

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. The divisibility order of the
operators in the upper triangular exterior substitution goes to infinity. -/
private theorem tateUpperWeightGrowth (v : HeightOneSpectrum (𝓞 F)) (r : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, r ≤
      (residueChar v - 1) * placeOrderU v (placeIndexJ v + j) -
        tateOrder v (placeIndexJ v + j) := by
  let p := residueChar v
  let f := v.asIdeal.inertiaDeg ℤ
  let e := r + placeExponentC v + 1
  let N := placeJ p e f
  have hN : r + placeExponentC v ≤ (p - 1) * placeOrderU v N := by
    have h := placeJ_spec (residueChar_prime v) (v.asIdeal.inertiaDeg_pos ℤ) e
    have hle : r + placeExponentC v ≤ placeC e f := by
      rw [placeC_def]
      dsimp only [e]
      split_ifs <;> omega
    rw [placeOrderU_def]
    exact hle.trans h
  refine ⟨N, fun j hj => ?_⟩
  have hle := hN.trans (Nat.mul_le_mul_left (p - 1)
    (placeOrderU_mono v (show N ≤ placeIndexJ v + j by omega)))
  have horder := tateOrder_le v (placeIndexJ v + j)
  change r ≤ (p - 1) * placeOrderU v (placeIndexJ v+j) - _
  omega

private theorem tateOrder_reaches (v : HeightOneSpectrum (𝓞 F)) (J : ℕ) :
    ∃ j, J ≤ j ∧ tateOrder v j = placeExponentC v := by
  let f := v.asIdeal.inertiaDeg ℤ
  have hf : 0 < f := v.asIdeal.inertiaDeg_pos ℤ
  rw [placeExponentC_def, placeC_def]
  by_cases h : f = 1
  · refine ⟨J, le_rfl, ?_⟩
    change v.asIdeal.ramificationIdx ℤ - (if f ∣ J + 1 then 1 else 0) =
      (if f = 1 then v.asIdeal.ramificationIdx ℤ - 1 else v.asIdeal.ramificationIdx ℤ)
    simp only [h, one_dvd, ite_true]
  · refine ⟨f * J, ?_, ?_⟩
    · simpa only [one_mul] using Nat.mul_le_mul_right J (Nat.one_le_iff_ne_zero.mpr hf.ne')
    · have hnd : ¬ f ∣ f * J + 1 := by
        intro hd
        exact h (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_right f J)).mpr hd))
      change v.asIdeal.ramificationIdx ℤ - (if f ∣ f * J + 1 then 1 else 0) =
        (if f = 1 then _ else _)
      rw [ite_eq_right h, ite_eq_right hnd, Nat.sub_zero]

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "V" => w.adicCompletionIntegers H
local notation "LV" => (ULift (w.adicCompletionIntegers H) : Type 1)
local notation "CV" => CochainComplex (ModuleCat LV) ℤ
local notation "DV" => DerivedCategory (ModuleCat LV)
local notation "CB" => CochainComplex (ModuleCat (ULift (𝓞 H) : Type 1)) ℤ

private def chartTateX (π : V) (ch : FramedChart H)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
    (i : Fin ch.dim × ℕ) : Module.End V (ChartCompletion w π ch.ring.obj) :=
  (π ^ placeOrderU v i.2) • D i

/-- Paper: Complete (III.4.5.2.1) and (III.4.5.2.2), p. 345.
The divided Taylor derivatives extended to the chart completion, and the integral
Tate operators and scalars obtained from them. -/
private def IsChartTateOperators (π : V) (ch : FramedChart H)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
    (lam : ℕ → V) : Prop :=
  (∀ i j (r : ch.ring.obj),
    D (i,j) (chartCompletionMap w π ch.ring.obj r) =
      chartCompletionMap w π ch.ring.obj
        (frameTaylorDir ch.frame.ofFrameTaylor i (residueChar v ^ j) r)) ∧
  (∀ j, Associated (lam j) (π ^ tateOrder v j)) ∧
  (∀ i j, Commute (chartTateX (v := v) π ch D i) (chartTateX (v := v) π ch D j)) ∧
  (∀ i j, chartTateX (v := v) π ch D (i,j) ^ residueChar v =
    lam j • chartTateX (v := v) π ch D (i,j+1))

private def liftTateOperator {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (f : Module.End R A) : Module.End (ULift.{1} R) (ULift.{1} A) :=
  ((moduleCatLift R).map (ModuleCat.ofHom f)).hom

private theorem liftTateOperator_apply {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (f : Module.End R A) (x : A) :
    liftTateOperator f (ULift.up x) = ULift.up (f x) := rfl

private theorem liftTateOperator_smul {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (a : R) (f : Module.End R A) :
    liftTateOperator (a • f) = (ULift.up a : ULift.{1} R) • liftTateOperator f := rfl

private def liftedFrameDividedModel (M : IntegralModel c) (ch : FramedChart H) : CB :=
  ((moduleCatLift (𝓞 H)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((ComplexShape.embeddingUpNat.extendFunctor _).obj (frameDividedComplex M ch))

private theorem liftedFrameDividedModel_iso (M : IntegralModel c) (ch : FramedChart H) :
    Nonempty (DerivedCategory.Q.obj (liftedFrameDividedModel M ch) ≅
      deformedSpecialFibre M ch.ring) := by
  let K := (ComplexShape.embeddingUpNat.extendFunctor _).obj (frameDividedComplex M ch)
  refine ⟨((moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app K).symm ≪≫ ?_⟩
  have e := canonicalDiagonal M (chosenSiteModel M) ch
  rw [frameSpecialFibre_def] at e
  exact e

section

private theorem chartTateOperators_exist (M : IntegralModel c) (sg : LocalGround g v w)
    (π : V) (hπ : Irreducible π) (ch : FramedChart H) :
    ∃ (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
      (lam : ℕ → V), IsChartTateOperators (v := v) π ch D lam := by
  have hJ : chartUniformizerIdeal w π ch.ring.obj =
      (Ideal.span {π}).map (algebraMap V (V ⊗[𝓞 H] ch.ring.obj)) := by
    rw [chartUniformizerIdeal_def, Ideal.map_span, Set.image_singleton]
  obtain ⟨Φ, hΦ⟩ := extendFrameEnd _ _ hJ
  have : Module.IsTorsionFree (𝓞 H) ch.ring.obj := Module.Flat.isTorsionFree
  obtain ⟨lam, hlam, hc, hp⟩ := scaledTaylorRelations M ch.frame sg π hπ Φ
  let D (i : Fin ch.dim × ℕ) : Module.End V (ChartCompletion w π ch.ring.obj) :=
    Φ (frameTaylorDir ch.frame.ofFrameTaylor i.1 (residueChar v ^ i.2))
  exact ⟨D, lam, fun i j r => hΦ _ r, hlam, hc, hp⟩

private def frameAtPlace (M : IntegralModel c) (ch : FramedChart H) (w : HeightOneSpectrum (𝓞 H)) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ℤ :=
  ((ModuleCat.extendScalars.{1, 1, 1}
    (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (liftedFrameDividedModel M ch)

private theorem flat_frame_term (M : IntegralModel c) (ch : FramedChart H) (n : ℤ) :
    Module.Flat (𝓞 H)
      (((frameDividedComplex M ch).extend ComplexShape.embeddingUpNat).X n) := by
  let C := frameDividedComplex M ch
  let E := ComplexShape.embeddingUpNat
  by_cases h : ∃ i, E.f i = n
  · obtain ⟨i,hi⟩ := h
    rw [Module.Flat.equiv_iff (C.extendXIso E hi).toLinearEquiv]
    dsimp only [C]
    rw [frameDividedComplex_X]
    change Module.Flat (𝓞 H) (dividedDiffCochains M ch.ring.obj ch.dim i)
    obtain ⟨e,_⟩ := dividedDiffCochainsCoeff_equiv M (N := ch.ring.obj) (l := ch.dim) (a := i)
    have : Module.IsTorsionFree (𝓞 H) ch.ring.obj := Module.Flat.isTorsionFree
    exact Module.Flat.of_linearEquiv e
  have := ModuleCat.subsingleton_of_isZero (C.isZero_extend_X E n (not_exists.mp h))
  change Module.Flat (𝓞 H) ((C.extend E).X n)
  infer_instance

private theorem frameAtPlace_regular (M : IntegralModel c) (ch : FramedChart H)
    (π : V) (hπ : Irreducible π) (n : ℤ) :
    IsSMulRegular ((frameAtPlace M ch w).X n) (ULift.up π : LV) := by
  have := flat_frame_term M ch n
  exact regular_extension (algebraMap (𝓞 H) V) π hπ.ne_zero
    (((frameDividedComplex M ch).extend ComplexShape.embeddingUpNat).X n)

private theorem liftTateOperator_pow {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (f : Module.End R A) (n : ℕ) :
    liftTateOperator (f ^ n) = liftTateOperator f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

private theorem chartTate_reductions (π : V) (ch : FramedChart H)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj)) (lam : ℕ → V)
    (hOp : IsChartTateOperators (v := v) π ch D lam) :
    ∃ P, Nonempty (TateReductions (ULift.up π) (residueChar v)
      (fun i => liftTateOperator (chartTateX (v := v) π ch D i)) (ULift.up ∘ lam) P) := by
  have hp := (residueChar_prime v).one_lt
  refine tateReductions_exist _ _ _ _ hp (fun i j => congrArg liftTateOperator
    (hOp.2.2.1 i j).eq) (fun i => ?_) ?_
  · rw [← liftTateOperator_pow, hOp.2.2.2 i.1 i.2, liftTateOperator_smul]
    rfl
  intro r
  obtain ⟨N,hN⟩ := tateUpperWeightGrowth v ((residueChar v - 1) * r)
  refine ⟨placeIndexJ v + N, fun i hi a => ?_⟩
  have hle : r ≤ placeOrderU v i.2 := by
    have h := (hN N le_rfl).trans (Nat.sub_le _ _)
    exact (Nat.le_of_mul_le_mul_left h (Nat.sub_pos_of_lt hp)).trans (placeOrderU_mono v hi)
  obtain ⟨b,hb⟩ := pow_dvd_pow π hle
  refine ⟨ULift.up (b • D i a.down),congrArg ULift.up ?_⟩
  change chartTateX (v := v) π ch D i a.down = π ^ r • b • D i a.down
  rw [chartTateX,LinearMap.smul_apply,hb,mul_smul]

section AlgebraicComparison

/-- Paper: Complete Proposition III.4.2.3.3, (III.4.2.3.13), pp. 320–321.
The algebraic bar and Tate comparisons and the two homotopies, written
as matrices in the distribution basis. Each fixed input and distribution
can occur only at one output weight by homogeneity. All coefficient
families here are unrestricted and the generators are the single-coordinate
distributions themselves. -/
private theorem barTate_matrices (M : IntegralModel c) (sg : LocalGround g v w)
    {l : ℕ} {A : Type} [AddCommGroup A] [Module V A]
    (Z : (Fin l → ℕ) → Module.End V A) (h0 : Z 0 = 1)
    (hm : ∀ a b, Z a * Z b = algebraMap (𝓞 H) V (barMul M a b) • Z (a+b)) :
    Nonempty (DistributionComparison (endUp ∘ Z)
      (barRows (endUp ∘ Z) (fun a b => ULift.up (algebraMap (𝓞 H) V (barMul M a b))))
      (tateRows (residueChar v)
        (endUp ∘ fun i : Fin l × ℕ => Z (Pi.single i.1 (residueChar v ^ i.2)))
        (fun j => ULift.up (algebraMap (𝓞 H) V (barLambda M (residueChar v) j))))) := by
  sorry

end AlgebraicComparison

/-- Paper: Complete (III.4.5.2.3), p. 345. The homogeneous bar-to-Tate
comparison of III.4.2.3.3 after extension to the place and reduction modulo
each positive power of the uniformizer. The comparison maps are compatible
with the transition maps of these finite-level complexes. -/
private theorem frameTate_reductions (M : IntegralModel c) (sg : LocalGround g v w)
    (π : V) (hπ : Irreducible π) (ch : FramedChart H)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj)) (lam : ℕ → V)
    (hOp : IsChartTateOperators (v := v) π ch D lam)
    (P : ℕᵒᵖ ⥤ CV) (hP : TateReductions (ULift.up π) (residueChar v)
      (fun i => liftTateOperator (chartTateX (v := v) π ch D i)) (ULift.up ∘ lam) P) :
    ∃ f : quotientTower (ULift.up π) (frameAtPlace M ch w) ⟶ P,
      ∀ r : ℕ, QuasiIso (f.app (op r)) := by
  have hJ : chartUniformizerIdeal w π ch.ring.obj =
      (Ideal.span {π}).map (algebraMap V (V ⊗[𝓞 H] ch.ring.obj)) := by
    rw [chartUniformizerIdeal_def, Ideal.map_span, Set.image_singleton]
  obtain ⟨Φ,hΦ⟩ := extendFrameEnd _ _ hJ
  obtain ⟨e,he⟩ := extendedCompletion _ _ hJ
  let Z := fun a => Φ ((trivialConnectionOperators M ch.frame.ofFrameTaylor).op a)
  have hN (r : ℕ) : ∃ N : 𝓞 H, N ≠ 0 ∧ π ^ r ∣ algebraMap (𝓞 H) V N := by
    have hp := (residueChar_prime v).ne_zero
    have : NeZero (residueChar v) := ⟨hp⟩
    refine ⟨(residueChar v : 𝓞 H) ^ r, pow_ne_zero _ (Nat.cast_ne_zero.mpr hp), ?_⟩
    rw [map_pow,map_natCast]
    exact pow_dvd_pow_of_dvd (placeDigitUnits sg π hπ).1 r
  refine reductions_of_restricted M ch π hπ.ne_zero hN e Z ?_
    (frameAtPlace_regular M ch π hπ) hP ?_
  · intro a x
    rw [he,he]
    exact hΦ _ x
  · intro C T hC hT
    obtain ⟨h0,hm,⟨ht⟩⟩ := normalizeFrameTate M ch _ sg π hπ hJ Z (fun _ x => hΦ _ x)
      D hOp.1 lam T hOp.2.2.2 hT
    obtain ⟨cmp⟩ := barTate_matrices M sg Z h0 hm
    exact restrictBarTate hC ht cmp

end

/-- Paper: Complete (III.4.5.2.3), p. 345. The completion of the framed divided-difference
cochain model has the restricted Tate coordinates with the prescribed completed operators.
This is the comparison of the restricted bar and Tate resolutions on the adic tower. -/
private theorem completedFrameTateModel (M : IntegralModel c) (sg : LocalGround g v w)
    (π : V) (hπ : Irreducible π) (ch : FramedChart H) :
    ∃ (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
      (lam : ℕ → V) (K : CV),
      IsChartTateOperators (v := v) π ch D lam ∧
      Nonempty (TateCoordinates (ULift.up π) (residueChar v)
        (fun i => liftTateOperator (chartTateX (v := v) π ch D i)) (ULift.up ∘ lam) K) ∧
      Nonempty (DerivedCategory.Q.obj (completedAtPlaceB w π (liftedFrameDividedModel M ch)) ≅
        DerivedCategory.Q.obj K) := by
  obtain ⟨D, lam, hOp⟩ := chartTateOperators_exist M sg π hπ ch
  obtain ⟨P, ⟨hP⟩⟩ := chartTate_reductions π ch D lam hOp
  obtain ⟨f, hf⟩ := frameTate_reductions M sg π hπ ch D lam hOp P hP
  obtain ⟨q,hq⟩ := derivedToQuotients _ _ (frameAtPlace_regular M ch π hπ)
  have hc : IsAdicComplete (Ideal.span {π}) (ChartCompletion w π ch.ring.obj) :=
    completeExtendedIdeal π _ (chartUniformizerIdeal_def w π ch.ring.obj)
  have := completeUp π hc
  obtain ⟨hK, e⟩ := ofTateReductions _ _ _ _ _ P hP (q ≫ f)
    (fun r => by
      have := hq r
      have := hf r
      exact quasiIso_comp (q.app (op r)) (f.app (op r)))
  exact ⟨D, lam, limit P, hOp, hK, e⟩

/-- Transport the Tate comparison from the framed representative to the specified completion. -/
private theorem completedFrameTateModelAt (M : IntegralModel c) (sg : LocalGround g v w)
    (π : V) (hπ : Irreducible π) (ch : FramedChart H)
    (C : DV) (hC : IsCompletedAtPlace w π (deformedSpecialFibre M ch.ring) C) :
    ∃ (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
      (lam : ℕ → V) (K : CV),
      IsChartTateOperators (v := v) π ch D lam ∧
      Nonempty (TateCoordinates (ULift.up π) (residueChar v)
        (fun i => liftTateOperator (chartTateX (v := v) π ch D i)) (ULift.up ∘ lam) K) ∧
      Nonempty (C ≅ DerivedCategory.Q.obj K) := by
  obtain ⟨K₀, ⟨e₀⟩, ⟨eC⟩⟩ := (isCompletedAtPlace_def w π _ C).mp hC
  obtain ⟨eF⟩ := liftedFrameDividedModel_iso M ch
  obtain ⟨eComp⟩ := completedAtPlaceB_iso w π (e₀ ≪≫ eF.symm)
  obtain ⟨D, lam, K, hOp, hK, ⟨eK⟩⟩ := completedFrameTateModel M sg π hπ ch
  exact ⟨D, lam, K, hOp, hK, ⟨eC.symm ≪≫ eComp ≪≫ eK⟩⟩

section

private theorem liftRegular {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (t : A) (h : Function.Injective (fun b : B => algebraMap A B t * b)) :
    IsSMulRegular B t := by
  intro b c hbc
  exact h (by simpa only [Algebra.smul_def] using hbc)

/-- Paper: Complete (III.4.5.2.4) and (III.4.5.2.7), pp. 345–346. Compute the completed
Taylor maps on the monomial groups of the lift. This is the coefficient calculation with
the substitution (x_i+Z)^(p^j) - x_i^(p^j), before introducing exterior variables. -/
private theorem chartTaylor_digitAction
    (sg : LocalGround g v w) (π : V) (hπ : Irreducible π) (ch : FramedChart H)
    {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin ch.dim) V →ₐ[V] RJ)
    (incl : RJ →ₐ[V] ChartCompletion w π ch.ring.obj)
    (hJ : IsFrobeniusTwistLift π (residueChar v) (placeIndexJ v)
      (chartCoordinates w π ch) coord incl)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
    (hD : ∀ i j (r : ch.ring.obj), D (i,j) (chartCompletionMap w π ch.ring.obj r) =
      chartCompletionMap w π ch.ring.obj
        (frameTaylorDir ch.frame.ofFrameTaylor i (residueChar v ^ j) r)) :
    letI : NeZero (residueChar v) := ⟨(residueChar_prime v).ne_zero⟩
    DigitAction (residueChar v) (placeIndexJ v) (chartCoordinates w π ch) incl
      (fun j => π ^ placeOrderU v j) (chartTateX (v := v) π ch D) := by
  have hp := residueChar_prime v
  have : NeZero (residueChar v) := ⟨hp.ne_zero⟩
  obtain ⟨hpt, hdigit⟩ := placeDigitUnits sg π hπ
  have hr := liftRegular π hJ.torsionFree
  have hc : IsAdicComplete (Ideal.span {π}) RJ := by
    apply (IsAdicComplete.map_algebraMap_iff (Ideal.span {π}) _ (S := RJ)).mp
    rw [Ideal.map_span, Set.image_singleton]
    exact hJ.complete
  let y (i : Fin ch.dim) := coord (MvPolynomial.X i)
  have he : UnramifiedAt π y := by
    refine ⟨reducedCoordinateMap π coord, hJ.etale, fun a => ?_, reducedCoordinateMap_X π coord⟩
    rw [reducedCoordinateMap, MvPolynomial.eval₂Hom_C]
    rfl
  have hI : chartUniformizerIdeal w π ch.ring.obj =
      (Ideal.span {π}).map (algebraMap V (V ⊗[𝓞 H] ch.ring.obj)) := by
    rw [chartUniformizerIdeal_def, Ideal.map_span, Set.image_singleton]
  have := completeExtendedIdeal π _ (chartUniformizerIdeal_def w π ch.ring.obj)
  obtain ⟨d,hd,hd',_,_⟩ := completedTaylor π _ hI ch.frame (residueChar v) D hD
  have hDeq : D = (fun s => d s.1 (residueChar v ^ s.2)) := funext fun s => hd' s.1 s.2
  rw [hDeq]
  exact digitAction_of_taylor π y (chartCoordinates w π ch) incl hr he _ _ hp hpt hdigit
    hJ.incl_coord hJ.basis d hd _

end

/-- Paper: Complete Theorem III.4.5.2.1, p. 346. The successive decompositions into weights
modulo p for the first J pairs in each direction. The retract has restricted Tate coordinates
over R_J, with all original operator indices shifted by J. The complementary cochain complex
has the scalar null-homotopy supplied by the nonzero weights and the weight-zero kernels. -/
private theorem completedTate_removeLowerWeights
    (sg : LocalGround g v w) (π : V) (hπ : Irreducible π) (ch : FramedChart H)
    {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin ch.dim) V →ₐ[V] RJ)
    (incl : RJ →ₐ[V] ChartCompletion w π ch.ring.obj)
    (hJ : IsFrobeniusTwistLift π (residueChar v) (placeIndexJ v)
      (chartCoordinates w π ch) coord incl)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
    (lam : ℕ → V) (K : CV) (hOp : IsChartTateOperators (v := v) π ch D lam)
    (hLower : ∀ j < placeIndexJ v,
      (residueChar v - 1) * placeOrderU v j < placeExponentC v ∧
        (residueChar v - 1) * placeOrderU v j ≤ tateOrder v j)
    (hK : TateCoordinates (ULift.up π) (residueChar v)
      (fun i => liftTateOperator (chartTateX (v := v) π ch D i)) (ULift.up ∘ lam) K) :
    ∃ (Y : Fin ch.dim × ℕ → Module.End V RJ) (L T : CV),
      (∀ i j r, incl (Y (i,j) r) =
        chartTateX (v := v) π ch D (i,placeIndexJ v+j) (incl r)) ∧
      Nonempty (TateCoordinates (ULift.up π) (residueChar v)
        (fun i => liftTateOperator (Y i)) (fun j => ULift.up (lam (placeIndexJ v+j))) L) ∧
      Nonempty (K ≅ biprod L T) ∧
      Nonempty (Homotopy ((ULift.up (π ^ placeExponentC v) : LV) • 𝟙 T) 0) := by
  have hp := residueChar_prime v
  have : NeZero (residueChar v) := ⟨hp.ne_zero⟩
  have hr := liftRegular π hJ.torsionFree
  have ha := chartTaylor_digitAction sg π hπ ch coord incl hJ D hOp.1
  refine lowerTateDecomposition (residueChar v) (placeIndexJ v) (chartCoordinates w π ch)
    incl (chartTateX (v := v) π ch D) (fun j => π ^ placeOrderU v j) lam π
    (π ^ placeExponentC v) hp.one_lt hJ.basis ha hOp.2.2.1 hOp.2.2.2
    (fun j _ => hr.pow _) ?_ K ⟨hK⟩
  intro j hj
  obtain ⟨hlt, hle⟩ := hLower j hj
  rw [← pow_mul, Nat.mul_comm (placeOrderU v j)]
  exact ⟨pow_dvd_pow π hlt.le, (pow_dvd_pow π hle).trans (hOp.2.1 j).symm.dvd⟩

section

private theorem completedForms_coordinates {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
    {l : ℕ} (t c : S) [IsAdicComplete (Ideal.span {t}) A] (y : Fin l → A) (he : UnramifiedAt t y)
    (δ : Fin l → Derivation S A A) (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0)
    (U : Fin l → A ≃ₗ[S] A) (Z : Fin l → Module.End S A)
    (hZ : ∀ i a, Z i a = c • U i (δ i a))
    (hU : ∀ i j a, U i (U j a) = U j (U i a))
    (hc : ∀ i j, i ≠ j → ∀ a, U i (Z j a) = Z j (U i a)) :
    Nonempty (ExteriorCoordinates (fun i => liftTateOperator (Z i))
      (scaledDifferentialComplex (ULift.up c) (completedDeRhamComplex t A))) := by
  let C := KaehlerDifferential.deRhamComplex S A
  let F := termCompletion (Ideal.span {t}) ⋙ moduleCatLift S
  let E := ComplexShape.embeddingUpNat
  let iso (n : ℕ) := F.mapIso (C.extendXIso E (i := n) (i' := (n : ℤ)) rfl)
  refine liftedFormRows t y δ he hδ U Z c hZ hU hc _ ?_ (fun n => (iso n).toLinearEquiv) ?_
  · intro n hn
    exact ModuleCat.subsingleton_of_isZero (F.map_isZero (C.isZero_extend_X E n
      (fun i => show (i : ℤ) ≠ n by omega)))
  intro n x
  have h : F.map ((C.extend E).d n ((n+1 : ℕ) : ℤ)) ≫ (iso (n+1)).hom =
      (iso n).hom ≫ F.map (C.d n (n+1)) := by
    rw [C.extend_d_eq E (i := n) (j := n+1) (i' := (n : ℤ)) (j' := ((n+1 : ℕ) : ℤ)) rfl rfl,
      Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    change _ ≫ _ ≫ (iso (n+1)).inv ≫ (iso (n+1)).hom = _
    rw [Iso.inv_hom_id, Category.comp_id]
    rfl
  change (iso (n+1)).hom ((ULift.up c : ULift.{1} S) •
    F.map ((C.extend E).d n ((n+1 : ℕ) : ℤ)) x) = _
  rw [map_smul]
  have hx := congrArg (fun f => f x) h
  change (iso (n+1)).hom (F.map ((C.extend E).d n ((n+1 : ℕ) : ℤ)) x) =
    F.map (C.d n (n+1)) ((iso n).hom x) at hx
  rw [hx, KaehlerDifferential.deRhamComplex_d]
  rfl

/-- Paper: Complete (III.4.5.2.7), pp. 346–347. Finite exterior coordinates
on the completed differential forms of the lift. In direction i, change the
basis by the unit U_{i,J} relating the restricted Taylor map of order p^J
to the scaled partial derivative. -/
private theorem completedForms_taylorCoordinates
    (sg : LocalGround g v w) (π : V) (hπ : Irreducible π) (ch : FramedChart H)
    {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin ch.dim) V →ₐ[V] RJ)
    (incl : RJ →ₐ[V] ChartCompletion w π ch.ring.obj)
    (hJ : IsFrobeniusTwistLift π (residueChar v) (placeIndexJ v)
      (chartCoordinates w π ch) coord incl)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
    (hD : ∀ i j (r : ch.ring.obj), D (i,j) (chartCompletionMap w π ch.ring.obj r) =
      chartCompletionMap w π ch.ring.obj
        (frameTaylorDir ch.frame.ofFrameTaylor i (residueChar v ^ j) r))
    (Z : Fin ch.dim → Module.End V RJ)
    (hZ : ∀ i r, incl (Z i r) = chartTateX (v := v) π ch D (i,placeIndexJ v) (incl r)) :
    Nonempty (ExteriorCoordinates (fun i => liftTateOperator (Z i))
      (scaledDifferentialComplex (ULift.up (π ^ placeExponentS v)) (completedDeRhamComplex π RJ))) := by
  have hp := residueChar_prime v
  have : NeZero (residueChar v) := ⟨hp.ne_zero⟩
  have hpt := (placeDigitUnits sg π hπ).1
  have hr := liftRegular π hJ.torsionFree
  have hc : IsAdicComplete (Ideal.span {π}) RJ := by
    apply (IsAdicComplete.map_algebraMap_iff (Ideal.span {π}) _ (S := RJ)).mp
    rw [Ideal.map_span, Set.image_singleton]
    exact hJ.complete
  let y (i : Fin ch.dim) := coord (MvPolynomial.X i)
  have he : UnramifiedAt π y := by
    refine ⟨reducedCoordinateMap π coord, hJ.etale, fun a => ?_, reducedCoordinateMap_X π coord⟩
    rw [reducedCoordinateMap, MvPolynomial.eval₂Hom_C]
    rfl
  have hI : chartUniformizerIdeal w π ch.ring.obj =
      (Ideal.span {π}).map (algebraMap V (V ⊗[𝓞 H] ch.ring.obj)) := by
    rw [chartUniformizerIdeal_def, Ideal.map_span, Set.image_singleton]
  have := completeExtendedIdeal π _ (chartUniformizerIdeal_def w π ch.ring.obj)
  obtain ⟨d,hd,hd',hcomm,hfirst⟩ := completedTaylor π _ hI ch.frame (residueChar v) D hD
  have hq : Associated (π ^ (v.asIdeal.ramificationIdx ℤ * placeIndexJ v))
      ((residueChar v ^ placeIndexJ v : ℕ) : V) := by
    rw [pow_mul,Nat.cast_pow]
    obtain ⟨u,hu⟩ := residueChar_associated sg π hπ
    exact ⟨u ^ placeIndexJ v,by rw [Units.val_pow_eq_pow_val,← mul_pow,hu]⟩
  have hZ' (i : Fin ch.dim) (a : RJ) : incl (Z i a) =
      π ^ placeExponentS v • d i (residueChar v ^ placeIndexJ v) (incl a) := by
    rw [hZ, chartTateX, LinearMap.smul_apply, hd', placeExponentS_def, placeS_def]
    rfl
  obtain ⟨δ,U,hδ,hZU,hU,hcU⟩ := restrictedTaylorUnits π y _ (chartCoordinates w π ch) incl
    hr he hJ.incl_coord _ hq (fun _ hn hlt =>
      hpt.trans (Nat.cast_dvd_cast (hp.dvd_choose_pow hn.ne' hlt.ne))) hJ.basis d hd hcomm
    hfirst _ Z hZ'
  exact completedForms_coordinates π _ y he δ hδ U Z hZU hU hcU

end

/-- Paper: Complete Theorem III.4.5.2.1, pp. 346–347. The upper triangular substitution of the
remaining exterior generators, followed by the units U_{i,J} of (III.4.5.2.7), identifies
the remaining complex over R_J with the scaled forms and the explicit restricted sum of
the nonconstant Tate pair blocks. -/
private theorem completedTate_changeExterior
    (sg : LocalGround g v w) (π : V) (hπ : Irreducible π) (ch : FramedChart H)
    {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin ch.dim) V →ₐ[V] RJ)
    (incl : RJ →ₐ[V] ChartCompletion w π ch.ring.obj)
    (hJ : IsFrobeniusTwistLift π (residueChar v) (placeIndexJ v)
      (chartCoordinates w π ch) coord incl)
    (D : Fin ch.dim × ℕ → Module.End V (ChartCompletion w π ch.ring.obj))
    (lam : ℕ → V) (hOp : IsChartTateOperators (v := v) π ch D lam)
    (hUpper : ∀ j, tateOrder v (placeIndexJ v + j) ≤
      (residueChar v - 1) * placeOrderU v (placeIndexJ v + j))
    (hGrowth : ∀ r : ℕ, ∃ N : ℕ, ∀ j ≥ N, r ≤
      (residueChar v - 1) * placeOrderU v (placeIndexJ v + j) -
        tateOrder v (placeIndexJ v + j))
    (Y : Fin ch.dim × ℕ → Module.End V RJ)
    (hY : ∀ i j r, incl (Y (i,j) r) =
        chartTateX (v := v) π ch D (i,placeIndexJ v+j) (incl r))
    (L : CV) (hL : TateCoordinates (ULift.up π) (residueChar v)
      (fun i => liftTateOperator (Y i)) (fun j => ULift.up (lam (placeIndexJ v+j))) L) :
    let A := scaledDifferentialComplex (ULift.up (π ^ placeExponentS v)) (completedDeRhamComplex π RJ)
    Nonempty (L ≅ biprod A (tatePairComplement (ULift.up π)
      (fun i : Fin ch.dim × ℕ => ULift.up (lam (placeIndexJ v+i.2))) A)) := by
  have hp := residueChar_prime v
  have : NeZero (residueChar v) := ⟨hp.ne_zero⟩
  have hr := liftRegular π hJ.torsionFree
  obtain ⟨d⟩ := upperDivision_of_basis π hr (residueChar v) (placeIndexJ v) hp.one_lt
    (chartCoordinates w π ch) incl hJ.basis D lam (placeOrderU v) (tateOrder v)
    hOp.2.1 hUpper hGrowth Y hOp.2.2.1 hOp.2.2.2 hY
  let A := fun i => liftTateOperator (d.A i)
  have hd (i : Fin ch.dim × ℕ) :
      (ULift.up (lam (placeIndexJ v+i.2)) : LV) • A i =
        liftTateOperator (Y i) ^ (residueChar v - 1) := by
    rw [← liftTateOperator_pow, ← d.division, liftTateOperator_smul]
  have hn (i : Fin ch.dim × ℕ) : A i * liftTateOperator (Y i) =
      liftTateOperator (Y (tateNext i)) := congrArg liftTateOperator (d.next i)
  have hc (i j : Fin ch.dim × ℕ) : Commute (A i) (liftTateOperator (Y j)) :=
    congrArg liftTateOperator (d.commute i j).eq
  have hA (i j : Fin ch.dim × ℕ) : Commute (A i) (A j) :=
    congrArg liftTateOperator (d.commuteA i j).eq
  have ha (r : ℕ) : ∃ N : ℕ, ∀ i : Fin ch.dim × ℕ, N ≤ i.2 →
      ∃ Z : Module.End LV (ULift.{1} RJ), A i = (ULift.up π : LV) ^ r • Z := by
    obtain ⟨N,hN⟩ := d.decay r
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨Z,hZ⟩ := hN i hi
    exact ⟨liftTateOperator Z, congrArg liftTateOperator hZ⟩
  obtain ⟨eL⟩ := separateExterior A _ _ _ _ hd hn hc hA ha hL
  obtain ⟨eA⟩ := completedForms_taylorCoordinates sg π hπ ch coord incl hJ D hOp.1
    (fun i => Y (i,0)) (fun i => hY i 0)
  exact SeparatedCoordinates.decomposition _ eL eA

private theorem integralTateNormalForm (M : IntegralModel c) (sg : LocalGround g v w)
    (π : V) (hπ : Irreducible π) (ch : FramedChart H)
    {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin ch.dim) V →ₐ[V] RJ)
    (incl : RJ →ₐ[V] ChartCompletion w π ch.ring.obj)
    (hJ : IsFrobeniusTwistLift π (residueChar v) (placeIndexJ v)
      (chartCoordinates w π ch) coord incl)
    (C : DV) (hC : IsCompletedAtPlace w π (deformedSpecialFibre M ch.ring) C) :
    let A := scaledDifferentialComplex (ULift.up (π ^ placeExponentS v)) (completedDeRhamComplex π RJ)
    ∃ (lam : ℕ → V) (T : CV), (∀ j, Associated (lam j) (π ^ tateOrder v j)) ∧
      Nonempty (C ≅ DerivedCategory.Q.obj (biprod (biprod A (tatePairComplement (ULift.up π)
        (fun i : Fin ch.dim × ℕ => ULift.up (lam (placeIndexJ v+i.2))) A)) T)) ∧
      Nonempty (Homotopy ((ULift.up (π ^ placeExponentC v) : LV) • 𝟙 T) 0) := by
  obtain ⟨D, lam, K, hOp, ⟨hK⟩, ⟨eK⟩⟩ := completedFrameTateModelAt M sg π hπ ch C hC
  obtain ⟨Y, L, T, hY, ⟨hL⟩, ⟨eSplit⟩, hT⟩ :=
    completedTate_removeLowerWeights sg π hπ ch coord incl hJ D lam K hOp
      (tateLowerWeightBounds v) hK
  obtain ⟨eTail⟩ := completedTate_changeExterior sg π hπ ch coord incl hJ D lam hOp
    (tateUpperWeightBounds v) (tateUpperWeightGrowth v) Y hY L hL
  exact ⟨lam, T, hOp.2.1, ⟨eK ≪≫
    DerivedCategory.Q.mapIso (eSplit ≪≫ biprod.mapIso eTail (Iso.refl _))⟩, hT⟩

end ChartTate

section
variable {V T : Type} [CommRing V] [CommRing T] [Algebra V T]

private def extendEvaluation (π : V) [IsAdicComplete (Ideal.span {π}) V] (ev : T →ₐ[V] V) :
    AdicCompletion (Ideal.span {algebraMap V T π}) T →ₐ[V] V := by
  let I := Ideal.span {algebraMap V T π}
  let J := Ideal.span {π}
  have h : I.map ev.toRingHom ≤ J := by
    rw [Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev.commutes,
      Algebra.algebraMap_self_apply]
  refine { AdicCompletion.liftOfComplete ev.toRingHom h with commutes' := ?_ }
  intro r
  change AdicCompletion.liftOfComplete ev.toRingHom h (AdicCompletion.of I T (algebraMap V T r)) = r
  rw [AdicCompletion.liftOfComplete_of, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ev.commutes, Algebra.algebraMap_self_apply]

end


section LineEvaluation

variable {H : Type} [Field H] [NumberField H]

/-- Evaluation at the origin of the completed affine line. -/
private def chartCompletionAtOrigin (w : HeightOneSpectrum (𝓞 H))
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) :
    ChartCompletion w π (polynomialChart H 1).ring.obj →ₐ[w.adicCompletionIntegers H]
      w.adicCompletionIntegers H := by
  let V := w.adicCompletionIntegers H
  have : IsAdicComplete (Ideal.span {π}) V := hπ.maximalIdeal_eq ▸ inferInstance
  let ev : MvPolynomial (Fin 1) (𝓞 H) →ₐ[𝓞 H] V := MvPolynomial.aeval (fun _ ↦ 0)
  exact extendEvaluation π
    (Algebra.TensorProduct.lift (AlgHom.id V V) ev (fun _ _ ↦ Commute.all _ _))

end LineEvaluation

section TargetProofs

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "V" => w.adicCompletionIntegers H
local notation "LV" => (ULift (w.adicCompletionIntegers H) : Type 1)
local notation "CV" => CochainComplex (ModuleCat LV) ℤ
local notation "DV" => DerivedCategory (ModuleCat LV)

private theorem integralDecomposition_fromNormalForm (M : IntegralModel c)
    (sg : LocalGround g v w) (π : V) (hπ : Irreducible π)
    (ch : FramedChart H) {RJ : Type} [CommRing RJ] [Algebra V RJ]
    (coord : MvPolynomial (Fin ch.dim) V →ₐ[V] RJ)
    (incl : RJ →ₐ[V] ChartCompletion w π ch.ring.obj)
    (hJ : IsFrobeniusTwistLift π (residueChar v) (placeIndexJ v)
      (chartCoordinates w π ch) coord incl)
    (C : DV) (hC : IsCompletedAtPlace w π (deformedSpecialFibre M ch.ring) C) :
    ∃ T : DV,
      Nonempty (C ≅ biprod (scaledContinuousDeRham π (placeExponentS v) RJ) T) ∧
      ∀ n : ℤ, (ULift.up (π ^ placeExponentC v) : LV) •
        𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{1} LV) n).obj T) = 0 := by
  obtain ⟨lam, T, horder, ⟨e⟩, ⟨hT⟩⟩ := integralTateNormalForm M sg π hπ ch coord incl hJ C hC
  let A := scaledDifferentialComplex (ULift.up (π ^ placeExponentS v)) (completedDeRhamComplex π RJ)
  let mu (i : Fin ch.dim × ℕ) : LV := ULift.up (lam (placeIndexJ v+i.2))
  let a : LV := ULift.up (π ^ placeExponentC v)
  let B := tatePairComplement (ULift.up π) mu A
  have hdvd (i : Fin ch.dim × ℕ) : mu i ∣ a := by
    exact map_dvd (ULift.ringEquiv.symm.toRingHom)
      ((horder _).dvd.trans (pow_dvd_pow π (tateOrder_le v _)))
  obtain ⟨hB⟩ := tatePairComplement_nullHomotopy (ULift.up π) a mu A hdvd
  exact derivedDecomposition_of_cochainSplit a (biprod (biprod A B) T) A (biprod B T) C
    (scaledContinuousDeRham π (placeExponentS v) RJ) e (Iso.refl _)
    (biprod.associator A B T) (biprodScalarNullHomotopy a B T hB hT)

private theorem associatedUp {R : Type} [CommRing R] {x y : R} (h : Associated x y) :
    Associated (ULift.up x : ULift.{1} R) (ULift.up y) :=
  h.map ULift.ringEquiv.symm.toRingHom

private theorem integralDecomposition_fromTate_line (M : IntegralModel c)
    (sg : LocalGround g v w) (π : V) (hπ : Irreducible π)
    (ch : FramedChart H) (i : Fin ch.dim)
    (ev : ChartCompletion w π ch.ring.obj →ₐ[V] V)
    (C : DV) (hC : IsCompletedAtPlace w π (deformedSpecialFibre M ch.ring) C)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ N : ModuleCat.{1} LV,
      Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{1} LV) (2 * (m : ℤ))).obj C ≅
        biprod (ModuleCat.of LV (LV ⧸ Ideal.span {(ULift.up (π ^ placeExponentC v) : LV)})) N) := by
  obtain ⟨D, lam, K, hOp, ⟨hK⟩, ⟨eK⟩⟩ := completedFrameTateModelAt M sg π hπ ch C hC
  obtain ⟨j, hj, hjc⟩ := tateOrder_reaches v (placeIndexJ v)
  let k : Fin ch.dim × ℕ := (i, j)
  let p := residueChar v
  let t : LV := ULift.up π
  let a : LV := ULift.up (π ^ placeExponentC v)
  let X (q : Fin ch.dim × ℕ) := liftTateOperator (chartTateX (v := v) π ch D q)
  let x : ULift.{1} (ChartCompletion w π ch.ring.obj) := ULift.up 1
  let detect : ULift.{1} (ChartCompletion w π ch.ring.obj) →ₗ[LV] LV ⧸ Ideal.span {a} :=
    (Ideal.Quotient.mkₐ LV (Ideal.span {a})).toLinearMap.comp
      ((moduleCatLift V).map (ModuleCat.ofHom ev.toLinearMap)).hom
  have hx (q : Fin ch.dim × ℕ) : X q x = 0 := by
    have hn : p ^ q.2 ≠ 0 := pow_ne_zero _ (residueChar_prime v).ne_zero
    have hd : frameTaylorDir ch.frame.ofFrameTaylor q.1 (p ^ q.2) (1 : ch.ring.obj) = 0 := by
      simp only [frameTaylorDir, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
        LinearMap.restrictScalars_apply, PowerSeries.coeff_one, ite_eq_right hn]
    have hD := hOp.1 q.1 q.2 (1 : ch.ring.obj)
    rw [map_one, hd, map_zero] at hD
    change liftTateOperator (chartTateX (v := v) π ch D q) (ULift.up 1) = 0
    rw [liftTateOperator_apply, chartTateX, LinearMap.smul_apply, hD, smul_zero]
    rfl
  have hdet : detect x = 1 := by
    change Ideal.Quotient.mk _ (ULift.up (ev 1)) = 1
    rw [map_one]
    rfl
  have hassoc : Associated (ULift.up (lam k.2) : LV) a := by
    change Associated (ULift.up (lam j) : LV) (ULift.up (π ^ placeExponentC v))
    rw [← hjc]
    exact associatedUp (hOp.2.1 j)
  have hsize : placeExponentC v ≤ placeOrderU v j * (p - 1) := by
    have h := tateUpperWeightBounds v (j - placeIndexJ v)
    rw [Nat.add_sub_of_le hj, hjc, Nat.mul_comm] at h
    exact h
  have hX : X k = (t ^ placeOrderU v j) • liftTateOperator (D k) := by
    change liftTateOperator ((π ^ placeOrderU v j) • D k) = _
    rw [liftTateOperator_smul]
    rfl
  have hkill (y : ULift.{1} (ChartCompletion w π ch.ring.obj)) :
      detect ((X k ^ (p - 1)) y) = 0 := by
    rw [hX]
    exact detector_kills_scaled_power t (placeExponentC v) (placeOrderU v j) (p-1)
      hsize (liftTateOperator (D k)) detect y
  obtain ⟨N, ⟨e⟩⟩ := tateHomologySummand t a p (residueChar_prime v).one_lt X (ULift.up ∘ lam)
    K hK k hassoc x hx detect hdet hkill m (by omega)
  let Hn := DerivedCategory.homologyFunctor (ModuleCat.{1} LV) (2 * (m : ℤ))
  exact ⟨N, ⟨Hn.mapIso eK ≪≫
    (DerivedCategory.homologyFunctorFactors _ (2 * (m : ℤ))).app K ≪≫ e⟩⟩

end TargetProofs

end IntegralDecompositionProofs

section IntegralDecompositionSection

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Theorem III.4.5.2.1 ("The integral decomposition at a place"), (III.4.5.2.6),
p. 346. For the given frame `ch = (R, g)` at a place `w ∣ v` with uniformizer `ϖ = ϖ_w` of
`V = 𝒪_{H_w}`, let `C_{0,w} = LΛ_w C_0(R) ∈ D(V)` (the object `C`, determined up to isomorphism by
`hC`), let `R_0 = R̂_w` and let `R_J` be the formally étale lift of the relative `p^J`-Frobenius
twist of `R_0/p` over `V/p` with coordinates `x_{i,J} = x_i^{p^J}` (the data `coord`, `incl`
with `hJ`), where `J = placeIndexJ v`, `s = placeExponentS v` and `c = placeExponentC v`. Then there
is a decomposition in `D(V)`
`C_{0,w} ≃ (Ω̂•_{R_J/V}, ϖ^s d) ⊕ T` with `ϖ^c H^n(T) = 0` for all `n`.

The complexes live on universe-lifted modules `ULift V`; `Ω̂•_{R_J/V}` is the complex of continuous
differentials of the `ϖ`-adically complete algebra `R_J` (derived `ϖ`-adic completion of the Kähler
de Rham complex, see `completedDeRhamComplex`: the completion is applied termwise to the forms, as on
p. 345, not as a derived completion of the whole complex). -/
theorem integralDecomposition {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (ch : FramedChart H) {RJ : Type} [CommRing RJ] [Algebra (w.adicCompletionIntegers H) RJ]
    (coord : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H] RJ)
    (incl : RJ →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj)
    (hJ : IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v)
      (chartCoordinates w ϖ_w ch) coord incl)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (hC : IsCompletedAtPlace w ϖ_w (deformedSpecialFibre M ch.ring) C) :
    ∃ T : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))),
      Nonempty (C ≅ biprod (scaledContinuousDeRham ϖ_w (placeExponentS v) RJ) T) ∧
      ∀ n : ℤ, (ULift.up (ϖ_w ^ placeExponentC v) : ULift.{1} (w.adicCompletionIntegers H)) •
        𝟙 ((DerivedCategory.homologyFunctor
          (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) n).obj T) = 0 := by
  exact integralDecomposition_fromNormalForm M sg ϖ_w hϖ ch coord incl hJ C hC

/-- Paper: Complete Theorem III.4.5.2.1 (last assertion), p. 346. For `c > 0` and `R = B[x]` (the
standard framed chart of the affine line), every `H^{2m}(C_{0,w})`, `m ≥ 1`, contains
`V/ϖ^c` as a direct summand. -/
theorem integralDecomposition_line {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (hc : 0 < placeExponentC v)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (hC : IsCompletedAtPlace w ϖ_w (deformedSpecialFibre M (polynomialChart H 1).ring) C)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ N : ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)),
      Nonempty ((DerivedCategory.homologyFunctor
          (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) (2 * (m : ℤ))).obj C ≅
        biprod (ModuleCat.of (ULift.{1} (w.adicCompletionIntegers H))
          (ULift.{1} (w.adicCompletionIntegers H) ⧸
            Ideal.span {(ULift.up (ϖ_w ^ placeExponentC v) :
              ULift.{1} (w.adicCompletionIntegers H))})) N) := by
  let ch := polynomialChart H 1
  have hi : 0 < ch.dim := by
    change 0 < (polynomialChart H 1).dim
    rw [polynomialChart_dim]
    exact Nat.one_pos
  exact integralDecomposition_fromTate_line M sg ϖ_w hϖ ch ⟨0, hi⟩
    (chartCompletionAtOrigin w ϖ_w hϖ) C hC m hm

end IntegralDecompositionSection

/-! ### Example III.4.5.2.2: a ramified quadratic place -/

section RamifiedQuadraticExample

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Example III.4.5.2.2 ("A ramified quadratic place"), p. 347. For `e = 2`,
`f = 1` one has `c = 1`, `u_0 = 0`, `u_1 = 1`, so `J = 1` also for `p = 2`, and `s = u_1 = 1`. -/
theorem ramifiedQuadratic_localIndices (v : HeightOneSpectrum (𝓞 F))
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    placeExponentC v = 1 ∧ placeOrderU v 0 = 0 ∧ placeOrderU v 1 = 1 ∧ placeIndexJ v = 1 ∧
      placeExponentS v = 1 := by
  have hP := placeParameters_totallyRamified_quadratic v he hf
  simp only [Prod.mk.injEq] at hP
  obtain ⟨hJ, hS, -, -⟩ := hP
  have hp := residueChar_prime v
  refine ⟨?_, ?_, ?_, hJ, hS⟩
  · rw [placeExponentC_def, he, hf, placeC_def]
    simp
  · rw [placeOrderU_def, hf]
    exact placeU_zero hp one_pos
  · rw [placeOrderU_def, hf]
    have h := placeU_succ hp (one_pos : 0 < 1) 0
    rw [placeU_zero hp one_pos] at h
    simpa using h

section QuadraticOperators

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

private theorem sw340_n03_natUnit (sg : LocalGround g v w) (n : ℕ) (hn : ¬ residueChar v ∣ n) :
    IsUnit (n : w.adicCompletionIntegers H) := by
  have hu : IsUnit (n : v.adicCompletionIntegers F) := by
    rw [v.isUnit_natCast_adicCompletionIntegers_iff, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast, CharP.cast_eq_zero_iff _ (residueChar v)]
    exact hn
  simpa only [map_natCast] using hu.map sg.intMap

-- For residue degree one, dividing p! by π leaves exactly the exponent c = e − 1.
private theorem sw340_n03_factorial (sg : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    Associated (π ^ (placeExponentC v + 1))
      ((residueChar v).factorial : w.adicCompletionIntegers H) := by
  rw [placeExponentC_def, placeC_def, ite_eq_left hf,
    Nat.sub_add_cancel (v.asIdeal.ramificationIdx_pos ℤ)]
  have hp := residueChar_prime v
  have hn : (residueChar v : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨e, hspan⟩ :=
    v.exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow (K := F) hn
  have hv := v.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow hspan
  have hv' : Valued.v (algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F (residueChar v : 𝓞 F))) = WithZero.exp (-(e : ℤ)) := by
    rw [v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
    exact hv
  simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hn,
    ← ramificationIdx_eq_multiplicity_residueChar v, WithZero.exp_inj] at hv'
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  rw [map_natCast, ht.maximalIdeal_eq, (by omega : e = v.asIdeal.ramificationIdx ℤ)] at hspan
  have hm := congrArg (Ideal.map sg.intMap) hspan
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, localUniformizer_span_eq_maximalIdeal sg t ht, hπ.maximalIdeal_eq,
    Ideal.span_singleton_pow] at hm
  rw [← Nat.mul_factorial_pred hp.ne_zero, Nat.cast_mul]
  refine (Ideal.span_singleton_eq_span_singleton.mp hm.symm).trans
    (associated_mul_unit_right _ _ (sw340_n03_natUnit sg _ ?_))
  rw [hp.dvd_factorial]
  exact Nat.not_le.mpr (Nat.sub_lt hp.pos Nat.one_pos)

private theorem sw340_n03_choose (p n : ℕ) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    (Nat.choose (p * n - 1) (p - 1) : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hlt := Nat.sub_lt hp.pos Nat.one_pos
  have hmod : (p * n - 1) % p = p - 1 := by
    have hpn := Nat.mul_le_mul_left p hn
    rw [Nat.mul_one] at hpn
    have := hp.pos
    have heq : p * n - 1 = p * (n - 1) + (p - 1) := by
      rw [Nat.mul_sub_one]
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := p * n - 1) (k := p - 1)
  rw [hmod, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_self, Nat.choose_zero_right,
    one_mul] at h
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

private theorem sw340_n03_hasse {V : Type} [CommRing V] (π : V)
    (p n : ℕ) (hp : 0 < p) (hn : 1 ≤ n) :
    π • Polynomial.hasseDeriv p ((Polynomial.X ^ p : Polynomial V) ^ n) =
      (π * (n * Nat.choose (p * n - 1) (p - 1) : V)) •
        (Polynomial.X ^ p : Polynomial V) ^ (n - 1) := by
  have h := Nat.add_one_mul_choose_eq (p * n - 1) (p - 1)
  rw [Nat.sub_add_cancel (Nat.mul_pos hp hn), Nat.sub_add_cancel hp,
    Nat.mul_assoc, Nat.mul_comm _ p] at h
  have heq := Nat.mul_left_cancel hp h
  rw [← pow_mul, ← pow_mul, Nat.mul_sub_one, Polynomial.X_pow_eq_monomial,
    Polynomial.hasseDeriv_monomial, ← heq, Nat.cast_mul, mul_smul]
  simp only [Polynomial.X_pow_eq_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_one]

end QuadraticOperators

/-- Paper: Complete Example III.4.5.2.2, p. 347. In `e = 2`, `f = 1` the first two operators on
`V[x]` are `X_0 = ∂_x` and `X_1 = ϖ ∂_x^{[p]}` (`∂^{[p]}` the `p`-th Hasse derivative), and
* `X_0^p = (p!/ϖ) X_1` where the coefficient `p!/ϖ` has valuation one, i.e. is a unit multiple
  of `ϖ`;
* `X_1((x^p)^n) = ϖ n binom(pn-1, p-1) (x^p)^{n-1}` for `n ≥ 1`, where the binomial coefficient
  is a unit of `V` congruent to one modulo `p`. -/
theorem ramifiedQuadratic_operators {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    ∃ lam : w.adicCompletionIntegers H,
      lam * ϖ_w = ((residueChar v).factorial : w.adicCompletionIntegers H) ∧
      (∃ u : (w.adicCompletionIntegers H)ˣ, lam = u * ϖ_w) ∧
      (∀ f : Polynomial (w.adicCompletionIntegers H),
        (Polynomial.derivative)^[residueChar v] f =
          lam • (ϖ_w • Polynomial.hasseDeriv (residueChar v) f)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ϖ_w • Polynomial.hasseDeriv (residueChar v)
            ((Polynomial.X ^ residueChar v : Polynomial (w.adicCompletionIntegers H)) ^ n) =
          (ϖ_w * (n * Nat.choose (residueChar v * n - 1) (residueChar v - 1) :
              w.adicCompletionIntegers H)) •
            (Polynomial.X ^ residueChar v : Polynomial (w.adicCompletionIntegers H)) ^ (n - 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (Nat.choose (residueChar v * n - 1) (residueChar v - 1) : ZMod (residueChar v)) = 1 ∧
          IsUnit (Nat.choose (residueChar v * n - 1) (residueChar v - 1) :
            w.adicCompletionIntegers H)) := by
  obtain ⟨hc, -⟩ := ramifiedQuadratic_localIndices v he hf
  obtain ⟨u, hu⟩ := sw340_n03_factorial sg ϖ_w hϖ hf
  rw [hc, pow_succ, pow_one] at hu
  have hlam : ((u : w.adicCompletionIntegers H) * ϖ_w) * ϖ_w =
      ((residueChar v).factorial : w.adicCompletionIntegers H) := by
    rw [mul_assoc, mul_comm, hu]
  have hp := residueChar_prime v
  refine ⟨u * ϖ_w, hlam, ⟨u, rfl⟩, ?_, fun n hn ↦ sw340_n03_hasse ϖ_w _ n hp.pos hn, ?_⟩
  · intro f
    rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, smul_smul,
      hlam, Nat.cast_smul_eq_nsmul]
  · intro n hn
    have h := sw340_n03_choose _ n hp hn
    let : Fact (residueChar v).Prime := ⟨hp⟩
    refine ⟨h, sw340_n03_natUnit sg _ ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, h]
    exact one_ne_zero

/-- Paper: Complete Example III.4.5.2.2, p. 347 (and Theorem III.4.5.2.1). For `e = 2`, `f = 1`
the summand of forms is `(Ω̂•_{R_1/V}, ϖ d)`: the decomposition of Theorem III.4.5.2.1 reads
`C_{0,w} ≃ (Ω̂•_{R_1/V}, ϖ d) ⊕ T` with `ϖ H^n(T) = 0`, for the lift `R_1` of the `p`-Frobenius
twist. -/
theorem ramifiedQuadratic_decomposition {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H)
    (hϖ : Irreducible ϖ_w)
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1)
    (ch : FramedChart H) {R₁ : Type} [CommRing R₁] [Algebra (w.adicCompletionIntegers H) R₁]
    (coord : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H] R₁)
    (incl : R₁ →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj)
    (hJ : IsFrobeniusTwistLift ϖ_w (residueChar v) 1 (chartCoordinates w ϖ_w ch) coord incl)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (hC : IsCompletedAtPlace w ϖ_w (deformedSpecialFibre M ch.ring) C) :
    ∃ T : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))),
      Nonempty (C ≅ biprod (scaledContinuousDeRham ϖ_w 1 R₁) T) ∧
      ∀ n : ℤ, (ULift.up ϖ_w : ULift.{1} (w.adicCompletionIntegers H)) •
        𝟙 ((DerivedCategory.homologyFunctor
          (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) n).obj T) = 0 := by
  obtain ⟨hc, -, -, hJ1, hs⟩ := ramifiedQuadratic_localIndices v he hf
  have hJ' : IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v) (chartCoordinates w ϖ_w ch)
      coord incl := by rw [hJ1]; exact hJ
  obtain ⟨T, hT, hTc⟩ := integralDecomposition M sg ϖ_w hϖ ch coord incl hJ' C hC
  rw [hs] at hT
  refine ⟨T, hT, fun n ↦ ?_⟩
  have := hTc n
  rwa [hc, pow_one] at this

/-- Paper: Complete Example III.4.5.2.2 (last sentence), p. 347. On the line `R = B[x]` there is in
addition a copy of `V/ϖ` in every positive even degree of `C_{0,w}`, for `e = 2`, `f = 1`. -/
theorem ramifiedQuadratic_line {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (hC : IsCompletedAtPlace w ϖ_w (deformedSpecialFibre M (polynomialChart H 1).ring) C)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ N : ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)),
      Nonempty ((DerivedCategory.homologyFunctor
          (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) (2 * (m : ℤ))).obj C ≅
        biprod (ModuleCat.of (ULift.{1} (w.adicCompletionIntegers H))
          (ULift.{1} (w.adicCompletionIntegers H) ⧸
            Ideal.span {(ULift.up ϖ_w : ULift.{1} (w.adicCompletionIntegers H))})) N) := by
  obtain ⟨hc, -⟩ := ramifiedQuadratic_localIndices v he hf
  have hc0 : 0 < placeExponentC v := by rw [hc]; exact Nat.one_pos
  obtain ⟨N, hN⟩ := integralDecomposition_line M sg ϖ_w hϖ hc0 C hC m hm
  rw [hc, pow_one] at hN
  exact ⟨N, hN⟩

end RamifiedQuadraticExample

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

section WitnessHelpers

private theorem sw340_n03_completion {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (π : v.adicCompletionIntegers K)
    (Z : DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 K)))) :
    ∃ C, IsCompletedAtPlace v π Z C := by
  let L := DerivedCategory.Q.objPreimage Z
  refine ⟨DerivedCategory.Q.obj (completedAtPlaceB v π L), ?_⟩
  rw [isCompletedAtPlace_def]
  exact ⟨L, ⟨DerivedCategory.Q.objObjPreimageIso Z⟩, ⟨Iso.refl _⟩⟩

private theorem sw340_n03_degreeOne {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (h : v.asIdeal.absNorm = residueChar v) :
    v.asIdeal.inertiaDeg ℤ = 1 := by
  apply Nat.pow_right_injective (residueChar_prime v).two_le
  exact (absNorm_eq_residueChar_pow_inertiaDeg v).symm.trans (h.trans (pow_one _).symm)

variable {V A : Type} [CommRing V] [CommRing A] [Algebra V A]

private theorem sw340_n03_nonunitCompletion (π : V) (ev : A →ₐ[V] V) (hπ : ¬ IsUnit π) :
    ¬ IsUnit (algebraMap V (AdicCompletion (Ideal.span {algebraMap V A π}) A) π) := by
  let I := Ideal.span {algebraMap V A π}
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ by
    have hu := (Ideal.span_singleton_eq_top.mp h).map ev
    rw [ev.commutes, Algebra.algebraMap_self_apply] at hu
    exact hπ hu
  intro hu
  have hz : AdicCompletion.evalOneₐ I (algebraMap V (AdicCompletion I A) π) = 0 := by
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  exact (hu.map (AdicCompletion.evalOneₐ I)).ne_zero hz

private theorem sw340_n03_nonunitLine {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (π : v.adicCompletionIntegers K) (hπ : Irreducible π) :
    ¬ IsUnit (algebraMap (v.adicCompletionIntegers K)
      (ChartCompletion v π (polynomialChart K 1).ring.obj) π) := by
  let W := v.adicCompletionIntegers K
  let ev : MvPolynomial (Fin 1) (𝓞 K) →ₐ[𝓞 K] W := MvPolynomial.aeval (fun _ ↦ 0)
  exact sw340_n03_nonunitCompletion π
    (Algebra.TensorProduct.lift (AlgHom.id W W) ev (fun _ _ ↦ Commute.all _ _)) hπ.not_isUnit

private theorem sw340_n03_divisible (π : V) {X Y : ModuleCat.{0} V} (f : X ⟶ Y)
    (hm : Mono ((termCompletion (Ideal.span {π})).map f)) (x : X) (hx : f.hom x = 0) :
    ∃ y : X, π • y = x := by
  have hinj : Function.Injective (AdicCompletion.map (Ideal.span {π}) f.hom) :=
    (ModuleCat.mono_iff_injective _).mp hm
  have hzero : AdicCompletion.of (Ideal.span {π}) X x = 0 :=
    hinj (by rw [AdicCompletion.map_of, hx, map_zero, map_zero])
  have h := congrArg (AdicCompletion.eval (Ideal.span {π}) X 1) hzero
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨y, -, hy⟩ := h
  exact ⟨y, hy⟩

-- The constant 0-form survives even the first quotient of the completion.
private theorem sw340_n03_constant (π : V) (hπ : ¬ IsUnit (algebraMap V A π)) :
    ¬ Mono ((termCompletion (Ideal.span {π})).map
      ((KaehlerDifferential.deRhamComplex V A).d 0 1)) := by
  let C := KaehlerDifferential.deRhamComplex V A
  let x : C.X 0 := exteriorPower.ιMulti A 0 (fun _ ↦ KaehlerDifferential.D V A 1)
  have hx : (C.d 0 1).hom x = 0 := by
    have hd := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := V) (B := A) 0 (fun _ ↦ 1)
    have hz : (exteriorPower.ιMulti A 1) (fun _ ↦ KaehlerDifferential.D V A 1) = 0 :=
      (exteriorPower.ιMulti A 1).map_coord_zero 0 (Derivation.map_one_eq_zero _)
    simp only [one_smul, hz] at hd
    exact hd
  intro hm
  obtain ⟨y, hy⟩ := sw340_n03_divisible π (C.d 0 1) hm x hx
  let e : C.X 0 →ₗ[V] A :=
    (exteriorPower.zeroEquiv A (KaehlerDifferential V A)).toLinearMap.restrictScalars V
  apply hπ
  refine IsUnit.of_mul_eq_one (e y) ?_
  rw [← Algebra.smul_def, ← map_smul, hy]
  exact exteriorPower.zeroEquiv_ιMulti (fun _ ↦ KaehlerDifferential.D V A 1)

private theorem sw340_n03_zeroMono (C : CochainComplex (ModuleCat.{0} V) ℕ)
    (G : ModuleCat.{0} V ⥤ ModuleCat.{1} (ULift.{1} V)) [G.PreservesZeroMorphisms]
    (hz : IsZero (DerivedCategory.Q.obj (scaledDifferentialComplex (1 : ULift.{1} V)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (C.extend ComplexShape.embeddingUpNat))))) : Mono (G.map (C.d 0 1)) := by
  let E := scaledDifferentialComplex (1 : ULift.{1} V)
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (C.extend ComplexShape.embeddingUpNat))
  have hh : IsZero (E.homology 0) :=
    ((DerivedCategory.homologyFunctor _ 0).map_isZero hz).of_iso
      ((DerivedCategory.homologyFunctorFactors _ 0).app E).symm
  have hex := (E.exactAt_iff_isZero_homology 0).mpr hh
  rw [E.exactAt_iff' (-1) 0 1 (ComplexShape.prev_eq' _ (by rfl))
    (ComplexShape.next_eq' _ (by rfl))] at hex
  have hd : E.d (-1) 0 = 0 := by
    simp only [E, scaledDifferentialComplex_d, one_smul, Functor.mapHomologicalComplex_obj_d]
    rw [C.extend_d_to_eq_zero ComplexShape.embeddingUpNat (-1) 0 0 rfl (by decide), G.map_zero]
    rfl
  have hm : Mono (E.d 0 1) := hex.mono_g hd
  simp only [E, scaledDifferentialComplex_d, one_smul, Functor.mapHomologicalComplex_obj_d] at hm
  have hm' : Mono (G.map ((C.extend ComplexShape.embeddingUpNat).d 0 1)) := hm
  rwa [C.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
    G.map_comp, G.map_comp, mono_comp_iff_of_isIso, mono_comp_iff_of_mono] at hm'

private theorem sw340_n03_forms (π : V) (hπ : ¬ IsUnit (algebraMap V A π)) :
    ¬ IsZero (scaledContinuousDeRham π 0 A) := by
  have : (moduleCatLift V).Faithful :=
    inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} V ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := V)).toRingHom).Faithful)
  rw [scaledContinuousDeRham_def, pow_zero, completedDeRhamComplex_def, completedForms_def]
  intro hz
  apply sw340_n03_constant π hπ
  apply (moduleCatLift V).mono_of_mono_map
  exact sw340_n03_zeroMono (KaehlerDifferential.deRhamComplex V A)
    (termCompletion (Ideal.span {π}) ⋙ moduleCatLift V) hz

end WitnessHelpers

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.5.2: over `F = H = ℚ` at
any rational prime `p` we jointly construct the canonical multiplicative model `M`, the place
`v = w` above `p` with uniformizer `ϖ_w ∈ ℤ_p` and the standard framed chart of the line, a lift
`R_J` (here `J = 0`, `R_J = R_0` with `x_{1,0} = x_1`) satisfying every clause of
`IsFrobeniusTwistLift`, and a completion `C_{0,w}` of the special fibre. There `e_v = f_v = 1`,
hence `c = s = J = 0`, the summand `(Ω̂•_{R_J/V}, ϖ^s d)` of Theorem III.4.5.2.1 is the non-zero
complex of continuous forms of the line, and the complementary torsion summand `T` is killed by
`ϖ^c = 1` and is therefore zero. -/
theorem integralDecomposition_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : LocalGround g v v)
      (ϖ_w : v.adicCompletionIntegers ℚ) (RJ : Type) (_ : CommRing RJ)
      (_ : Algebra (v.adicCompletionIntegers ℚ) RJ)
      (coord : MvPolynomial (Fin (polynomialChart ℚ 1).dim) (v.adicCompletionIntegers ℚ)
        →ₐ[v.adicCompletionIntegers ℚ] RJ)
      (incl : RJ →ₐ[v.adicCompletionIntegers ℚ]
        ChartCompletion v ϖ_w (polynomialChart ℚ 1).ring.obj)
      (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (v.adicCompletionIntegers ℚ)))),
      Irreducible ϖ_w ∧
      residueChar v = p ∧
      v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧
      (placeExponentC v, placeIndexJ v, placeExponentS v) = (0, 0, 0) ∧
      IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v)
        (chartCoordinates v ϖ_w (polynomialChart ℚ 1)) coord incl ∧
      IsCompletedAtPlace v ϖ_w (deformedSpecialFibre M (polynomialChart ℚ 1).ring) C ∧
      𝟙 (scaledContinuousDeRham ϖ_w (placeExponentS v) RJ) ≠ 0 ∧
      𝟙 C ≠ 0 := by
  obtain ⟨g, c, v, sg, M, π, hπ, -, hpv, hnorm, he, -⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  have hf := sw340_n03_degreeOne v (hnorm.trans hpv.symm)
  have hpar := placeParameters_of_localDegree_one v he hf
  simp only [Prod.mk.injEq] at hpar
  obtain ⟨hj, hs, -⟩ := hpar
  have hc : placeExponentC v = 0 := by rw [placeExponentC_def, he, hf, placeC_def]; rfl
  let ch := polynomialChart ℚ 1
  obtain ⟨A, _, _, f, i, hJ⟩ := (liftGoal_def sg π hπ ch (placeIndexJ v)).mp
    (exists_frobeniusTwistLift sg π hπ ch (placeIndexJ v))
  obtain ⟨C, hC⟩ := sw340_n03_completion v π (deformedSpecialFibre M ch.ring)
  have hn : ¬ IsUnit (algebraMap (v.adicCompletionIntegers ℚ) A π) := by
    intro hu
    exact sw340_n03_nonunitLine v π hπ (by rw [← i.commutes]; exact hu.map i)
  have hforms : ¬ IsZero (scaledContinuousDeRham π (placeExponentS v) A) := by
    rw [hs]
    exact sw340_n03_forms π hn
  refine ⟨g, c, M, v, sg, π, A, inferInstance, inferInstance, f, i, C, hπ, hpv, he, hf,
    by rw [hc, hj, hs], hJ, hC, (IsZero.iff_id_eq_zero _).not.mp hforms, ?_⟩
  obtain ⟨T, ⟨e⟩, -⟩ := integralDecomposition M sg π hπ ch f i hJ C hC
  intro h
  have hz := ((IsZero.iff_id_eq_zero C).mpr h).of_iso e.symm
  exact hforms (hz.of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩)

end NonVacuityWitness

/-! ### Joint witnesses with positive `c`: ramified (`p = 2`) and inert (`p = 3`) -/

section PositiveCWitnesses

/-- Paper: Complete Theorem III.4.5.2.1 (last assertion) and Example III.4.5.2.2, pp. 346–347.
The positive-`c` witness: **some** number field `K` with a place `v` of residue characteristic `2`,
`e = 2`, `f = 1` (so `c = 1`; p. 347 leaves the ramified quadratic place general, and `ℚ(i)` at
`(1 + i)` is one instance), for the affine line, with the formally étale
lift `R_1` of the `2`-Frobenius twist (`IsFrobeniusTwistLift … 1`), a completion `C = C_{0,w}` of
the special fibre, and a nonzero `H²(C)`. The ground field is `K` with `g : Ground K K`, so
`v = w`. -/
@[expose] def ramifiedPositiveGoal : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (g : Ground K K) (c : CoherentGenerators g) (M : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 K)) (_ : LocalGround g v v) (π : v.adicCompletionIntegers K)
    (A : Type) (_ : CommRing A) (_ : Algebra (v.adicCompletionIntegers K) A)
    (f : MvPolynomial (Fin (polynomialChart K 1).dim) (v.adicCompletionIntegers K)
        →ₐ[v.adicCompletionIntegers K] A)
    (i : A →ₐ[v.adicCompletionIntegers K] ChartCompletion v π (polynomialChart K 1).ring.obj)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (v.adicCompletionIntegers K)))),
    Irreducible π ∧ residueChar v = 2 ∧ v.asIdeal.ramificationIdx ℤ = 2 ∧
    v.asIdeal.inertiaDeg ℤ = 1 ∧ 0 < placeExponentC v ∧
    IsFrobeniusTwistLift π (residueChar v) 1 (chartCoordinates v π (polynomialChart K 1)) f i ∧
    IsCompletedAtPlace v π (deformedSpecialFibre M (polynomialChart K 1).ring) C ∧
    𝟙 ((DerivedCategory.homologyFunctor _ (2 : ℤ)).obj C) ≠ 0

section PositiveHelpers

private theorem sw340_n03_quotient {V : Type} [CommRing V] (π : V) (hπ : Irreducible π)
    {n : ℕ} (hn : 0 < n) :
    ¬ IsZero (ModuleCat.of (ULift.{1} V)
      (ULift.{1} V ⧸ Ideal.span {(ULift.up (π ^ n) : ULift.{1} V)})) := by
  rw [ModuleCat.isZero_of_iff_subsingleton, not_subsingleton_iff_nontrivial,
    Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
  intro hu
  exact hπ.not_isUnit ((isUnit_pow_iff hn.ne').mp (hu.map ULift.ringEquiv))

private theorem sw340_n03_positiveCompletion {K : Type} [Field K] [NumberField K]
    {g : Ground K K} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 K)} (sg : LocalGround g v v)
    (π : v.adicCompletionIntegers K) (hπ : Irreducible π) (hc : 0 < placeExponentC v) :
    ∃ C, IsCompletedAtPlace v π (deformedSpecialFibre M (polynomialChart K 1).ring) C ∧
      𝟙 ((DerivedCategory.homologyFunctor _ (2 : ℤ)).obj C) ≠ 0 := by
  obtain ⟨C, hC⟩ := sw340_n03_completion v π (deformedSpecialFibre M (polynomialChart K 1).ring)
  obtain ⟨N, ⟨e⟩⟩ := integralDecomposition_line M sg π hπ hc C hC 1 le_rfl
  rw [Nat.cast_one, mul_one] at e
  refine ⟨C, hC, fun h ↦ ?_⟩
  have hz := ((IsZero.iff_id_eq_zero _).mpr h).of_iso e.symm
  exact sw340_n03_quotient π hπ hc (hz.of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩)

end PositiveHelpers

/-- Paper: Complete Example III.4.5.2.2, p. 347. The ramified quadratic place exists with all the
data of Theorem III.4.5.2.1 (positive `c`). -/
theorem ramifiedWitness : ramifiedPositiveGoal := by
  obtain ⟨K, _, _, g, c, M, v, sg, _, -, -, -, -, hp, hnorm, he, -⟩ :=
    smallestTwoLevels_example
  have hf := sw340_n03_degreeOne v (hnorm.trans hp.symm)
  obtain ⟨hc, -⟩ := ramifiedQuadratic_localIndices v he hf
  have hpos : 0 < placeExponentC v := by rw [hc]; exact Nat.one_pos
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨A, _, _, f, i, hJ⟩ := (liftGoal_def sg π hπ (polynomialChart K 1) 1).mp
    (exists_frobeniusTwistLift sg π hπ (polynomialChart K 1) 1)
  obtain ⟨C, hC, hn⟩ := sw340_n03_positiveCompletion M sg π hπ hpos
  exact ⟨K, inferInstance, inferInstance, g, c, M, v, sg, π, A, inferInstance, inferInstance,
    f, i, C, hπ, hp, he, hf, hpos, hJ, hC, hn⟩

/-- Paper: Complete Theorem III.4.5.2.1, p. 346, and Example III.4.5.5.3, p. 355. The inert
witness: **some** number field `K` with a place `v` of residue characteristic `3`, `e = 1`, `f = 2`
(`c = e = 1`, `J = f = 2`; the example in the paper is `K = ℚ(i)` at `(3)`, but the goal quantifies
over `K`), for the affine line, with the formally étale lift `R_2` of the `9`-Frobenius twist, a
completion `C` of the special fibre and a nonzero `H²(C)`. -/
@[expose] def inertHigherDegreeGoal : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (g : Ground K K) (c : CoherentGenerators g) (M : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 K)) (_ : LocalGround g v v) (π : v.adicCompletionIntegers K)
    (A : Type) (_ : CommRing A) (_ : Algebra (v.adicCompletionIntegers K) A)
    (f : MvPolynomial (Fin (polynomialChart K 1).dim) (v.adicCompletionIntegers K)
        →ₐ[v.adicCompletionIntegers K] A)
    (i : A →ₐ[v.adicCompletionIntegers K] ChartCompletion v π (polynomialChart K 1).ring.obj)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (v.adicCompletionIntegers K)))),
    Irreducible π ∧ residueChar v = 3 ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
    v.asIdeal.inertiaDeg ℤ = 2 ∧ 0 < placeExponentC v ∧ placeIndexJ v = 2 ∧
    IsFrobeniusTwistLift π (residueChar v) 2 (chartCoordinates v π (polynomialChart K 1)) f i ∧
    IsCompletedAtPlace v π (deformedSpecialFibre M (polynomialChart K 1).ring) C ∧
    𝟙 ((DerivedCategory.homologyFunctor _ (2 : ℤ)).obj C) ≠ 0

section InertHelpers

variable {K : Type} [Field K] [NumberField K]

-- In a residue field with three elements every nonzero square is one.
private theorem sw340_n03_notThree (x : 𝓞 K) (hx : x ^ 2 = 2)
    (v : HeightOneSpectrum (𝓞 K)) (hp : residueChar v = 3) :
    v.asIdeal.absNorm ≠ 3 := by
  intro h
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ v.asIdeal) = 3 := by
    rw [← Nat.card_eq_fintype_card]
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
    exact h
  have hx' := congrArg (Ideal.Quotient.mk v.asIdeal) hx
  rw [map_pow, map_ofNat] at hx'
  have hn : Ideal.Quotient.mk v.asIdeal x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hx'
    have hd := (CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) (residueChar v) 2).mp
      (by rw [Nat.cast_ofNat, hx'.symm])
    rw [hp] at hd
    exact (by decide : ¬ 3 ∣ 2) hd
  have hu := FiniteField.pow_card_sub_one_eq_one _ hn
  rw [hcard, (by decide : (3 : ℕ) - 1 = 2), hx', ← one_add_one_eq_two] at hu
  exact one_ne_zero (add_left_cancel (hu.trans (add_zero _).symm))

private theorem sw340_n03_inertPlace (x : 𝓞 K) (hx : x ^ 2 = 2) (hK : Module.finrank ℚ K = 2) :
    ∃ v : HeightOneSpectrum (𝓞 K), residueChar v = 3 ∧
      v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 2 := by
  let I : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K)}
  have hn : I.absNorm = 3 ^ 2 := by
    dsimp only [I]
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK]
  have ht : I ≠ ⊤ := fun h ↦ by
    rw [Ideal.absNorm_eq_one_iff.mpr h] at hn
    exact (by decide : 1 ≠ 3 ^ 2) hn
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal I ht
  have hne : P ≠ ⊥ := fun h ↦ by
    rw [h] at hle
    rw [le_bot_iff.mp hle, Ideal.absNorm_bot] at hn
    exact (by decide : 0 ≠ 3 ^ 2) hn
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, hne⟩
  have hIv : I ≤ v.asIdeal := hle
  have hp : residueChar v = 3 := by
    apply (Nat.prime_dvd_prime_iff_eq (residueChar_prime v) Nat.prime_three).mp
    rw [← CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) (residueChar v),
      ← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hIv (Ideal.mem_span_singleton_self _)
  have hv := absNorm_eq_residueChar_pow_inertiaDeg v
  rw [hp] at hv
  have hf : v.asIdeal.inertiaDeg ℤ = 2 := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le hIv
    rw [hv, hn, pow_dvd_pow_iff (by decide : (3 : ℕ) ≠ 0) Nat.prime_three.not_isUnit] at hd
    have h1 : v.asIdeal.inertiaDeg ℤ ≠ 1 := fun h ↦
      sw340_n03_notThree x hx v hp (by rw [hv, h, pow_one])
    have := v.asIdeal.inertiaDeg_pos ℤ
    omega
  refine ⟨v, hp, ?_, hf⟩
  rw [ramificationIdx_eq_multiplicity_residueChar v, hp]
  refine multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr hIv) ?_
  intro h
  have hd : v.asIdeal.absNorm ^ 2 ∣ I.absNorm := by
    rw [← map_pow]
    exact map_dvd Ideal.absNorm h
  rw [hv, hf, hn] at hd
  exact (by decide : ¬ ((3 : ℕ) ^ 2) ^ 2 ∣ 3 ^ 2) hd

end InertHelpers

/-- Paper: Complete Example III.4.5.5.3, p. 355. Some number field has an inert place above `3` with
all the data of Theorem III.4.5.2.1 (positive `c`, higher-degree index `J = 2`); the paper's example is
`ℚ(i)` at `(3)`, which the statement does not single out. -/
theorem inertHigherDegreeWitness : inertHigherDegreeGoal := by
  obtain ⟨K, _, _, g, c, M, _, _, x, hK, hx, -⟩ := smallestTwoLevels_example
  obtain ⟨v, hp, he, hf⟩ := sw340_n03_inertPlace x hx hK
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨sg⟩ := localGround_nonempty g hw
  have hpos : 0 < placeExponentC v := by
    rw [placeExponentC_def, he, hf, placeC_def]
    decide
  have hpar := placeParameters_unramified_higher_degree v he (by rw [hf]; decide)
  have hj := (congrArg Prod.fst hpar).trans hf
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨A, _, _, f, i, hJ⟩ := (liftGoal_def sg π hπ (polynomialChart K 1) 2).mp
    (exists_frobeniusTwistLift sg π hπ (polynomialChart K 1) 2)
  obtain ⟨C, hC, hn⟩ := sw340_n03_positiveCompletion M sg π hπ hpos
  exact ⟨K, inferInstance, inferInstance, g, c, M, v, sg, π, A, inferInstance, inferInstance,
    f, i, C, hπ, hp, he, hf, hpos, hj, hJ, hC, hn⟩

end PositiveCWitnesses

end Masullo.ADIII
