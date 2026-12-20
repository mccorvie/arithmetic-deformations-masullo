module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
public import Masullo.PartIII.Chapter4.EtaleComparison.PeriodComparison
public import Masullo.PartIII.Chapter4.EtaleComparison.EtaleRealization
public import Masullo.PartIII.Chapter4.EtaleComparison.AffineLine
import Masullo.PartIII.Chapter4.EtaleComparison_Imports

/-! Complete, Part III, Chapter 4, §III.4.4 ("The Hodge–Tate and étale comparisons"),
pp. 335–343.

The four sections of the passage are digested in the files of `EtaleComparison/`:

* `EtaleComparison/HodgeTateFibre.lean` — §III.4.4.1, pp. 335–337: the fibre
  `S° = S_{(w,h)}`, `O = S°/(t)`, `R' = R ⊗_{B,σ_v} O`, the group `𝒰` with
  `𝒪(𝒰) = ⊕_n O z^n/ϖ^{w_Q(n)}` (for the actual fibre `O`, scalar `π_v` and `Q = N(v)`) and its
  normalized bar complex, and Theorem III.4.4.1.1 (the integral Hodge–Tate comparison) with its
  clauses, including the Bockstein compatibility on the frame coordinates.
* `EtaleComparison/RelativeSite.lean` — §III.4.4.2, pp. 337–339: bounded `L`-typical prisms over
  `𝒪_L` (with the `δ`-additive, scalar and Cartier laws), the verification that `(D, (t))` is
  one, the relative site with the completely faithfully flat topology (including derived
  discreteness) and its exposed structure sheaf.
* `EtaleComparison/PeriodComparison.lean` — §III.4.4.2, Theorem III.4.4.2.1, (III.4.4.2.1): the
  local comparison with the relative prismatic cohomology, for the prism with the actual
  Frobenius. The geometric comparison (III.4.4.2.2) is deferred.
* `EtaleComparison/EtaleRealization.lean` — §III.4.4.3, pp. 339–341: the local factor
  `K_w(X) = LΛ_{(w,h)} GΩ_X`, `comparisonSchemes`, the objectwise and affine partial lemmas
  toward Proposition III.4.4.3.1 (the functorial proposition itself is deferred), the Laurent
  coefficients `𝒜_Δ = (𝒪_Δ[1/ℐ])^∧_ϖ` and Laurent `F`-crystals with invertible linearization,
  `M^{φ=1} = fib(φ - 1)`, the division tower with `D_∞/tD_∞ ≃ 𝒪_{K_∞}`, and the Laurent object
  `ℒ_t(K_w(X))` over `D`. Theorems III.4.4.3.2 and III.4.4.3.3 (the pro-étale realizations) and
  (III.4.4.3.10) are deferred.
* `EtaleComparison/AffineLine.lean` — §III.4.4.4, pp. 342–343: Theorem III.4.4.4.1 (cohomology
  in arbitrarily high degrees) with its two consequences, Example III.4.4.4.2 (with its
  specialization to `ℤ[i]` at `(3)`) and Remark III.4.4.4.3 (the factorial diagonal cocycle).

Standing hypotheses of the passage, carried as explicit arguments throughout (never as
proposition-typed `variable` binders): a ground datum `g : Ground F H` for a number field `F`
with class field `H`, coherent prime generators `c : CoherentGenerators g`, an integral model
`M : IntegralModel c` of the Lubin–Tate family, a place `v` of `F` with a place `w` of `H`
above it (`hw : w.asIdeal.LiesOver v.asIdeal`), local ground data `s : LocalGround g v w`
giving `L = F_v`, `V = 𝒪_{H_w}` and `D = V⟦h⟧`, and a uniformizer `ϖ` of `L`
(`hϖ : Irreducible ϖ`), so that `Q = |A/𝔭_v| = v.asIdeal.absNorm` and `t = d_{v,1}`. The two
statements of §III.4.4.1 that the paper proves only for `[F_v : ℚ_p] = 1` carry that hypothesis
as `v.asIdeal.ramificationIdx ℤ = 1` together with `v.asIdeal.absNorm = residueChar v`, and
§III.4.4.4 carries its negation.

Deferred items (the `TODO(later)` comments in the files) and their prerequisites are recorded
in `.agent/REPORT.md`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance 0] HasDerivedCategory.standard

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.4.1 through §III.4.4.3:
over `F = H = ℚ` at any rational prime `p`, where `L = ℚ_p`, `V = ℤ_p`, `Q = p` and `e = 1`,
all the data of the passage are jointly available — local ground data `s` with an irreducible
uniformizer, the bounded `L`-typical prism `(D, (t))` with its actual Frobenius `φ_w`, a
division tower `T` with the perfected base, a small model of `GΩ`, a Hodge–Tate bar model with a
nonzero degree-one cohomology class carried to itself by the identity isomorphism
(`transportsClass`), the identity frame of the affine line, a family of local grounds over all
places above `v`, the base prism as an object of its own relative site (its structure map from
`D` bijective) covered by the identity and by the full sieve, the affine line as an object of
`comparisonSchemes`, and a rank-one unit Laurent `F`-crystal (isomorphic to the Laurent
coefficients with its semilinear map matching the Frobenius `X.frob`). The objects they act on
are nontrivial: the Hodge–Tate fibre ring, the twisted formal fibre, the Laurent coefficients of
the base prism and the formal uniformizer over the tower are nonzero, and the completion at
`(w, h)` of the structure complex of the affine line, as well as its Laurent object over `𝒪_L`,
are not zero objects. Finally `IsFixedFibre` holds, with a nonzero fibre `E`, for a
multiplicative `𝒪_L`-linear operator `ψ ≠ id` on the Laurent coefficients extending the
specified Frobenius of the base prism. -/
theorem etaleComparison_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v w)
      (ϖ : v.adicCompletionIntegers ℚ)
      (P : IsLTypicalPrism (v.adicCompletionIntegers ℚ) ϖ v.asIdeal.absNorm
        (PowerSeries (w.adicCompletionIntegers ℚ)) (localCoeff s)
        (Ideal.span {M.localDivisionFactor v w 1}))
      (T : DivisionTower M v w s ϖ) (C : DeformedDeRhamAlgebraModel M),
      w.asIdeal.LiesOver v.asIdeal ∧ Irreducible ϖ ∧
      P.deltaRing.frob = M.localFrobenius s ∧
      residueChar v = p ∧ v.asIdeal.absNorm = p ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      (1 : htFibreRing M v w) ≠ 0 ∧
      (1 : twistedFormalFibre M v w s ϖ (MvPolynomial (Fin 1) (𝓞 ℚ))) ≠ 0 ∧
      (1 : prismLaurentRing P) ≠ 0 ∧
      (∃ U : HodgeTateBar (htFibreRing M v w) (htFibreUniformizer M v w) v.asIdeal.absNorm 1,
        let B := hodgeTateBarComplex U
        ∃ z : B.cycles 1, B.homologyπ 1 z ≠ 0 ∧
          transportsClass (Iso.refl (DerivedCategory.Q.obj B)) 1 (B.iCycles 1 z)
            (B.iCycles 1 z)) ∧
      Nonempty (FrameTaylor (AlgHom.id (𝓞 ℚ) (MvPolynomial (Fin 1) (𝓞 ℚ)))) ∧
      Nonempty (∀ u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal.LiesOver v.asIdeal},
        LocalGround g v u.val) ∧
      (∃ X : RelativePrismObj (v.adicCompletionIntegers ℚ) ϖ v.asIdeal.absNorm
          (PowerSeries (w.adicCompletionIntegers ℚ)) (localCoeff s)
          (Ideal.span {M.localDivisionFactor v w 1}) P
          (PowerSeries (w.adicCompletionIntegers ℚ) ⧸
            Ideal.span {M.localDivisionFactor v w 1}),
        Function.Bijective (algebraMap (PowerSeries (w.adicCompletionIntegers ℚ)) X.carrier) ∧
        IsCompletelyFaithfullyFlat (𝟙 X) ∧ ContainsPrismCover X ⊤) ∧
      comparisonSchemes ℚ ((smoothSpecB (H := ℚ)).obj (affineLineAlgebra ℚ)).unop ∧
      towerFormalUniformizer M T (MvPolynomial (Fin 1) (𝓞 ℚ)) ≠ 0 ∧
      (∃ (X : LaurentFCrystal P) (e : X.carrier ≃ₗ[prismLaurentRing P] prismLaurentRing P),
        ∀ x, e (X.semilinear x) = X.frob (e x)) ∧
      (let J := towerLaurentFixed M s ϖ
         (localFactor M C s ϖ ((smoothSpecB (H := ℚ)).obj (affineLineAlgebra ℚ)).unop)
       ¬ IsZero J) ∧
      (let V := v.adicCompletionIntegers ℚ
       let A := prismLaurentRing P
       letI : Algebra V A := ((toPrismLaurentRing P).comp (localCoeff s)).toAlgebra
       let L := ModuleCat.of V A
       let S := DerivedCategory.singleFunctor (ModuleCat.{0} V) 0
       ∃ (ψ : L ⟶ L) (E : DerivedCategory (ModuleCat.{0} V)),
         (∀ a b, ψ (a * b : A) = ψ a * ψ b) ∧
         (∀ a, ψ (toPrismLaurentRing P a) = toPrismLaurentRing P (M.localFrobenius s a)) ∧
         ψ ≠ 𝟙 L ∧ ¬ IsZero E ∧ IsFixedFibre E (S.obj L) (S.map ψ)) ∧
      ¬ IsZero (localFactor M C s ϖ ((smoothSpecB (H := ℚ)).obj (affineLineAlgebra ℚ)).unop) ∧
      ¬ IsZero (deformedDeRhamAffine M (affineLineAlgebra ℚ)) := by sorry

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.4.4: there is a number
field `E` with `𝓞 E ≅ ℤ[i]` carrying ground, coherent generators and an integral model, with
the inert place `(3)` of Example III.4.4.4.2 (`Q = 9`, `e = 1`, residue characteristic `3`, so
that `[F_v : ℚ_p] > 1`) and a local ground at it, whose uniformizer is irreducible; the residue
field `k = S/(w, h)` at which Theorem III.4.4.4.1 computes is a nonzero ring; the affine line
has a Taylor frame; every prime `p ≡ 3 mod 4` has an inert place (the primes of Remark
III.4.4.4.3); and the scalar factorial `c_3` is outside the place `(3)`. -/
theorem affineLine_nonvacuity_witness :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : 𝓞 E ≃+* GaussianInt)
      (g : Ground E E) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 E)) (s : LocalGround g v v)
      (ϖ : v.adicCompletionIntegers E),
      Irreducible ϖ ∧ v.asIdeal = Ideal.span {(3 : 𝓞 E)} ∧
      residueChar v = 3 ∧ v.asIdeal.absNorm = 9 ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      (1 : PowerSeries (𝓞 E) ⧸ idealWH v) ≠ 0 ∧
      Nonempty (FrameTaylor (AlgHom.id (𝓞 E) (MvPolynomial (Fin 1) (𝓞 E)))) ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ u : HeightOneSpectrum (𝓞 E),
        residueChar u = p ∧ u.asIdeal.absNorm = p ^ 2 ∧ u.asIdeal.ramificationIdx ℤ = 1) ∧
      scalarFactorial M 3 ∉ v.asIdeal := by sorry

end NonVacuityWitness

end Masullo.ADIII
