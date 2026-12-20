module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition

/-! Complete, Part III, Chapter 4, §§III.4.5.3 and III.4.5.5, pp. 348–354. The comparisons after
décalage:

* **Theorem III.4.5.3.1** (`3lt:decal`, "The general de Rham comparison after décalage", p. 348):
  `Lη_{ϖ^N} 𝒞_{0,w} ≃ Lη_{ϖ^{N-s}} 𝒟_Y ≃ Lη_{ϖ^{N-s+eJ}} Ω̂•_{X/V}` and
  `Lη_{ϖ^{s+e}} 𝒞_{0,w} ≃ 𝒟_{Y'} ≃ Lη_{p^{J+1}} Ω̂•_{X/V}`;
* **Theorem III.4.5.5.1** (`3lt:graded-thm`, "The functorial comparison of the graded pieces",
  p. 354): `Lη_{ϖ^N} gr^m_ℱ 𝒢_w ≃ Lη_{ϖ^{N+Δ_v}} gr^m_h 𝒞_{G,g,w}`.

**Form of the statements (Deviation, see `.agent/REPORT.md`).** The printed theorems are equivalences
of complexes of sheaves on the small étale site of the formal fibre `formalSiteFibre w X`,
constructed in the proof "on the affine basis" (pp. 349–351), with an explicit warning (p. 351) not
to interchange décalage and derived global sections. Two layers are stated here:

* the **affine lemmas** `generalComparison`, `generalComparison_of_c_le_s` for a smooth framed chart
  `ch = (R, g)`, in `D(V)`: objectwise isomorphisms, with no naturality or descent. They are *not*
  the sheaf theorems;
* the **sheaf-level shape** on `formalSiteFibre w X` for every smooth `X`: `atX` (Theorem III.4.5.3.1)
  and `gradedAtX` (Theorem III.4.5.5.1), stated with the actual sheaf complexes
  `completedRamifiedCrisComplex`, `gradedLubinTatePiece`, `gradedLubinTateMulH` and the actual
  `h̄`-action `sheafTensorHBarPowStep`, for décalage functors `L a` that compute `Lη_a`
  *on cochain maps* (`computesEta`); and the functor-level `sheafComparisons`/`gradedIso`.

The sheaves of the two statements are constructed here, characterized by their sections on the
affine basis of charts (the basis on which the paper itself makes the comparison, pp. 349–351):
`twistCrisSheaf` (`IsTwistCrisSheaf`, the crystalline sheaf of the relative `p^j`-twist, computed
chart-locally by the completed de Rham complex of a formally étale lift `R_j`) and `formsSheaf`
(`IsFormsSheaf`, the continuous differentials `Ω̂•_{X/V}`). Theorems III.4.5.3.1 and III.4.5.5.1 are
then stated on them as `generalComparison_sheaf` and `gradedComparison_sheaf`, with the order of
operations of p. 351 recorded by `generalComparison_sheaf_sections` and
`gradedComparison_sheaf_sections`, and a joint witness on the formal line
(`generalComparison_sheaf_nonvacuity_witness`).

-- TODO(later): two clauses of the printed theorems are not stated. (i) The naturality under
-- pullback along maps of smooth schemes, i.e. `sheafComparisons` instantiated on the global
-- functors `X ↦ 𝒞_{0,w}(X), 𝒟_{Y^{(J)}}(X), Ω̂•_{X/V}`: the sheaf category varies with `X`, and the
-- comparison functors between the small étale sites of the formal fibres are not in the library.
-- (ii) The variant "we may also start with a smooth scheme over `V` itself" (p. 348): §III.4.2 sets
-- up the deformation and the ramified crystalline complex over `B`, so a smooth-over-`V` input has
-- no deformed complex `𝒞_{0,w}` to compare with. Both are recorded in `.agent/REPORT.md`.

**Forward proof.** The sheaf-level proofs are on pp. 349–351 (Theorem III.4.5.3.1) and p. 354
(Theorem III.4.5.5.1); the functorial pullbacks and the places-wise use of these comparisons are
the content of §III.4.6 (`3lt:fun`, `3lt:set`, `3lt:inert`, p. 356 ff.), not yet digested. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

section ContinuousDeRhamObject

variable {V : Type} [CommRing V]

/-- Paper: Complete Theorem III.4.5.3.1, p. 348. The complex of continuous differentials
`Ω̂•_{A/V}` of a `ϖ`-adically complete algebra `A`, as an object of `D(V)` on universe-lifted
modules. -/
@[expose] def continuousDeRham (ϖ : V) (A : Type) [CommRing A] [Algebra V A] :
    DerivedCategory (ModuleCat.{1} (ULift.{1} V)) :=
  DerivedCategory.Q.obj (completedDeRhamComplex ϖ A)

/-- Characterizing equation for `continuousDeRham`. -/
theorem continuousDeRham_def (ϖ : V) (A : Type) [CommRing A] [Algebra V A] :
    continuousDeRham ϖ A = DerivedCategory.Q.obj (completedDeRhamComplex ϖ A) := by rfl

end ContinuousDeRhamObject

section SheafShape

variable {J D : Type*} [Category* J] [Category* D]

/-- Paper: Complete Theorem III.4.5.3.1, (3)–(4), p. 348. The **shape** of the sheaf-level
comparison, as natural isomorphisms of functors `J ⥤ D` on a common étale site (or compatible
families on the small sites): with `L N`, `Lp N` the derived décalages by `ϖ^N` and `p^N`,
`C` the completed ramified crystalline complex, `Y`, `Y'` the ordinary crystalline derived limits
of the twists of levels `J₀`, `J₀ + 1`, and `Ω` continuous differential forms,
* `C ⋙ L N ≅ Y ⋙ L (N-s)`, `Y ⋙ L (N-s) ≅ Ω ⋙ L (N-s+e J₀)`,
* `C ⋙ L (s+e) ≅ Y'`, `Y' ≅ Ω ⋙ Lp (J₀+1)`.
The derived global sections are applied **after** `L`. This is a Prop on arbitrary functors and is
*not* by itself a theorem: on a common site the printed conclusion is
`sheafComparisons Lπ Lp C Y Y' Ω e J s N` with `Lπ n = L (π^n)`, `Lp n = L ((p : V)^n)` and `L a`
computing `Lη_a` on cochain maps (`computesEta`). The global functors `Y`, `Y'`, `Ω` on the category
of smooth schemes and the joint instance (including nonzero constants) are not available in the
library, so that no instance of it is stated; see the report. The objectwise form on one `X` is
`atX`. -/
def sheafComparisons (L Lp : ℕ → D ⥤ D) (C Y Y' Ω : J ⥤ D) (e J₀ s N : ℕ) : Prop :=
  Nonempty (C ⋙ L N ≅ Y ⋙ L (N - s)) ∧
  Nonempty (Y ⋙ L (N - s) ≅ Ω ⋙ L (N - s + e * J₀)) ∧
  Nonempty (C ⋙ L (s + e) ≅ Y') ∧ Nonempty (Y' ≅ Ω ⋙ Lp (J₀ + 1))

/-- Characterizing equation for `sheafComparisons`. -/
theorem sheafComparisons_def (L Lp : ℕ → D ⥤ D) (C Y Y' Ω : J ⥤ D) (e J₀ s N : ℕ) :
    sheafComparisons L Lp C Y Y' Ω e J₀ s N ↔
      (Nonempty (C ⋙ L N ≅ Y ⋙ L (N - s)) ∧
        Nonempty (Y ⋙ L (N - s) ≅ Ω ⋙ L (N - s + e * J₀)) ∧
        Nonempty (C ⋙ L (s + e) ≅ Y') ∧ Nonempty (Y' ≅ Ω ⋙ Lp (J₀ + 1))) := by
  rfl

end SheafShape

/-! ### Sections of sheaves on the formal fibre over an étale chart -/

section FormalFibreSections

open AlgebraicGeometry

variable {H : Type} [Field H] [NumberField H]

/-- Paper: Complete §III.4.5.3.1, pp. 348–349. The projection `X_w ⟶ X` of the formal fibre
`formalSiteFibre w X` (the fibre of `X` over `B/w`, whose small étale site is that of the formal
completion by invariance under nilpotent thickenings). -/
def formalFibreIncl (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory) :
    formalSiteFibre w X ⟶ X.obj.left :=
  pullback.fst X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op)

/-- Characterizing equation for `formalFibreIncl`. -/
theorem formalFibreIncl_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    formalFibreIncl w X =
      pullback.fst X.obj.hom
        (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op) := by rfl

/-- Paper: Complete §III.4.5.3.1, p. 349. Base change of small-étale objects along
`formalFibreIncl w X`: an étale `U ⟶ X` restricts to the étale object `U ×_X X_w` of the formal
fibre. This is the functor used to read the sheaf statements on the affine basis. -/
def formalFibrePullback (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory) :
    X.obj.left.Etale ⥤ (formalSiteFibre w X).Etale :=
  letI : MorphismProperty.HasPullbacksAlong (@Etale) (formalFibreIncl w X) :=
    ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) (formalFibreIncl w X) :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
  MorphismProperty.Over.pullback (@Etale) ⊤ (formalFibreIncl w X)

/-- Paper: Complete §III.4.5.3.1, p. 349. Sections of a sheaf of `Λ`-modules on the small étale
site of the formal fibre over an étale object `U`. -/
def formalFibreEval (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory)
    (Λ : Type) [CommRing Λ] (U : (formalSiteFibre w X).Etale) :
    Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) ⥤
      ModuleCat.{1} (ULift.{1} Λ) :=
  sheafToPresheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) ⋙
    (evaluation _ _).obj (op U)

instance instFormalFibreEvalPreservesZeroMorphisms (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ]
    (U : (formalSiteFibre w X).Etale) : (formalFibreEval w X Λ U).PreservesZeroMorphisms :=
  inferInstanceAs ((sheafToPresheaf (formalSiteFibre w X).smallEtaleTopology
    (ModuleCat.{1} (ULift.{1} Λ)) ⋙
      (evaluation _ _).obj (op U)).PreservesZeroMorphisms)

/-- Paper: Complete §III.4.5.3.1, p. 349. Termwise sections of a complex of sheaves on the formal
fibre over an étale object `U`; the statements on the affine basis compare these complexes of
`Λ`-modules with the completed de Rham complexes of the charts. -/
def formalFibreSections (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory)
    (Λ : Type) [CommRing Λ] (U : (formalSiteFibre w X).Etale) :
    CochainComplex (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} Λ))) ℤ ⥤
      CochainComplex (ModuleCat.{1} (ULift.{1} Λ)) ℤ :=
  (formalFibreEval w X Λ U).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Characterizing equation for `formalFibreSections`. -/
theorem formalFibreSections_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ]
    (U : (formalSiteFibre w X).Etale) :
    formalFibreSections w X Λ U =
      (formalFibreEval w X Λ U).mapHomologicalComplex (ComplexShape.up ℤ) := by rfl

end FormalFibreSections

section GeneralComparisonSection

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Theorem III.4.5.3.1, (III.4.5.3.3)–(III.4.5.3.4), p. 348. The two clauses
of the affine comparison: for `C = C_{0,w}` and the lifts `R_J`, `R_{J+1}`, with
`J = placeIndexJ v`, `s = placeExponentS v`, `N = placeExponentN v`, `e = e_v`,

1. `Lη_{ϖ^N} C ≃ Lη_{ϖ^{N-s}} Ω̂•_{R_J/V} ≃ Lη_{ϖ^{N-s+eJ}} Ω̂•_{R_0/V}`;
2. `Lη_{ϖ^{s+e}} C ≃ Ω̂•_{R_{J+1}/V} ≃ Lη_{p^{J+1}} Ω̂•_{R_0/V}`. -/
def GeneralComparisonConclusion (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (ch : FramedChart H)
    (RJ RJ' : Type) [CommRing RJ] [Algebra (w.adicCompletionIntegers H) RJ] [CommRing RJ']
    [Algebra (w.adicCompletionIntegers H) RJ']
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) : Prop :=
  (∃ L₁ L₂ L₃ : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))),
      IsLDecalage (ULift.up (ϖ_w ^ placeExponentN v)) C L₁ ∧
      IsLDecalage (ULift.up (ϖ_w ^ (placeExponentN v - placeExponentS v)))
        (continuousDeRham ϖ_w RJ) L₂ ∧
      IsLDecalage (ULift.up (ϖ_w ^ (placeExponentN v - placeExponentS v +
          v.asIdeal.ramificationIdx ℤ * placeIndexJ v)))
        (continuousDeRham ϖ_w (ChartCompletion w ϖ_w ch.ring.obj)) L₃ ∧
      Nonempty (L₁ ≅ L₂) ∧ Nonempty (L₂ ≅ L₃)) ∧
    (∃ L₁ L₃ : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))),
      IsLDecalage (ULift.up (ϖ_w ^ (placeExponentS v + v.asIdeal.ramificationIdx ℤ))) C L₁ ∧
      IsLDecalage (ULift.up (((residueChar v : ℕ) : w.adicCompletionIntegers H) ^ (placeIndexJ v + 1)))
        (continuousDeRham ϖ_w (ChartCompletion w ϖ_w ch.ring.obj)) L₃ ∧
      Nonempty (L₁ ≅ continuousDeRham ϖ_w RJ') ∧
      Nonempty (continuousDeRham ϖ_w RJ' ≅ L₃))

/-- Characterizing equation for `GeneralComparisonConclusion`. -/
theorem generalComparisonConclusion_def (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H) (ch : FramedChart H)
    (RJ RJ' : Type) [CommRing RJ] [Algebra (w.adicCompletionIntegers H) RJ] [CommRing RJ']
    [Algebra (w.adicCompletionIntegers H) RJ']
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) :
    GeneralComparisonConclusion v w ϖ_w ch RJ RJ' C ↔
      ((∃ L₁ L₂ L₃ : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))),
        IsLDecalage (ULift.up (ϖ_w ^ placeExponentN v)) C L₁ ∧
        IsLDecalage (ULift.up (ϖ_w ^ (placeExponentN v - placeExponentS v)))
          (continuousDeRham ϖ_w RJ) L₂ ∧
        IsLDecalage (ULift.up (ϖ_w ^ (placeExponentN v - placeExponentS v +
            v.asIdeal.ramificationIdx ℤ * placeIndexJ v)))
          (continuousDeRham ϖ_w (ChartCompletion w ϖ_w ch.ring.obj)) L₃ ∧
        Nonempty (L₁ ≅ L₂) ∧ Nonempty (L₂ ≅ L₃)) ∧
      (∃ L₁ L₃ : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))),
        IsLDecalage (ULift.up (ϖ_w ^ (placeExponentS v + v.asIdeal.ramificationIdx ℤ))) C L₁ ∧
        IsLDecalage (ULift.up (((residueChar v : ℕ) : w.adicCompletionIntegers H) ^
          (placeIndexJ v + 1))) (continuousDeRham ϖ_w (ChartCompletion w ϖ_w ch.ring.obj)) L₃ ∧
        Nonempty (L₁ ≅ continuousDeRham ϖ_w RJ') ∧
        Nonempty (continuousDeRham ϖ_w RJ' ≅ L₃))) := by rfl

/-- Paper: Complete Theorem III.4.5.3.1 ("The general de Rham comparison after décalage"),
(III.4.5.3.3)–(III.4.5.3.4), p. 348. Let `ch = (R, g)` be a smooth framed chart, `w ∣ v` a place with
uniformizer `ϖ = ϖ_w`, `C = C_{0,w}` the completed special fibre, `R_0 = R̂_w`, and `R_J` (resp.
`R_{J+1}`) the formally étale lift of the `p^J`-Frobenius twist `Y` (resp. the `p^{J+1}`-twist
`Y'`) of `R_0/p`, where `J = placeIndexJ v`, `s = placeExponentS v`, `N = placeExponentN v`,
`e = e_v`. Then in `D(V)`:

1. `Lη_{ϖ^N} C_{0,w} ≃ Lη_{ϖ^{N-s}} Ω̂•_{R_J/V} ≃ Lη_{ϖ^{N-s+eJ}} Ω̂•_{R_0/V}`, where the middle
   term is `Lη_{ϖ^{N-s}} 𝒟_Y` (a smooth formal lift computes `𝒟_Y` by its completed de Rham
   complex);
2. `Lη_{ϖ^{s+e}} C_{0,w} ≃ 𝒟_{Y'} = Ω̂•_{R_{J+1}/V} ≃ Lη_{p^{J+1}} Ω̂•_{R_0/V}`.

The décalage `Lη_a` is recorded by the relation `IsLDecalage a K L` ("`L ≃ Lη_a K`"). The scalar
`ϖ^{N-s+eJ}` is associate to `ϖ^{N-s} p^J` (not to `p^J` alone: for `(p, e, f) = (3, 3, 1)` the
valuations are `4` and `3`); `N - s` and `N - s + eJ` are natural-number subtractions of
`placeS_le`/`placeN_le`-bounded quantities (`s ≤ N`). The lifts `R_J`, `R_{J+1}` of the hypotheses
exist (`exists_frobeniusTwistLift`, `generalComparison_exists_lifts`). This is the affine
lemma, not the sheaf theorem (`sheafComparisons`). -/
theorem generalComparison {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (ch : FramedChart H)
    {RJ : Type} [CommRing RJ] [Algebra (w.adicCompletionIntegers H) RJ]
    (coord : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H] RJ)
    (incl : RJ →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj)
    (hJ : IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v)
      (chartCoordinates w ϖ_w ch) coord incl)
    {RJ' : Type} [CommRing RJ'] [Algebra (w.adicCompletionIntegers H) RJ']
    (coord' : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H] RJ')
    (incl' : RJ' →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj)
    (hJ' : IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v + 1)
      (chartCoordinates w ϖ_w ch) coord' incl')
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (hC : IsCompletedAtPlace w ϖ_w (deformedSpecialFibre M ch.ring) C) :
    GeneralComparisonConclusion v w ϖ_w ch RJ RJ' C := by
  sorry

/-- Paper: Complete Theorem III.4.5.3.1, (III.4.5.2.4), pp. 345–348. The lifts `R_J`, `R_{J+1}` of
the hypotheses of `generalComparison` exist (`exists_frobeniusTwistLift`), so the comparison holds
for some lifts without further input. -/
theorem generalComparison_exists_lifts {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (ch : FramedChart H)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (hC : IsCompletedAtPlace w ϖ_w (deformedSpecialFibre M ch.ring) C) :
    ∃ (RJ : Type) (_ : CommRing RJ) (_ : Algebra (w.adicCompletionIntegers H) RJ)
      (coord : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H)
        →ₐ[w.adicCompletionIntegers H] RJ)
      (incl : RJ →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj)
      (RJ' : Type) (_ : CommRing RJ') (_ : Algebra (w.adicCompletionIntegers H) RJ')
      (coord' : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H)
        →ₐ[w.adicCompletionIntegers H] RJ')
      (incl' : RJ' →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj),
      IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v)
        (chartCoordinates w ϖ_w ch) coord incl ∧
      IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v + 1)
        (chartCoordinates w ϖ_w ch) coord' incl' ∧
      GeneralComparisonConclusion v w ϖ_w ch RJ RJ' C := by
  obtain ⟨RJ, _, _, coord, incl, hJ⟩ :=
    (liftGoal_def sg ϖ_w hϖ ch (placeIndexJ v)).mp
      (exists_frobeniusTwistLift sg ϖ_w hϖ ch (placeIndexJ v))
  obtain ⟨RJ', _, _, coord', incl', hJ'⟩ :=
    (liftGoal_def sg ϖ_w hϖ ch (placeIndexJ v + 1)).mp
      (exists_frobeniusTwistLift sg ϖ_w hϖ ch (placeIndexJ v + 1))
  exact ⟨RJ, inferInstance, inferInstance, coord, incl, RJ', inferInstance, inferInstance, coord',
    incl', hJ, hJ', generalComparison M sg ϖ_w hϖ ch coord incl hJ coord' incl' hJ' C hC⟩

/-- Paper: Complete Theorem III.4.5.3.1 ("In particular ..."), p. 348. If `s ≥ c` then
`N = s` and one has a functorial comparison with the ordinary crystalline complex without a
further décalage on the latter: `Lη_{ϖ^N} C_{0,w} ≃ Ω̂•_{R_J/V}`. -/
theorem generalComparison_of_c_le_s {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (hcs : placeExponentC v ≤ placeExponentS v) (ch : FramedChart H)
    {RJ : Type} [CommRing RJ] [Algebra (w.adicCompletionIntegers H) RJ]
    (coord : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H] RJ)
    (incl : RJ →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj)
    (hJ : IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v)
      (chartCoordinates w ϖ_w ch) coord incl)
    (C : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (hC : IsCompletedAtPlace w ϖ_w (deformedSpecialFibre M ch.ring) C) :
    ∃ L : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))),
      IsLDecalage (ULift.up (ϖ_w ^ placeExponentN v)) C L ∧
        Nonempty (L ≅ continuousDeRham ϖ_w RJ) := by
  obtain ⟨RJ', _, _, coord', incl', hJ'⟩ :=
    (liftGoal_def sg ϖ_w hϖ ch (placeIndexJ v + 1)).mp
      (exists_frobeniusTwistLift sg ϖ_w hϖ ch (placeIndexJ v + 1))
  obtain ⟨⟨L₁, L₂, L₃, h1, h2, -, e12, -⟩, -⟩ :=
    (generalComparisonConclusion_def v w ϖ_w ch RJ RJ' C).mp
      (generalComparison M sg ϖ_w hϖ ch coord incl hJ coord' incl' hJ' C hC)
  have hN : placeExponentN v = placeExponentS v := by
    rw [placeExponentN_def, placeN_def]
    exact max_eq_right hcs
  have hone : (ULift.up (ϖ_w ^ (placeExponentN v - placeExponentS v)) :
      ULift.{1} (w.adicCompletionIntegers H)) = 1 := by
    rw [hN, Nat.sub_self, pow_zero]
    rfl
  rw [hone] at h2
  have hreg : IsSMulRegular (ULift.{1} (w.adicCompletionIntegers H))
      (1 : ULift.{1} (w.adicCompletionIntegers H)) := fun x y hxy => by simpa using hxy
  obtain ⟨e⟩ := isLDecalage_unique (1 : ULift.{1} (w.adicCompletionIntegers H)) hreg h2
    (isLDecalage_one (continuousDeRham ϖ_w RJ))
  exact ⟨L₁, h1, ⟨e12.some ≪≫ e⟩⟩

/-! #### The sheaves `Ω̂•_{X/V}` and `𝒟_{Y^{(j)}}` on the small étale site of the formal fibre -/

/-- Paper: Complete Theorem III.4.5.3.1, p. 348, proof pp. 349–350. Characterization of the complex
of continuous differentials `Ω̂•_{X/V}` of the formal scheme, on the small étale site of the formal
fibre: on the affine basis — an étale `U ⟶ X` whose associated smooth `B`-scheme is `Spec R` for a
smooth framed chart `ch = (R, g)` — the sections of `Ω` over the base change `U ×_X X_w` are the
completed de Rham complex `Ω̂•_{R̂_w/V}` of `ChartCompletion w ϖ_w R`, with the ordinary pullback on
overlaps (the restriction maps of `Ω`). The printed construction is exactly this: the comparison is
made on the affine basis and the small étale sites are identified with those of the reductions. -/
def IsFormsSheaf (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Ω : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ) : Prop :=
  ∀ (U : X.obj.left.Etale) (ch : FramedChart H),
    etaleSmoothBSubscheme X U = smoothAffineBScheme ch.ring →
      Nonempty ((formalFibreSections w X (w.adicCompletionIntegers H)
          ((formalFibrePullback w X).obj U)).obj Ω ≅
        completedDeRhamComplex ϖ_w (ChartCompletion w ϖ_w ch.ring.obj))

/-- Characterizing equation for `IsFormsSheaf`. -/
theorem isFormsSheaf_def (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Ω : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ) :
    IsFormsSheaf w ϖ_w X Ω ↔
      ∀ (U : X.obj.left.Etale) (ch : FramedChart H),
        etaleSmoothBSubscheme X U = smoothAffineBScheme ch.ring →
          Nonempty ((formalFibreSections w X (w.adicCompletionIntegers H)
              ((formalFibrePullback w X).obj U)).obj Ω ≅
            completedDeRhamComplex ϖ_w (ChartCompletion w ϖ_w ch.ring.obj)) := by rfl

/-- Paper: Complete Theorem III.4.5.3.1, p. 348, proof pp. 349–350. Characterization of the
crystalline sheaf `𝒟_{Y^{(j)}}` of the relative `p^j`-Frobenius twist of `X_w` over `V/p`: the
derived limit over `V/p^n` of the ordinary crystalline complexes with the canonical divided powers
on `p`. On a smooth affine the twist admits a formally étale lift `R_j` and this complex is computed
by `Ω̂•_{R_j/V}` (Theorem III.4.5.2.1, the "smooth formal lift computes `𝒟_Y`" step); the
characterization used here is that chart-local identification, for the lifts of level `j` of the
frame of the chart. -/
def IsTwistCrisSheaf (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H) (p j : ℕ)
    (X : (smoothBSchemes H).FullSubcategory)
    (Y : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ) : Prop :=
  ∀ (U : X.obj.left.Etale) (ch : FramedChart H),
    etaleSmoothBSubscheme X U = smoothAffineBScheme ch.ring →
      ∃ (RJ : Type) (_ : CommRing RJ) (_ : Algebra (w.adicCompletionIntegers H) RJ)
        (coord : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H)
          →ₐ[w.adicCompletionIntegers H] RJ)
        (incl : RJ →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj),
        IsFrobeniusTwistLift ϖ_w p j (chartCoordinates w ϖ_w ch) coord incl ∧
        Nonempty ((formalFibreSections w X (w.adicCompletionIntegers H)
            ((formalFibrePullback w X).obj U)).obj Y ≅
          completedDeRhamComplex ϖ_w RJ)

/-- Characterizing equation for `IsTwistCrisSheaf`. -/
theorem isTwistCrisSheaf_def (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (p j : ℕ) (X : (smoothBSchemes H).FullSubcategory)
    (Y : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ) :
    IsTwistCrisSheaf w ϖ_w p j X Y ↔
      ∀ (U : X.obj.left.Etale) (ch : FramedChart H),
        etaleSmoothBSubscheme X U = smoothAffineBScheme ch.ring →
          ∃ (RJ : Type) (_ : CommRing RJ) (_ : Algebra (w.adicCompletionIntegers H) RJ)
            (coord : MvPolynomial (Fin ch.dim) (w.adicCompletionIntegers H)
              →ₐ[w.adicCompletionIntegers H] RJ)
            (incl : RJ →ₐ[w.adicCompletionIntegers H] ChartCompletion w ϖ_w ch.ring.obj),
            IsFrobeniusTwistLift ϖ_w p j (chartCoordinates w ϖ_w ch) coord incl ∧
            Nonempty ((formalFibreSections w X (w.adicCompletionIntegers H)
                ((formalFibrePullback w X).obj U)).obj Y ≅
              completedDeRhamComplex ϖ_w RJ) := by rfl

/-- Paper: Complete Theorem III.4.5.3.1, p. 348, proof pp. 349–350. The complex of continuous
differentials of the formal scheme exists as a complex of sheaves on the small étale site of the
formal fibre: the chart-local complexes `Ω̂•_{R̂_w/V}` glue, because continuous differentials are
functorial for the étale restriction maps and étale-local. -/
theorem exists_formsSheaf (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) :
    ∃ Ω : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ, IsFormsSheaf w ϖ_w X Ω := by
  sorry

/-- Paper: Complete Theorem III.4.5.3.1, p. 348. The complex `Ω̂•_{X/V}` of continuous
differentials of the formal scheme, on the small étale site of the formal fibre; characterized on
the affine basis by `formsSheaf_spec`. -/
def formsSheaf (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ :=
  (exists_formsSheaf w ϖ_w X).choose

/-- Characterizing property of `formsSheaf`: its sections on the affine basis are the completed
de Rham complexes of the charts. -/
theorem formsSheaf_spec (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) :
    IsFormsSheaf w ϖ_w X (formsSheaf w ϖ_w X) :=
  (exists_formsSheaf w ϖ_w X).choose_spec

/-- Paper: Complete Theorem III.4.5.3.1, p. 348, proof pp. 349–350. The crystalline sheaf of the
relative `p^j`-twist exists on the small étale site of the formal fibre: the lifts `R_j` of the
frames exist chart-locally (`exists_frobeniusTwistLift`) and the resulting complexes glue, since
the crystalline complex of the twist is intrinsic (independent of the lift). -/
theorem exists_twistCrisSheaf {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w) (j : ℕ)
    (X : (smoothBSchemes H).FullSubcategory) :
    ∃ Y : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ,
      IsTwistCrisSheaf w ϖ_w (residueChar v) j X Y := by
  sorry

/-- Paper: Complete Theorem III.4.5.3.1, p. 348. The crystalline sheaf `𝒟_{Y^{(j)}}` of the
relative `p^j`-twist on the small étale site of the formal fibre; characterized on the affine basis
by `twistCrisSheaf_spec`. -/
def twistCrisSheaf {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w) (j : ℕ)
    (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ :=
  (exists_twistCrisSheaf sg ϖ_w hϖ j X).choose

/-- Characterizing property of `twistCrisSheaf`: its sections on the affine basis are the completed
de Rham complexes of the formally étale lifts of level `j` of the frames. -/
theorem twistCrisSheaf_spec {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w) (j : ℕ)
    (X : (smoothBSchemes H).FullSubcategory) :
    IsTwistCrisSheaf w ϖ_w (residueChar v) j X (twistCrisSheaf sg ϖ_w hϖ j X) :=
  (exists_twistCrisSheaf sg ϖ_w hϖ j X).choose_spec

end GeneralComparisonSection

/-! ### Theorem III.4.5.5.1: the comparison of the graded pieces -/

section GradedComparisonSection

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Theorem III.4.5.5.1, (III.4.5.5.4), pp. 353–354. A graded isomorphism between
two `ℕ`-indexed families `A, B : ℕ → J ⥤ D` of functors with transition maps
`a m : A m ⟶ A (m+1)`, `b m : B m ⟶ B (m+1)` (multiplication by `h̄`): a family of natural
isomorphisms `e m : A m ≅ B m`, with the **same comparison compatible with multiplication by `h̄`**
in every degree, `a m ≫ e (m+1) = e m ≫ b m`. -/
def gradedIso {J D : Type*} [Category* J] [Category* D] (A B : ℕ → J ⥤ D)
    (a : ∀ m, A m ⟶ A (m + 1)) (b : ∀ m, B m ⟶ B (m + 1)) : Prop :=
  ∃ e : ∀ m, A m ≅ B m, ∀ m, a m ≫ (e (m + 1)).hom = (e m).hom ≫ b m

/-- Characterizing equation for `gradedIso`. -/
theorem gradedIso_def {J D : Type*} [Category* J] [Category* D] (A B : ℕ → J ⥤ D)
    (a : ∀ m, A m ⟶ A (m + 1)) (b : ∀ m, B m ⟶ B (m + 1)) :
    gradedIso A B a b ↔ ∃ e : ∀ m, A m ≅ B m, ∀ m, a m ≫ (e (m + 1)).hom = (e m).hom ≫ b m := by
  rfl

/-- Paper: Complete Theorem III.4.5.3.1 ("The general de Rham comparison after décalage"),
(III.4.5.3.3)–(III.4.5.3.4), p. 348, on the small étale site of the formal fibre `formalSiteFibre w X`
of a smooth `B`-scheme `X`. With `C = 𝒞_{0,w}` (`completedRamifiedCrisComplex`), `J = placeIndexJ v`,
`s`, `N`, `e = e_v`, and `L a` the décalage `Lη_a` (for the scalars `a` used it must satisfy
`computesEta (ULift.up a) (L a)`), the four isomorphisms of objects of the derived category of
sheaves of `V`-modules:

1. `Lη_{π^N} C ≃ Lη_{π^{N-s}} Y` and `Lη_{π^{N-s}} Y ≃ Lη_{π^{N-s+eJ}} Ω`;
2. `Lη_{π^{s+e}} C ≃ Y'` and `Y' ≃ Lη_{p^{J+1}} Ω`,

where `Y`, `Y'` are the derived inverse limits of the ordinary crystalline sheaves of the two
twists (over `V/p`, canonical divided powers on `p`) and `Ω = Ω̂•_{X/V}` is the sheaf of continuous
forms on the formal site. The derived global sections are applied **after** `L`. This is the
conclusion at one `X`; the printed theorem chooses the four isomorphisms together and natural under
pullback.

The hypotheses on `π` (irreducible) and on `L` (computing `Lη_a` for every nonzero scalar used) are
part of the statement, so that it cannot be satisfied by an arbitrary derived sheaf with the
identity "décalage". The instance of the statement with the actual sheaves is
`generalComparison_sheaf`, where `Y`, `Y'` are `twistCrisSheaf` of levels `J` and `J + 1` and `Ω` is
`formsSheaf`. -/
def atX {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (π : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Y Y' Ω : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))))
    (L : (w.adicCompletionIntegers H) →
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))) : Prop :=
  let C := DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw π X)
  let J := placeIndexJ v
  let s := placeExponentS v
  let N := placeExponentN v
  let e := v.asIdeal.ramificationIdx ℤ
  Irreducible π ∧
  (∀ a : w.adicCompletionIntegers H, a ≠ 0 → computesEta (ULift.up.{1} a) (L a)) ∧
  Nonempty ((L (π ^ N)).obj C ≅ (L (π ^ (N - s))).obj Y) ∧
  Nonempty ((L (π ^ (N - s))).obj Y ≅ (L (π ^ (N - s + e * J))).obj Ω) ∧
  Nonempty ((L (π ^ (s + e))).obj C ≅ Y') ∧
  Nonempty (Y' ≅ (L ((residueChar v : w.adicCompletionIntegers H) ^ (J + 1))).obj Ω)

/-- Characterizing equation for `atX`. -/
theorem atX_def {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (π : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Y Y' Ω : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))))
    (L : (w.adicCompletionIntegers H) →
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))) :
    atX M hw π X Y Y' Ω L ↔
      (Irreducible π ∧
      (∀ a : w.adicCompletionIntegers H, a ≠ 0 → computesEta (ULift.up.{1} a) (L a)) ∧
      Nonempty ((L (π ^ placeExponentN v)).obj
          (DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw π X)) ≅
        (L (π ^ (placeExponentN v - placeExponentS v))).obj Y) ∧
      Nonempty ((L (π ^ (placeExponentN v - placeExponentS v))).obj Y ≅
        (L (π ^ (placeExponentN v - placeExponentS v +
          v.asIdeal.ramificationIdx ℤ * placeIndexJ v))).obj Ω) ∧
      Nonempty ((L (π ^ (placeExponentS v + v.asIdeal.ramificationIdx ℤ))).obj
          (DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw π X)) ≅ Y') ∧
      Nonempty (Y' ≅ (L ((residueChar v : w.adicCompletionIntegers H) ^
        (placeIndexJ v + 1))).obj Ω)) := by
  rfl

/-- Paper: Complete Theorem III.4.5.3.1 ("The general de Rham comparison after décalage"),
(III.4.5.3.3)–(III.4.5.3.4), p. 348, proof pp. 349–351. **The sheaf theorem.** For every smooth
`B`-scheme `X`, every place `w ∣ v` with irreducible uniformizer `ϖ = ϖ_w`, and every family `L` of
functors computing `Lη_a` on cochain maps, the four isomorphisms of (III.4.5.3.3)–(III.4.5.3.4) hold
on the small étale site of the formal fibre with

* `C = 𝒞_{0,w} = completedRamifiedCrisComplex M hw ϖ X`,
* `Y = 𝒟_{Y^{(J)}} = twistCrisSheaf sg ϖ hϖ J X` and `Y' = 𝒟_{Y^{(J+1)}}` (the crystalline sheaves of
  the relative `p^J`- and `p^{J+1}`-twists, characterized chart-locally by `twistCrisSheaf_spec`),
* `Ω = Ω̂•_{X/V} = formsSheaf w ϖ X` (characterized chart-locally by `formsSheaf_spec`).

The proof is the affine comparison `generalComparison` on the basis of charts, glued along the étale
restriction maps; p. 351 warns that derived global sections must be applied **after** `L`
(`generalComparison_sheaf_sections`). -/
theorem generalComparison_sheaf {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (hw : w.asIdeal.LiesOver v.asIdeal)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π)
    (X : (smoothBSchemes H).FullSubcategory)
    (L : (w.adicCompletionIntegers H) →
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))))
    (hL : ∀ a : w.adicCompletionIntegers H, a ≠ 0 → computesEta (ULift.up.{1} a) (L a)) :
    atX M hw π X
      (DerivedCategory.Q.obj (twistCrisSheaf sg π hπ (placeIndexJ v) X))
      (DerivedCategory.Q.obj (twistCrisSheaf sg π hπ (placeIndexJ v + 1) X))
      (DerivedCategory.Q.obj (formsSheaf w π X)) L := by
  sorry

/-- Paper: Complete Theorem III.4.5.3.1, p. 351 ("one must not interchange the décalage with the
derived global sections"). The comparisons of `generalComparison_sheaf` are isomorphisms in the
derived category of sheaves on the formal fibre, so **any** functor out of it — in particular derived
sections over an étale object `U`, or derived global sections — carries them to isomorphisms, with
the décalage applied first. Stated for an arbitrary target functor `Γ`: this records the order of
operations (and nothing more; the derived-sections functor on this site is not constructed in the
library, see `.agent/REPORT.md`). -/
theorem generalComparison_sheaf_sections {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (π : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Y Y' Ω : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))))
    (L : (w.adicCompletionIntegers H) →
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))))
    (h : atX M hw π X Y Y' Ω L)
    (Γ : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) :
    Nonempty (Γ.obj ((L (π ^ placeExponentN v)).obj
        (DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw π X))) ≅
      Γ.obj ((L (π ^ (placeExponentN v - placeExponentS v))).obj Y)) ∧
    Nonempty (Γ.obj ((L (π ^ (placeExponentN v - placeExponentS v))).obj Y) ≅
      Γ.obj ((L (π ^ (placeExponentN v - placeExponentS v +
        v.asIdeal.ramificationIdx ℤ * placeIndexJ v))).obj Ω)) ∧
    Nonempty (Γ.obj ((L (π ^ (placeExponentS v + v.asIdeal.ramificationIdx ℤ))).obj
        (DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw π X))) ≅ Γ.obj Y') ∧
    Nonempty (Γ.obj Y' ≅ Γ.obj ((L ((residueChar v : w.adicCompletionIntegers H) ^
      (placeIndexJ v + 1))).obj Ω)) := by
  obtain ⟨-, -, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩⟩ := h
  exact ⟨⟨Γ.mapIso e1⟩, ⟨Γ.mapIso e2⟩, ⟨Γ.mapIso e3⟩, ⟨Γ.mapIso e4⟩⟩

/-- Paper: Complete Theorem III.4.5.5.1 ("The functorial comparison of the graded pieces"),
(III.4.5.5.4), pp. 353–354, on the small étale site of the formal fibre of `X`. Let `LN = Lη_{π^N}`
and `LD = Lη_{π^{N+Δ_v}}` (décalage functors computing `Lη` on cochain maps), and `Ω` the
(completed) reduction `LΛ_w(𝒞_{G,g,w} ⊗ᴸ_S B)` of the sheaf complex `𝒞_{G,g,w}`, identified termwise
with the graded pieces `gr^m_h 𝒞_{G,g,w} = Ω ⊗_V V h̄^m` (III.4.5.5.2). The statement: there is **one**
family of isomorphisms
`e m : LN (gr^m_ℱ 𝒢_w) ≃ LD (Ω ⊗_V V h̄^m)`, `gr^m_ℱ 𝒢_w = gradedLubinTatePiece M hw π X m`
(restricted to `V`), compatible with the **actual** multiplication by `h` on the left
(`gradedLubinTateMulH`) and the **actual** `h̄`-action `h̄^m ↦ h̄^{m+1}` on the right
(`sheafTensorHBarPowStep`), for every `m`: `e (m+1) ∘ LN(h) = LD(id ⊗ h̄) ∘ e m`. The same
comparison is used in every grade. Derived sections are applied afterwards.

The hypotheses on `π` and on the two functors (`LN` computes `Lη_{π^N}`, `LD` computes
`Lη_{π^{N+Δ_v}}`) are part of the statement, so that the exponents `N` and `N + Δ_v` are
load-bearing: at the inert `3` of `ℚ(i)` and weight `27` the two sides have lengths `2` and `3` and
only these exponents leave length `1` on both sides (`weightComparison`). The instance with the
actual complex of continuous forms is `gradedComparison_sheaf`; the composite of `e` with the
décalage inclusion `Lη_{π^N}(ε ⊗ 1)` is recorded in §III.4.6 (`3lt:graded-composite`). -/
def gradedAtX {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (π : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Ω : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ)
    (LN LD : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))) : Prop :=
  let R := (sheafRestrictScalars (X := formalSiteFibre w X)
    (PowerSeries.C (R := w.adicCompletionIntegers H))).mapHomologicalComplex (ComplexShape.up ℤ)
  let T := fun m ↦ (sheafTensorHBarPow (X := formalSiteFibre w X) w m).mapHomologicalComplex
    (ComplexShape.up ℤ)
  Irreducible π ∧
  computesEta (ULift.up.{1} (π ^ placeExponentN v)) LN ∧
  computesEta (ULift.up.{1} (π ^ (placeExponentN v + placeDeltaV v))) LD ∧
  ∃ e : ∀ m, LN.obj (DerivedCategory.Q.obj (R.obj (gradedLubinTatePiece M hw π X m))) ≅
      LD.obj (DerivedCategory.Q.obj ((T m).obj Ω)),
    ∀ m, LN.map (DerivedCategory.Q.map (R.map (gradedLubinTateMulH M hw π X m))) ≫
      (e (m + 1)).hom = (e m).hom ≫ LD.map (DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex (sheafTensorHBarPowStep (X := formalSiteFibre w X) w m)
          (ComplexShape.up ℤ)).app Ω))

/-- Characterizing equation for `gradedAtX`. -/
theorem gradedAtX_def {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (π : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Ω : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ)
    (LN LD : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))) :
    gradedAtX M hw π X Ω LN LD ↔
      (Irreducible π ∧
      computesEta (ULift.up.{1} (π ^ placeExponentN v)) LN ∧
      computesEta (ULift.up.{1} (π ^ (placeExponentN v + placeDeltaV v))) LD ∧
      ∃ e : ∀ m, LN.obj (DerivedCategory.Q.obj
          (((sheafRestrictScalars (X := formalSiteFibre w X)
            (PowerSeries.C (R := w.adicCompletionIntegers H))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (gradedLubinTatePiece M hw π X m))) ≅
          LD.obj (DerivedCategory.Q.obj
            (((sheafTensorHBarPow (X := formalSiteFibre w X) w m).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Ω)),
        ∀ m, LN.map (DerivedCategory.Q.map
            (((sheafRestrictScalars (X := formalSiteFibre w X)
              (PowerSeries.C (R := w.adicCompletionIntegers H))).mapHomologicalComplex
                (ComplexShape.up ℤ)).map (gradedLubinTateMulH M hw π X m))) ≫ (e (m + 1)).hom =
          (e m).hom ≫ LD.map (DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex
              (sheafTensorHBarPowStep (X := formalSiteFibre w X) w m)
              (ComplexShape.up ℤ)).app Ω))) := by
  rfl

/-- Paper: Complete Theorem III.4.5.5.1 ("The functorial comparison of the graded pieces"),
(III.4.5.5.4), pp. 353–354. **The sheaf theorem for the graded pieces.** With `Ω = Ω̂•_{X/V}`
(`formsSheaf`, identified on every frame with the reduction of `𝒞_{G,g,w}` of III.4.5.5.2) and the
décalage functors `Lη_{π^N}`, `Lη_{π^{N+Δ_v}}` of the two exponents, there is one family of
isomorphisms `gr^m_ℱ 𝒢_w ≃ Ω ⊗_V V h̄^m` compatible with multiplication by `h` and the `h̄`-action in
every grade. -/
theorem gradedComparison_sheaf {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (hw : w.asIdeal.LiesOver v.asIdeal)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π)
    (X : (smoothBSchemes H).FullSubcategory)
    (L : (w.adicCompletionIntegers H) →
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))))
    (hL : ∀ a : w.adicCompletionIntegers H, a ≠ 0 → computesEta (ULift.up.{1} a) (L a)) :
    gradedAtX M hw π X (formsSheaf w π X) (L (π ^ placeExponentN v))
      (L (π ^ (placeExponentN v + placeDeltaV v))) := by
  sorry

/-- Paper: Complete Example III.4.5.5.5, p. 355. The graded comparison is compatible with derived
sections: any functor `Γ` out of the derived category of sheaves on the formal fibre carries the
family of `gradedAtX` to a family of isomorphisms of its values, with the two décalages applied
first. As for `generalComparison_sheaf_sections`, this records only the order of operations. -/
theorem gradedComparison_sheaf_sections {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (π : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory)
    (Ω : CochainComplex (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
      (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ)
    (LN LD : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))))
    (h : gradedAtX M hw π X Ω LN LD)
    (Γ : DerivedCategory (Sheaf ((formalSiteFibre w X).smallEtaleTopology)
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) :
    ∀ m : ℕ, Nonempty (Γ.obj (LN.obj (DerivedCategory.Q.obj
        (((sheafRestrictScalars (X := formalSiteFibre w X)
          (PowerSeries.C (R := w.adicCompletionIntegers H))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (gradedLubinTatePiece M hw π X m)))) ≅
      Γ.obj (LD.obj (DerivedCategory.Q.obj
        (((sheafTensorHBarPow (X := formalSiteFibre w X) w m).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Ω)))) := by
  obtain ⟨-, -, -, e, -⟩ := h
  exact fun m => ⟨Γ.mapIso (e m)⟩

end GradedComparisonSection

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

/-- Joint-hypothesis non-vacuity and non-triviality witness for §§III.4.5.3 and III.4.5.5: over
`F = H = ℚ` at any rational prime `p` we jointly construct the canonical multiplicative model `M`,
the place `v = w` above `p` with uniformizer `ϖ_w ∈ ℤ_p`, the standard framed chart of the line, the
lifts `R_J` (`J = 0`, with `x_{1,0} = x_1`) and `R_{J+1}` (`x_{1,1} = x_1^p`) satisfying every
clause of `IsFrobeniusTwistLift`, the completions `C_{0,w}`, `Gw` and `Ωw`. There
`e = f = 1`, so `(J, s, N, Δ_v) = (0, 0, 0, 0)`, and the objects `C`, `Ω̂•_{R_J/V}`, `Ω̂•_{R_{J+1}/V}`
and `Gw` are non-zero, and the actual `h̄`-action of the graded comparison is nonzero:
the step `h̄^0 ↦ h̄^1` of `hBarPowStep` sends the generator `h̄^0` of `V h̄^0` to the nonzero
generator `h̄^1` of `V h̄^1`. -/
theorem generalComparison_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : LocalGround g v v)
      (ϖ_w : v.adicCompletionIntegers ℚ)
      (RJ : Type) (_ : CommRing RJ) (_ : Algebra (v.adicCompletionIntegers ℚ) RJ)
      (coord : MvPolynomial (Fin (polynomialChart ℚ 1).dim) (v.adicCompletionIntegers ℚ)
        →ₐ[v.adicCompletionIntegers ℚ] RJ)
      (incl : RJ →ₐ[v.adicCompletionIntegers ℚ]
        ChartCompletion v ϖ_w (polynomialChart ℚ 1).ring.obj)
      (RJ' : Type) (_ : CommRing RJ') (_ : Algebra (v.adicCompletionIntegers ℚ) RJ')
      (coord' : MvPolynomial (Fin (polynomialChart ℚ 1).dim) (v.adicCompletionIntegers ℚ)
        →ₐ[v.adicCompletionIntegers ℚ] RJ')
      (incl' : RJ' →ₐ[v.adicCompletionIntegers ℚ]
        ChartCompletion v ϖ_w (polynomialChart ℚ 1).ring.obj)
      (C Gw Ωw : DerivedCategory (ModuleCat.{1} (ULift.{1} (v.adicCompletionIntegers ℚ)))),
      Irreducible ϖ_w ∧
      residueChar v = p ∧
      v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧
      (placeIndexJ v, placeExponentS v, placeExponentN v, placeDeltaV v) = (0, 0, 0, 0) ∧
      IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v)
        (chartCoordinates v ϖ_w (polynomialChart ℚ 1)) coord incl ∧
      IsFrobeniusTwistLift ϖ_w (residueChar v) (placeIndexJ v + 1)
        (chartCoordinates v ϖ_w (polynomialChart ℚ 1)) coord' incl' ∧
      IsCompletedAtPlace v ϖ_w (deformedSpecialFibre M (polynomialChart ℚ 1).ring) C ∧
      IsCompletedAtPlace v ϖ_w
        ((derivedModHLift (𝓞 ℚ)).obj (chartFramedComplex M (polynomialChart ℚ 1))) Gw ∧
      IsCompletedAtPlace v ϖ_w (liftedDeRham (polynomialChart ℚ 1).ring) Ωw ∧
      𝟙 C ≠ 0 ∧ 𝟙 Gw ≠ 0 ∧ 𝟙 Ωw ≠ 0 ∧
      𝟙 (continuousDeRham ϖ_w RJ) ≠ 0 ∧ 𝟙 (continuousDeRham ϖ_w RJ') ≠ 0 ∧
      hBarPowStep v 0 (hBarPow v 0) = hBarPow v 1 ∧ hBarPow v 1 ≠ 0 := by
  sorry

/-- Joint-hypothesis non-vacuity and non-triviality witness for the **sheaf** theorems
III.4.5.3.1 (`atX`, `generalComparison_sheaf`) and III.4.5.5.1 (`gradedAtX`,
`gradedComparison_sheaf`): over `F = H = ℚ` at any rational prime `p`, on the formal line
`X = Spec B[x_1]` (`polynomialChart ℚ 1`), we construct jointly the multiplicative model `M`, the
place `v = w` with irreducible uniformizer `ϖ_w ∈ ℤ_p`, and **one** family `L` of functors computing
`Lη_a` on cochain maps for every nonzero scalar, such that both sheaf statements hold for the
actual sheaves `twistCrisSheaf` (levels `J` and `J + 1`) and `formsSheaf`, and such that all three
objects `𝒞_{0,w}`, `𝒟_{Y^{(J)}}`, `Ω̂•_{X/V}` are nonzero (their identity morphisms are nonzero) and
the `h̄`-step used by the graded comparison is nonzero. In particular none of the two statements is
vacuous and neither is satisfied by zero objects. -/
theorem generalComparison_sheaf_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (sg : LocalGround g v v)
      (hv : v.asIdeal.LiesOver v.asIdeal) (ϖ_w : v.adicCompletionIntegers ℚ)
      (hϖ : Irreducible ϖ_w) (X : (smoothBSchemes ℚ).FullSubcategory)
      (L : (v.adicCompletionIntegers ℚ) →
        DerivedCategory (Sheaf ((formalSiteFibre v X).smallEtaleTopology)
          (ModuleCat.{1} (ULift.{1} (v.adicCompletionIntegers ℚ)))) ⥤
        DerivedCategory (Sheaf ((formalSiteFibre v X).smallEtaleTopology)
          (ModuleCat.{1} (ULift.{1} (v.adicCompletionIntegers ℚ))))),
      X = smoothAffineBScheme (polynomialChart ℚ 1).ring ∧
      residueChar v = p ∧
      (∀ a : v.adicCompletionIntegers ℚ, a ≠ 0 → computesEta (ULift.up.{1} a) (L a)) ∧
      atX M hv ϖ_w X
        (DerivedCategory.Q.obj (twistCrisSheaf sg ϖ_w hϖ (placeIndexJ v) X))
        (DerivedCategory.Q.obj (twistCrisSheaf sg ϖ_w hϖ (placeIndexJ v + 1) X))
        (DerivedCategory.Q.obj (formsSheaf v ϖ_w X)) L ∧
      gradedAtX M hv ϖ_w X (formsSheaf v ϖ_w X) (L (ϖ_w ^ placeExponentN v))
        (L (ϖ_w ^ (placeExponentN v + placeDeltaV v))) ∧
      𝟙 (DerivedCategory.Q.obj (completedRamifiedCrisComplex M hv ϖ_w X)) ≠ 0 ∧
      𝟙 (DerivedCategory.Q.obj (twistCrisSheaf sg ϖ_w hϖ (placeIndexJ v) X)) ≠ 0 ∧
      𝟙 (DerivedCategory.Q.obj (formsSheaf v ϖ_w X)) ≠ 0 ∧
      hBarPowStep v 0 (hBarPow v 0) = hBarPow v 1 ∧ hBarPow v 1 ≠ 0 := by
  sorry

end NonVacuityWitness

end Masullo.ADIII
