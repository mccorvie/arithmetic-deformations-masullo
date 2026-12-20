module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration

/-! Complete, Part III, Chapter 4, §III.4.5.1.1, p. 344. Completion
`M_w = LLambda_{(w,h)} M` of an `S = B[[h]]`-complex at a finite place `w` of `H`: flat extension
of scalars to `D = V[[h]]` along `localDiscMap w`, followed by derived `(varpi_w, h)`-adic
completion, and the resulting notion of a morphism of `D(S)` that becomes an equivalence after
completion at `w` (clause (2) of Theorem III.4.5.1.1). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

section CompletionAtPlace

variable {H : Type} [Field H] [NumberField H]

/-- Paper: Complete §III.4.5.1.1, p. 344. Extension of scalars `S = B⟦h⟧ → D = V⟦h⟧` to the
formal disc at `w`, on universe-lifted module categories. This change of scalars is flat
(`formalSite_scalarChange_exact`), so no derived correction is needed. -/
@[expose] def scalarChangeToDisc (w : HeightOneSpectrum (𝓞 H)) :
    ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H))) ⥤
      ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))) :=
  ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom (localDiscMap w))

/-- Characterizing equation for `scalarChangeToDisc`. -/
theorem scalarChangeToDisc_def (w : HeightOneSpectrum (𝓞 H)) :
    scalarChangeToDisc w =
      ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom (localDiscMap w)) := by rfl

/-- Extension of scalars along a homomorphism of `Type 1` rings is a left adjoint. Mathlib's
generic instance is stated for `extendScalars.{u₁, u₂, max u₂ w}` and leaves the stuck universe
constraint `1 =?= max 1 ?w` at this universe, so it is pinned here. -/
instance instIsLeftAdjointExtendScalarsOne {A₁ A₂ : Type 1} [CommRing A₁] [CommRing A₂]
    (f : A₁ →+* A₂) : (ModuleCat.extendScalars.{1, 1, 1} f).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} f).isLeftAdjoint

/-- Extension of scalars is additive, hence preserves zero morphisms. -/
instance instPreservesZeroMorphismsScalarChangeToDisc (w : HeightOneSpectrum (𝓞 H)) :
    (scalarChangeToDisc w).PreservesZeroMorphisms := by
  rw [scalarChangeToDisc_def]
  infer_instance

/-- Paper: Complete §III.4.5.1.1, p. 344. The completion `M_w = LΛ_{(w,h)} M` of an
`S`-complex: extension of scalars to `D = V⟦h⟧` followed by derived `(ϖ_w, h)`-completion. -/
@[expose] def completedAtPlace (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (K : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) ℤ :=
  derivedPairCompletion (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    (((scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)

/-- Characterizing equation for `completedAtPlace`. -/
theorem completedAtPlace_def (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    (K : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ) :
    completedAtPlace w ϖ_w K =
      derivedPairCompletion (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
        (((scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by rfl

/-- Paper: Complete §III.4.5.1.1, p. 344. Completion of a map of `S`-complexes at `w`. -/
@[expose] def completedAtPlaceMap (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H)
    {K L : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ} (φ : K ⟶ L) :
    completedAtPlace w ϖ_w K ⟶ completedAtPlace w ϖ_w L :=
  derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    (((scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)

/-- Characterizing equation for `completedAtPlaceMap`. -/
theorem completedAtPlaceMap_def (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H)
    {K L : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ} (φ : K ⟶ L) :
    completedAtPlaceMap w ϖ_w φ =
      derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
        (((scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by rfl

/-- Paper: Complete Theorem III.4.5.1.1, clause (2), p. 344. A morphism of `D(S)` whose
completion `(·)_w = LΛ_{(w,h)}(·)` at the place `w` is an equivalence: some cochain model of the
morphism becomes an isomorphism in `D(D)` after extension of scalars to `D = V⟦h⟧` and derived
`(ϖ_w, h)`-completion. -/
@[expose] def IsCompletedEquivalenceAtPlace (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H)
    {Z Z' : DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H))))} (φ : Z ⟶ Z') :
    Prop :=
  ∃ (K L : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ) (ψ : K ⟶ L)
    (eK : DerivedCategory.Q.obj K ≅ Z) (eL : DerivedCategory.Q.obj L ≅ Z'),
    DerivedCategory.Q.map ψ ≫ eL.hom = eK.hom ≫ φ ∧
      IsIso (DerivedCategory.Q.map (completedAtPlaceMap w ϖ_w ψ))

/-- Characterizing equation for `IsCompletedEquivalenceAtPlace`. -/
theorem isCompletedEquivalenceAtPlace_def (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H)
    {Z Z' : DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H))))} (φ : Z ⟶ Z') :
    IsCompletedEquivalenceAtPlace w ϖ_w φ ↔
      ∃ (K L : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ) (ψ : K ⟶ L)
        (eK : DerivedCategory.Q.obj K ≅ Z) (eL : DerivedCategory.Q.obj L ≅ Z'),
        DerivedCategory.Q.map ψ ≫ eL.hom = eK.hom ≫ φ ∧
          IsIso (DerivedCategory.Q.map (completedAtPlaceMap w ϖ_w ψ)) := by rfl

/-- `IsCompletedEquivalenceAtPlace` is not vacuous: a map of cochain models whose completion is a
derived isomorphism is a completed equivalence at `w`. -/
theorem isCompletedEquivalenceAtPlace_of_isIso_completion (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H)
    {K L : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ} (ψ : K ⟶ L)
    (hψ : IsIso (DerivedCategory.Q.map (completedAtPlaceMap w ϖ_w ψ))) :
    IsCompletedEquivalenceAtPlace w ϖ_w (DerivedCategory.Q.map ψ) :=
  ⟨K, L, ψ, Iso.refl _, Iso.refl _, by simp, hψ⟩

-- TODO(later): `derivedPairCompletionMapF` and the stage maps of
-- `Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.Models` are not `@[expose]`d and the module
-- proves only `derivedPairCompletionMapF_comp`, so `LΛ_{(ϖ_w, h)} (𝟙 K) = 𝟙` cannot be derived
-- here. Once an exposed `derivedPairCompletionMapF_id` exists upstream this becomes a one-liner
-- from `isCompletedEquivalenceAtPlace_of_isIso_completion`.
/-- Every identity of `D(S)` is a completed equivalence at `w`. -/
theorem isCompletedEquivalenceAtPlace_id (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H)
    (K : CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ) :
    IsCompletedEquivalenceAtPlace w ϖ_w (𝟙 (DerivedCategory.Q.obj K)) := by
  sorry

end CompletionAtPlace

end Masullo.ADIII
