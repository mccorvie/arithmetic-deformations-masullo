module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.DirectImage
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FormalSite_Imports
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution

/-! Complete §III.4.2.4.3, pp. 323–324. The formal fibre and its completed deformation and crystalline complexes. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

section HFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.3, p. 323. The special fibre at `w` whose small étale
site models that of the formal completion by nil-invariance. -/
@[expose] def formalSiteFibre (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory) :
    Scheme.{0} :=
  pullback X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op)

/-- Characterizing equation for `formalSiteFibre`. -/
theorem formalSiteFibre_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    formalSiteFibre w X =
      pullback X.obj.hom
        (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op) := by rfl

private def formalSiteInclusion (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) : formalSiteFibre w X ⟶ X.obj.left :=
  pullback.fst X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal)).op)

/-- Paper: Complete III.4.2.4.3, p. 323. Inverse image of module sheaves on the small
étale site along the inclusion of the special fibre. -/
def onFormalSite (w : HeightOneSpectrum (𝓞 H)) (X : (smoothBSchemes H).FullSubcategory)
    (Λ : Type) [CommRing Λ] :
    Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) ⥤
      Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) :=
  let i := formalSiteInclusion w X
  letI : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
  let bc : X.obj.left.Etale ⥤ (formalSiteFibre w X).Etale :=
    MorphismProperty.Over.pullback (@Etale) ⊤ i
  sheafToPresheaf X.obj.left.smallEtaleTopology _ ⋙ bc.op.lan ⋙
    presheafToSheaf (formalSiteFibre w X).smallEtaleTopology _

private theorem onFormalSite_map_add (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ]
    {A B : Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ))} (f g : A ⟶ B) :
    (onFormalSite w X Λ).map (f + g) = (onFormalSite w X Λ).map f + (onFormalSite w X Λ).map g :=
  by
    let i := formalSiteInclusion w X
    let : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ ↦ inferInstance⟩
    let : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
      ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
    let bc : X.obj.left.Etale ⥤ (formalSiteFibre w X).Etale :=
      MorphismProperty.Over.pullback (@Etale) ⊤ i
    let L := bc.op.lan (H := ModuleCat.{1} (ULift.{1} Λ))
    have hL : ObjectProperty.preservesFiniteColimits L := by
      rw [ObjectProperty.preservesFiniteColimits_iff]
      infer_instance
    let : L.Additive := preservesFiniteColimits_le_additiveFunctor _ _ L hL
    let G := sheafToPresheaf X.obj.left.smallEtaleTopology _ ⋙ L ⋙
      presheafToSheaf (formalSiteFibre w X).smallEtaleTopology _
    exact G.map_add

instance instOnFormalSiteAdditive (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ] :
    (onFormalSite w X Λ).Additive where
  map_add := onFormalSite_map_add w X Λ _ _

/-- Paper: Complete III.4.2.4.3, pp. 323–324. The formal-site sheaves admit a
single functorial K-injective replacement for the whole diagram. -/
theorem exists_formalSiteKResolutions (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ] :
    Nonempty (KResolutions
      (Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)))) := by
  let A := Sheaf (formalSiteFibre w X).smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ))
  let : IsGrothendieckAbelian.{1} A := Sheaf.isGrothendieckAbelian_of_small _ _
  obtain ⟨R⟩ := Stacks.Injectives.exists_functorial_quasiIso_isKInjective.{1} A
  exact ⟨⟨R.functor, R.inclusion, R.quasiIso, R.isKInjective⟩⟩

section FormalScalarChange

-- As in Appendix A, Primewise.Flatness.Koszul, identify the module quotient
-- used by the adic flatness criterion with the quotient by the extended ideal.
open scoped Pointwise in
private theorem flatReduction {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [Module.Flat (R ⧸ Ideal.span {x}) (T ⧸ (Ideal.span {x}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {x}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {x}).map (algebraMap R T)
  have he : x • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem powerSeriesMap_flat {R T : Type} [CommRing R] [CommRing T]
    [IsNoetherianRing R] {f : R →+* T} (hf : f.Flat) : (PowerSeries.map f).Flat := by
  let A := PowerSeries R
  let B := PowerSeries T
  let I : Ideal A := Ideal.span {PowerSeries.X}
  let := (PowerSeries.map f).toAlgebra
  have hX : algebraMap A B PowerSeries.X = PowerSeries.X := PowerSeries.map_X f
  have hI : I.map (algebraMap A B) = Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  have hc : IsAdicComplete I B := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := B) I B).mp
    rw [hI, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff _
  have hr : IsSMulRegular B (PowerSeries.X : A) := by
    rw [← isSMulRegular_algebraMap_iff B, hX]
    exact PowerSeries.X_mul_injective
  -- Modulo X the map of power series rings is the original coefficient map.
  let J := I.map (algebraMap A B)
  let e := (PowerSeries.quotientSpanXAlgEquiv R R).toRingEquiv
  let e' := (Ideal.quotEquivOfEq hI).trans (PowerSeries.quotientSpanXAlgEquiv T T).toRingEquiv
  have he : e'.toRingHom.comp (algebraMap (A ⧸ I) (B ⧸ J)) = f.comp e.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact (PowerSeries.quotientSpanXAlgEquiv_mk (A := T) (PowerSeries.map f p)).trans
      ((PowerSeries.constantCoeff_map f p).trans
        (congrArg f (PowerSeries.quotientSpanXAlgEquiv_mk (A := R) p)).symm)
  have hflat : Module.Flat (A ⧸ I) (B ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left
      (g := e'.toRingHom) e'.bijective, he]
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  have := flatReduction (T := B) (PowerSeries.X : A)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem extendOnEtale_exact (Y : Scheme.{0}) {R T : Type} [CommRing R] [CommRing T]
    {f : R →+* T} (hf : f.Flat) :
    PreservesFiniteLimits (sheafExtendScalars (X := Y) f) ∧
      PreservesFiniteColimits (sheafExtendScalars (X := Y) f) := by
  rw [sheafExtendScalars_def]
  constructor
  · have hu : (uliftRingHom f).Flat := RingHom.Flat.ulift_iff.{1, 1}.mpr hf
    have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hu
    constructor
    intro J _ _
    infer_instance
  · -- Restriction of scalars preserves sheaves, so the presheaf adjunction restricts.
    let J := Y.smallEtaleTopology
    let E := ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom f)
    let U := ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom f)
    let L := sheafToPresheaf J _ ⋙ (Functor.whiskeringRight _ _ _).obj E ⋙ presheafToSheaf J _
    let adj : L ⊣ sheafCompose J U :=
      (((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom f)).whiskerRight
        Y.Etaleᵒᵖ).comp (sheafificationAdjunction J _)).restrictFullyFaithful
        (fullyFaithfulSheafToPresheaf J _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
    have : L.IsLeftAdjoint := adj.isLeftAdjoint
    exact inferInstanceAs (PreservesFiniteColimits L)

private theorem etaleLan_leftExact {Y Z : Scheme.{0}} (u : Y.Etale ⥤ Z.Etale)
    [RepresentablyFlat u] (R : Type 1) [CommRing R] :
    PreservesFiniteLimits (u.op.lan (H := ModuleCat.{1} R)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{1}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation _ J
  intro V
  -- At each V the Kan extension is a filtered colimit of modules.
  have : IsFiltered (CostructuredArrow u.op V) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence u V.unop)
  have : AB5OfSize.{0, 1} (ModuleCat.{1} R) :=
    AB5OfSize_of_univLE.{0, 1, 1, 1} _
  have : HasExactColimitsOfShape (CostructuredArrow u.op V) (ModuleCat.{1} R) := inferInstance
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit (ModuleCat.{1} R) u.op V).symm

private theorem etalePullback_exact {Y Z : Scheme.{0}} (i : Z ⟶ Y) (R : Type 1) [CommRing R] :
    let u := Stacks.EtaleCohomology.smallEtaleBaseChange i
    let L := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{1} R) ⋙ u.op.lan ⋙
      presheafToSheaf Z.smallEtaleTopology _
    PreservesFiniteLimits L ∧ PreservesFiniteColimits L := by
  intro u L
  have : PreservesFiniteLimits (u.op.lan (H := ModuleCat.{1} R)) := etaleLan_leftExact u R
  have : L.IsLeftAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (ModuleCat.{1} R)
      Y.smallEtaleTopology Z.smallEtaleTopology).isLeftAdjoint
  exact ⟨inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf Y.smallEtaleTopology
    (ModuleCat.{1} R) ⋙ u.op.lan ⋙ presheafToSheaf Z.smallEtaleTopology _)), inferInstance⟩

private theorem formalSiteChange_exact (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) {R T : Type} [CommRing R] [CommRing T]
    {f : R →+* T} (hf : f.Flat) :
    let G := sheafExtendScalars (X := X.obj.left) f ⋙ onFormalSite w X T
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G := by
  have hu : PreservesFiniteLimits (onFormalSite w X T) ∧
      PreservesFiniteColimits (onFormalSite w X T) :=
    etalePullback_exact (formalSiteInclusion w X) (ULift.{1} T)
  obtain ⟨h₁, h₂⟩ := hu
  obtain ⟨h₃, h₄⟩ := extendOnEtale_exact X.obj.left hf
  exact ⟨inferInstance, inferInstance⟩

end FormalScalarChange

/-- Paper: Complete III.4.2.4.3, pp. 323–324. Scalar extension to the completed
coefficient ring and inverse image to the formal fibre are exact. -/
theorem formalSite_scalarChange_exact (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    let D := PowerSeries (w.adicCompletionIntegers H)
    let V := w.adicCompletionIntegers H
    let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
    let G₀ := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G ∧
      PreservesFiniteLimits G₀ ∧ PreservesFiniteColimits G₀ := by
  have hf : (algebraMap (𝓞 H) (w.adicCompletionIntegers H)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hd : (localDiscMap w).Flat := powerSeriesMap_flat hf
  obtain ⟨hlim, hcolim⟩ := formalSiteChange_exact w X hd
  exact ⟨hlim, hcolim, formalSiteChange_exact w X hf⟩

/-- Paper: Complete III.4.2.4.3, pp. 323–324. The complex used in the completion
tower is resolved after the change of scalars and inverse image to the formal fibre. -/
def formalDeformationResolution (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⥤
      CochainComplex (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  let D := PowerSeries (w.adicCompletionIntegers H)
  let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
  deformationPushforwardComplexFunctor M X ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (exists_formalSiteKResolutions w X D).some.J

/-- Inverse image on the formal site is computed by left Kan extension and sheafification. -/
theorem onFormalSite_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ] :
    ∃ bc : X.obj.left.Etale ⥤ (formalSiteFibre w X).Etale,
      onFormalSite w X Λ = sheafToPresheaf X.obj.left.smallEtaleTopology _ ⋙ bc.op.lan ⋙
        presheafToSheaf (formalSiteFibre w X).smallEtaleTopology _ := by
  let i := formalSiteInclusion w X
  let : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ ↦ inferInstance⟩
  let : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
  exact ⟨MorphismProperty.Over.pullback (@Etale) ⊤ i, rfl⟩

/-- Compute the functorial resolution on the formal fibre. -/
theorem formalDeformationResolution_def (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    let D := PowerSeries (w.adicCompletionIntegers H)
    let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
    formalDeformationResolution M w X =
      deformationPushforwardComplexFunctor M X ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (exists_formalSiteKResolutions w X D).some.J := by rfl

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6), p. 323. The `m`-th filtered Lubin--Tate complex
`ℱ^m 𝒢_w = LΛ_{(w, h)} Rν_*(h^m 𝒪)` at a place `w ∣ v` with uniformizer `ϖ_w ∈ V = 𝒪_{H_w}`
and `D = V⟦h⟧`. -/
@[expose] def filteredLubinTateComplex {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (_hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  derivedPairCompletion (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).obj (hPowerSubsheaf M X m))

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6), p. 323. The completed Lubin--Tate complex
`𝒢_w = ℱ^0 𝒢_w = LΛ_{(w, h)} Rν_* 𝒪` on the small étale site of the formal fibre. -/
@[expose] def lubinTateComplex {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  filteredLubinTateComplex M hw ϖ_w X 0

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6)–(III.4.2.4.7), p. 323. Filtration transition
morphism `ℱ^{m+1} 𝒢_w ⟶ ℱ^m 𝒢_w`. -/
def filteredLubinTateStep {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateComplex M hw ϖ_w X (m + 1) ⟶ filteredLubinTateComplex M hw ϖ_w X m :=
  derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).map (hPowerSubsheafStep M X m))

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. Multiplication-by-`h^m` morphism
`𝒢_w ⟶ ℱ^m 𝒢_w`. -/
def lubinTateFromZeroMap {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    lubinTateComplex M hw ϖ_w X ⟶ filteredLubinTateComplex M hw ϖ_w X m :=
  derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).map (hPowerSubsheafFromZero M X m))

/-- Characterizing equation of `filteredLubinTateStep`. -/
theorem filteredLubinTateStep_def {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateStep M hw ϖ_w X m =
      derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
        ((formalDeformationResolution M w X).map (hPowerSubsheafStep M X m)) := by
  rfl

/-- Characterizing equation of `lubinTateFromZeroMap`. -/
theorem lubinTateFromZeroMap_def {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    lubinTateFromZeroMap M hw ϖ_w X m =
      derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
        ((formalDeformationResolution M w X).map (hPowerSubsheafFromZero M X m)) := by
  rfl

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.7), p. 323. The `m`-th graded piece
`gr^m_ℱ 𝒢_w = cofib(ℱ^{m+1} 𝒢_w ⟶ ℱ^m 𝒢_w)` on the small étale site of the formal fibre. -/
@[expose] def gradedLubinTatePiece {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))) ℤ :=
  CochainComplex.mappingCone (filteredLubinTateStep M hw ϖ_w X m)

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.7), p. 323. Because derived direct image and derived
completion preserve exact triangles, `gr^m_ℱ 𝒢_w ≃ LΛ_{(w, h)} Rν_*(h^m 𝒪 / h^{m+1} 𝒪)` in
`D(Z_ét, ULift D)`. -/
theorem gradedLubinTatePiece_iso_quotSheaf {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    Nonempty (DerivedCategory.Q.obj (gradedLubinTatePiece M hw ϖ_w X m) ≅
      DerivedCategory.Q.obj
        (derivedPairCompletion (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
          ((formalDeformationResolution M w X).obj (hPowerQuotSheaf M X m)))) := by sorry

/-! #### Completed ramified crystalline sheaf `𝒞_{0,w}`, graded factor `V h̄^m`, and
Proposition III.4.2.4.4 -/

/-- Paper: Complete III.4.2.4.3, p. 324. The derived `w`-completed ramified crystalline complex
`𝒞_{0,w} = LΛ_w R u_* 𝒪_{Cris_A(X/B)}` on the formal fibre over `V = 𝒪_{H_w}`. -/
def completedRamifiedCrisComplex {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (_hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex
      (Sheaf (formalSiteFibre w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) ℤ :=
  let V := w.adicCompletionIntegers H
  let G := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
  let K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj))
  derivedElemCompletion (ULift.up ϖ_w) ((exists_formalSiteKResolutions w X V).some.J.obj K)

/-- Paper: Complete III.4.2.4.2–3, pp. 323–324. The special-fibre comparison on
small étale sheaves, after exact scalar extension and inverse image to the formal fibre,
before either Milnor completion.
Reconstruction: The comparison on affine étale charts is the one of
Theorem III.4.2.4.2, compatible with restriction in the direct-image construction. -/
theorem formalSite_specialFibre_beforeCompletion (w : HeightOneSpectrum (𝓞 H))
    (X : (smoothBSchemes H).FullSubcategory) :
    let V := w.adicCompletionIntegers H
    let D := PowerSeries V
    let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
    let G₀ := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
    let resV := sheafRestrictScalars (X := formalSiteFibre w X) (PowerSeries.C (R := V))
    let P := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((deformationPushforwardComplexFunctor M X).obj (deformationStructureSheaf M X))
    let K := (G₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj))
    Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj
      ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (derivedElemStage (ULift.up (PowerSeries.X : D)) P 0))) := by sorry

/-- Paper: Complete III.4.2.4.3, p. 324. By Theorem III.4.2.4.2, the completed ramified
crystalline complex satisfies `𝒞_{0,w} ≃ 𝒢_w ⊗ᴸ_D V` (i.e. `𝒢_w /ᴸ h` viewed over `V`). -/
theorem completedRamifiedCris_iso_specialFibre {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) :
    let resV := sheafRestrictScalars (X := formalSiteFibre w X)
      (PowerSeries.C (R := w.adicCompletionIntegers H))
    Nonempty (DerivedCategory.Q.obj (completedRamifiedCrisComplex M hw ϖ_w X) ≅
      DerivedCategory.Q.obj
        ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (derivedElemStage (ULift.up (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)))
            (lubinTateComplex M hw ϖ_w X) 0))) := by
  have _ := hϖ
  let V := w.adicCompletionIntegers H
  let D := PowerSeries V
  let Z := formalSiteFibre w X
  let G := sheafExtendScalars (X := X.obj.left) (localDiscMap w) ⋙ onFormalSite w X D
  let G₀ := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite w X V
  let L := deformationPushforwardComplexFunctor M X ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)
  let P := L.obj (hPowerSubsheaf M X 0)
  let K := (G₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (ramifiedCrisPushforwardComplex M (ramifiedCrisStructureSheaf M X.obj))
  have h₀ : (ULift.up (PowerSeries.X ^ 0 : S)) • 𝟙 (deformationStructureSheaf M X) =
      𝟙 (deformationStructureSheaf M X) := by
    rw [pow_zero]
    exact one_smul (ULift.{1} S) _
  let e₀ : hPowerSubsheaf M X 0 ≅ deformationStructureSheaf M X :=
    image.eqToIso h₀ ≪≫ imageMonoIsoSource _
  obtain ⟨d⟩ := formalSite_specialFibre_beforeCompletion M w X
  obtain ⟨e⟩ := formalSiteReduction_congr Z (DerivedCategory.Q.mapIso (L.mapIso e₀.symm))
  have : Module.IsTorsionFree V D := Module.IsTorsionFree.of_smul_eq_zero (fun r p h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun h' => PowerSeries.C_injective (h'.trans (map_zero _).symm)) id)
  have hf : (PowerSeries.C (R := V)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  exact formalSiteCompletion_of_specialFibre Z ϖ_w hf (exists_formalSiteKResolutions w X D).some
    (exists_formalSiteKResolutions w X V).some P K (d ≪≫ e)

end HFiltration

end Masullo.ADIII
