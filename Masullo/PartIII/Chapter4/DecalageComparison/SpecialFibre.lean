module

public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration
public import Masullo.PartIII.Chapter4.FormalGroupDerivative
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Masullo.PartIII.Chapter4.DecalageComparison.CompletionAtPlace
import Masullo.PartIII.Chapter4.DecalageComparison_Imports

/-! Complete, Part III, Chapter 4, §III.4.5.1, pp. 344–345. The special fibre `C_0(R)` of the
integral deformed de Rham complex, the ordinary de Rham complex `Ω•_{R/B}`, the comparison `ε_R`
of (III.4.5.1.5) and the smooth framed charts `(R, g)` used by every theorem of §III.4.5.

This module is the first layer of `Masullo.PartIII.Chapter4.DecalageComparison`; it is split off so
that the later submodules (`IntegralDecomposition`, `GeneralComparison`) can use the charts. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard

section LocalCriterion

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

/-- Paper: Complete §III.4.5.1, p. 344. A smooth `B`-algebra `R` viewed as the smooth affine
`B`-scheme `Spec R`, on which the deformed de Rham complex `GΩ_R` of (III.4.5.1.3) is formed. -/
@[expose] def smoothAffineBScheme (R : (smoothBAlgebras H).FullSubcategory) :
    (smoothBSchemes H).FullSubcategory :=
  ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩

/-- Characterizing equation for `smoothAffineBScheme`. -/
theorem smoothAffineBScheme_def (R : (smoothBAlgebras H).FullSubcategory) :
    smoothAffineBScheme R = ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩ := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. Derived reduction modulo `h` on universe-lifted
`S = B⟦h⟧`-complexes: `− ⊗ᴸ_{ULift S} ULift B` along the constant-term homomorphism. -/
@[expose] def derivedModHLift (B : Type) [CommRing B] :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries B))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} B)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{1, 1, 0}
    (uliftRingHom (PowerSeries.constantCoeff (R := B)))).functor

/-- Characterizing equation for `derivedModHLift`. -/
theorem derivedModHLift_def (B : Type) [CommRing B] :
    derivedModHLift B =
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{1, 1, 0}
        (uliftRingHom (PowerSeries.constantCoeff (R := B)))).functor := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The special fibre `C_0(R) = GΩ_R ⊗ᴸ_S B`
of the integral deformed de Rham complex, as an object of `D(ULift B)`. -/
@[expose] def deformedSpecialFibre (R : (smoothBAlgebras H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  (derivedModHLift (𝓞 H)).obj (deformedDeRham M (smoothAffineBScheme R))

/-- Characterizing equation for `deformedSpecialFibre`. -/
theorem deformedSpecialFibre_def (R : (smoothBAlgebras H).FullSubcategory) :
    deformedSpecialFibre M R =
      (derivedModHLift (𝓞 H)).obj (deformedDeRham M (smoothAffineBScheme R)) := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. The algebraic de Rham complex `Ω•_{R/B}` of a smooth
`B`-algebra, lifted to `D(ULift B)`. -/
@[expose] def liftedDeRham (R : (smoothBAlgebras H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  (moduleCatLift (𝓞 H)).mapDerivedCategory.obj (deRhamDerivedComplex (𝓞 H) R.obj)

/-- Characterizing equation for `liftedDeRham`. -/
theorem liftedDeRham_def (R : (smoothBAlgebras H).FullSubcategory) :
    liftedDeRham R =
      (moduleCatLift (𝓞 H)).mapDerivedCategory.obj (deRhamDerivedComplex (𝓞 H) R.obj) := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. The framed complex `C_{G,g}(R)` of (III.4.5.1.2),
lifted to `D(ULift S)`. -/
@[expose] def liftedFramedDerivedComplex {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  (moduleCatLift S).mapDerivedCategory.obj (M.framedDerivedComplex t)

/-- Characterizing equation for `liftedFramedDerivedComplex`. -/
theorem liftedFramedDerivedComplex_def {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    liftedFramedDerivedComplex M t =
      (moduleCatLift S).mapDerivedCategory.obj (M.framedDerivedComplex t) := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. Ordinary (termwise) reduction modulo `h` on cochain
complexes of `B⟦h⟧`-modules, i.e. the functor whose total left derived functor is
`derivedModHLift B`. -/
@[expose] def modHCochain (B : Type) [CommRing B] :
    CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries B))) ℤ ⥤
      CochainComplex (ModuleCat.{1} (ULift.{1} B)) ℤ :=
  (ModuleCat.extendScalars.{1, 1, 1}
    (uliftRingHom (PowerSeries.constantCoeff (R := B)))).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Characterizing equation for `modHCochain`. -/
theorem modHCochain_def (B : Type) [CommRing B] :
    modHCochain B = (ModuleCat.extendScalars.{1, 1, 1}
      (uliftRingHom (PowerSeries.constantCoeff (R := B)))).mapHomologicalComplex
        (ComplexShape.up ℤ) := by rfl


/-- Paper: Complete §III.4.5.1, p. 344. The derived reduction modulo `h` together with its
comparison with the termwise reduction `modHCochain B`: `derivedModHLift B` is its functor. -/
@[expose] def derivedModHData (B : Type) [CommRing B] :=
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{1, 1, 0}
    (uliftRingHom (PowerSeries.constantCoeff (R := B)))

/-- Characterizing equation for `derivedModHData`: its functor is `derivedModHLift`. -/
theorem derivedModHData_functor (B : Type) [CommRing B] :
    (derivedModHData B).functor = derivedModHLift B := by rfl

section ScalarExtensionNormalization

open CochainComplex.DerivedExtensionScalars

/-- Paper: Complete §III.4.5.1, p. 344. The normalization of a comparison
`κ : (ULift Z) ⊗ᴸ_{ULift S} ULift B ≅ ULift (Z ⊗ᴸ_S B)`: on every cochain model `K` of `S`-modules
(`S = B⟦h⟧`) it is induced by the termwise scalar-extension map `b` — the unique map of complexes
whose adjoint in every degree is the lift of the adjunction unit `K^n → K^n ⊗_S B` — i.e. it is
*ordinary* reduction modulo `h`, so that `κ` and `−κ` are distinguished. -/
@[expose] def normalizedLift {B : Type} [CommRing B]
    (κ : ∀ Z : DerivedCategory (ModuleCat.{0} (PowerSeries B)),
      (derivedModHLift B).obj ((moduleCatLift (PowerSeries B)).mapDerivedCategory.obj Z) ≅
        (moduleCatLift B).mapDerivedCategory.obj ((derivedModH B).obj Z)) : Prop :=
  let q := PowerSeries.constantCoeff (R := B)
  let q' := uliftRingHom q
  let T := totalDerivedExtensionScalars.{0, 0, 0} q
  let T' := totalDerivedExtensionScalars.{1, 1, 0} q'
  let A := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} q
  let A' := ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} q'
  let E := (ModuleCat.extendScalars.{0, 0, 0} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let E' := (ModuleCat.extendScalars.{1, 1, 1} q').mapHomologicalComplex (ComplexShape.up ℤ)
  let U := (moduleCatLift (PowerSeries B)).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := (moduleCatLift B).mapHomologicalComplex (ComplexShape.up ℤ)
  ∀ K : CochainComplex (ModuleCat.{0} (PowerSeries B)) ℤ,
    ∃ b : E'.obj (U.obj K) ⟶ W.obj (E.obj K),
      (∀ n, A'.homEquiv _ _ (b.f n) = (moduleCatLift (PowerSeries B)).map (A.unit.app (K.X n))) ∧
      (κ (DerivedCategory.Q.obj K)).hom ≫
          (moduleCatLift B).mapDerivedCategory.map (T.comparison.app K) ≫
          ((moduleCatLift B).mapDerivedCategoryFactors.app (E.obj K)).hom =
        T'.functor.map ((moduleCatLift (PowerSeries B)).mapDerivedCategoryFactors.app K).hom ≫
          T'.comparison.app (U.obj K) ≫ DerivedCategory.Q.map b

end ScalarExtensionNormalization

/-- Paper: Complete §III.4.5.1, p. 344. Universe-lifting commutes with derived reduction modulo
`h`: for every `Z ∈ D(S)` there is an isomorphism
`(ULift Z) ⊗ᴸ_{ULift S} ULift B ≅ ULift (Z ⊗ᴸ_S B)`, natural in `Z` and **normalized** to be
ordinary reduction modulo `h` (`normalizedLift`; without it `−κ` satisfies the same naturality). -/
theorem exists_derivedModHLift_lift_iso (B : Type) [CommRing B] :
    ∃ κ : ∀ Z : DerivedCategory (ModuleCat.{0} (PowerSeries B)),
      (derivedModHLift B).obj ((moduleCatLift (PowerSeries B)).mapDerivedCategory.obj Z) ≅
        (moduleCatLift B).mapDerivedCategory.obj ((derivedModH B).obj Z),
      (∀ {Z Z' : DerivedCategory (ModuleCat.{0} (PowerSeries B))} (φ : Z ⟶ Z'),
        (derivedModHLift B).map ((moduleCatLift (PowerSeries B)).mapDerivedCategory.map φ) ≫
            (κ Z').hom =
          (κ Z).hom ≫ (moduleCatLift B).mapDerivedCategory.map ((derivedModH B).map φ)) ∧
        normalizedLift κ := by
  sorry

/-- Paper: Complete §III.4.5.1, p. 344. The chosen comparison isomorphism of
`exists_derivedModHLift_lift_iso`. -/
@[expose] def derivedModHLiftIso (B : Type) [CommRing B]
    (Z : DerivedCategory (ModuleCat.{0} (PowerSeries B))) :
    (derivedModHLift B).obj ((moduleCatLift (PowerSeries B)).mapDerivedCategory.obj Z) ≅
      (moduleCatLift B).mapDerivedCategory.obj ((derivedModH B).obj Z) :=
  (exists_derivedModHLift_lift_iso B).choose Z

/-- Naturality of `derivedModHLiftIso`. -/
theorem derivedModHLiftIso_naturality (B : Type) [CommRing B]
    {Z Z' : DerivedCategory (ModuleCat.{0} (PowerSeries B))} (φ : Z ⟶ Z') :
    (derivedModHLift B).map ((moduleCatLift (PowerSeries B)).mapDerivedCategory.map φ) ≫
        (derivedModHLiftIso B Z').hom =
      (derivedModHLiftIso B Z).hom ≫
        (moduleCatLift B).mapDerivedCategory.map ((derivedModH B).map φ) :=
  (exists_derivedModHLift_lift_iso B).choose_spec.1 φ

/-- The chosen comparison `derivedModHLiftIso` is the normalized (ordinary) reduction modulo `h`. -/
theorem derivedModHLiftIso_normalized (B : Type) [CommRing B] :
    normalizedLift (derivedModHLiftIso B) :=
  (exists_derivedModHLift_lift_iso B).choose_spec.2

/-- Paper: Complete §III.4.5.1, p. 344. Reduction modulo `h` of the lifted framed complex,
followed by the canonical identification of `C_{G,g}(R) ⊗ᴸ_S B` with `Ω•_{R/B}` of
Theorem III.4.1.2.1: the composite `(C_{G,g}(R))^{ULift} ⊗ᴸ ULift B ⟶ ULift Ω•_{R/B}`. -/
@[expose] def liftedFramedReductionHom {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra.Smooth (𝓞 H) R] {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    (derivedModHLift (𝓞 H)).obj (liftedFramedDerivedComplex M t) ⟶
      (moduleCatLift (𝓞 H)).mapDerivedCategory.obj (deRhamDerivedComplex (𝓞 H) R) :=
  (derivedModHLiftIso (𝓞 H) (M.framedDerivedComplex t)).hom ≫
    (moduleCatLift (𝓞 H)).mapDerivedCategory.map (M.framedDerivedReductionHom t)

/-- Characterizing equation for `liftedFramedReductionHom`. -/
theorem liftedFramedReductionHom_def {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra.Smooth (𝓞 H) R] {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    liftedFramedReductionHom M t =
      (derivedModHLiftIso (𝓞 H) (M.framedDerivedComplex t)).hom ≫
        (moduleCatLift (𝓞 H)).mapDerivedCategory.map (M.framedDerivedReductionHom t) := by rfl

/-! #### Smooth framed charts and the comparison `ρ_g` of Theorem III.4.5.1.1 -/


/-- Paper: Complete §III.4.5.1, (III.4.5.1.2), p. 344. A smooth framed chart `(R, g)`: a smooth
`B`-algebra `R` together with a presentation in `l = dim` coordinates and an étale frame `g`,
i.e. the coordinate-wise Taylor lifts used to define `C_{G,g}(R)`. -/
structure FramedChart (H : Type) [Field H] [NumberField H] : Type 1 where
  /-- The number `l` of coordinates of the frame. -/
  dim : ℕ
  /-- The smooth `B`-algebra `R`. -/
  ring : (smoothBAlgebras H).FullSubcategory
  /-- The chosen presentation `B[x_1, …, x_l] → R`. -/
  pres : MvPolynomial (Fin dim) (𝓞 H) →ₐ[𝓞 H] ring.obj
  /-- The étale frame `g = (g_1, …, g_l)`. -/
  frame : FrameTaylor pres

/-- The underlying algebra of a framed chart is smooth over `B`. -/
instance instSmoothFramedChartRing (ch : FramedChart H) :
    Algebra.Smooth (𝓞 H) ch.ring.obj :=
  ch.ring.property

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The integral deformed de Rham object
`GΩ_R ∈ D(ULift S)` of a framed chart. -/
@[expose] def chartDeformedDeRham (ch : FramedChart H) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  deformedDeRham M (smoothAffineBScheme ch.ring)

/-- Characterizing equation for `chartDeformedDeRham`. -/
theorem chartDeformedDeRham_def (ch : FramedChart H) :
    chartDeformedDeRham M ch = deformedDeRham M (smoothAffineBScheme ch.ring) := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.2), p. 344. The formal-group derivative complex
`C_{G,g}(R) ∈ D(ULift S)` of a framed chart. -/
@[expose] def chartFramedComplex (ch : FramedChart H) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  liftedFramedDerivedComplex M ch.frame

/-- Characterizing equation for `chartFramedComplex`. -/
theorem chartFramedComplex_def (ch : FramedChart H) :
    chartFramedComplex M ch = liftedFramedDerivedComplex M ch.frame := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. The standard framed chart of the polynomial algebra
`P_d = B[x_1, …, x_d]`, framed by the translations `x_i ↦ x_i + z`. -/
@[expose] def polynomialChart (H : Type) [Field H] [NumberField H] (d : ℕ) : FramedChart H where
  dim := d
  ring := ⟨CommAlgCat.of (𝓞 H) (MvPolynomial (Fin d) (𝓞 H)), ⟨inferInstance, inferInstance⟩⟩
  pres := AlgHom.id (𝓞 H) (MvPolynomial (Fin d) (𝓞 H))
  frame := polyFrameTaylor H d

/-- Characterizing equations for `polynomialChart`. -/
theorem polynomialChart_dim (d : ℕ) : (polynomialChart H d).dim = d := by rfl

end LocalCriterion

end Masullo.ADIII
