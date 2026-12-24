module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.AdjoinRoot
public import Masullo.PartI.Chapter2.CrystallineSite.ComparisonExact
public import Masullo.PartI.Chapter3.Absolute.QOmegaBridge
public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Charts
import Masullo.PartI.Chapter3.Periods.GaussianObstruction_Imports

/-!
# The Gaussian example in degree zero

Paper: Complete Theorem I.3.5.3.2, p. 104 (TeX 8095–8108).

Write `G(R) = R[z]/(z²+1)`. For `B₂ = ℤ[1/2]` the cover `Spec G(B₂)` is finite étale.
The comparison with the empty Jackson frame computes its completed sections as
`G(B₂)⟦h⟧`. Splitting the coefficients in the basis `1,z` and then inverting `h`
gives `gaussianQ`. Evaluating singular classes at `i` and `−i` gives `gaussianV`.

The project defines `QY` and `VY` as modules in every degree. In degree zero the
formulas `gaussianQMul_tmul` and `gaussianVMul_tmul` record multiplication on
representatives. A multiplicative linear equivalence would split the quadratic
algebra over `L₂`, contradicting `Masullo.ADII.Scholze.split_obstruction`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze (bettiToComplex complexPoints bettiCoh singularCohomologyInt
  singularCochainComplexInt affineComplexEval ComplexPointSet complexPointTopology)
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "D₂" => PowerSeries B₂
local notation "L₂" => LaurentSeries B₂
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "z(" R ")" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R)

section Geometry

open Polynomial

private theorem quadMonic (R : Type) [CommRing R] :
    (Polynomial.X ^ 2 + 1 : Polynomial R).Monic := by
  simpa only [map_one] using monic_X_pow_add_C (1 : R) two_ne_zero

private theorem rootSq (R : Type) [CommRing R] : z(R) ^ 2 + 1 = 0 := by
  have e := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : Polynomial R))
  rwa [map_add, map_pow, AdjoinRoot.mk_X, map_one] at e

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The affine scheme of square roots
of minus one over the integers with 2 inverted. -/
@[expose] def gaussian : Over (Spec (CommRingCat.of B₂)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap B₂ G(B₂))))

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The derivative at the universal
root is a unit, since both 2 and the root are invertible. -/
theorem gaussian_etale_algebra : Algebra.Etale B₂ G(B₂) := by
  have h2 : IsUnit (2 : B₂) := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := B₂) (((2 : ℕ+) : ℕ) : ℤ)
    change IsUnit ((algebraMap ℤ B₂) 2) at hu
    rwa [map_ofNat] at hu
  have hz : IsUnit z(B₂) := by
    refine isUnit_of_dvd_one ⟨-z(B₂), ?_⟩
    rw [mul_neg, ← pow_two, eq_neg_of_add_eq_zero_left (rootSq B₂), neg_neg]
  apply (quadMonic B₂).etale_adjoinRoot_iff.mpr
  apply separable_iff_isUnit_mk_derivative.mpr
  simp only [map_add, derivative_one, add_zero, derivative_X_pow, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, map_mul, AdjoinRoot.mk_X]
  exact (h2.map (C : B₂ →+* Polynomial B₂) |>.map (AdjoinRoot.mk _)).mul hz

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The Gaussian cover is étale. -/
theorem gaussian_etale : Etale gaussian.hom :=
  (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom (algebraMap B₂ G(B₂)))).mpr
      (RingHom.etale_algebraMap.mpr gaussian_etale_algebra)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The monic equation makes the cover finite. -/
theorem gaussian_finite : IsFinite gaussian.hom :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap B₂ G(B₂)))).mpr
    (RingHom.finite_algebraMap.mpr (AdjoinRoot.powerBasis' (quadMonic B₂)).finite)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Smoothness of the Gaussian example. -/
theorem gs : Smooth gaussian.hom := by
  have := gaussian_etale
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Properness of the Gaussian example. -/
theorem gp : IsProper gaussian.hom := by
  have := gaussian_finite
  infer_instance

private theorem etaleIntHom : (algebraMap ℤ G(B₂)).Etale := by
  have h1 : (algebraMap ℤ B₂).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (((2 : ℕ+) : ℕ) : ℤ))
  have h2 : (algebraMap B₂ G(B₂)).Etale := RingHom.etale_algebraMap.mpr gaussian_etale_algebra
  rw [RingHom.ext_int (algebraMap ℤ G(B₂)) ((algebraMap B₂ G(B₂)).comp (algebraMap ℤ B₂))]
  exact RingHom.Etale.stableUnderComposition _ _ h1 h2

attribute [local instance high] Ring.toIntAlgebra

private theorem etaleInt : Algebra.Etale ℤ G(B₂) := by
  apply RingHom.etale_algebraMap.mp
  exact (fun (f : ℤ →+* G(B₂)) (hf : f.Etale) =>
    (RingHom.ext_int f (algebraMap ℤ G(B₂))) ▸ hf) _ etaleIntHom

end Geometry

section DegreeZero

/-- With zero outgoing differential the class has a unique representative. -/
private def zeroCochains {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℕ)
    (hK : K.d 0 1 = 0) : K.homology 0 ≅ K.X 0 :=
  (asIso (K.homologyπ 0)).symm ≪≫
    K.iCyclesIso 0 1 (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl)) hK

end DegreeZero

/-! ### Formal étaleness at each precision -/

section FiniteLevels
attribute [local instance high] Ring.toIntAlgebra

local notation "J" => Ideal.span {(PowerSeries.X : PowerSeries G(B₂))}

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. At every positive precision,
the unique lift of the identity on Gaussian coefficients is the constant lift.
Thus the empty frame needs no further choices of lifted coordinates. -/
theorem gaussianLift_unique (n : ℕ) (u : G(B₂) →+* PowerSeries G(B₂) ⧸ J ^ (n + 1))
    (hu : ∀ x, Ideal.Quotient.factor (Ideal.pow_le_self (I := J) (Nat.succ_ne_zero n)) (u x) =
      Ideal.Quotient.mk J (PowerSeries.C x)) :
    u = (Ideal.Quotient.mk (J ^ (n + 1))).comp PowerSeries.C := by
  have := etaleInt
  let π := Ideal.Quotient.factor (Ideal.pow_le_self (I := J) (Nat.succ_ne_zero n))
  have hn : IsNilpotent (RingHom.ker π) := by
    refine ⟨n + 1, ?_⟩
    unfold π
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_mk_eq_bot_of_le le_rfl]
    rfl
  apply RingHom.toIntAlgHom_injective
  exact Algebra.FormallyUnramified.ext' π hn _ _ hu

end FiniteLevels

/-! ### The empty Jackson frame and completed sections -/

section EmptyFrame

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "hat(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "H₀(" R ")" => DerivedCategory.homologyFunctor (ModuleCat R) 0
local notation "Res" => ModuleCat.restrictScalars taylor

private def jacksonZero {R : Type} [CommRing R] [Algebra S R] (E : EtaleFrame 0 R) :
    (H₀(Sh)).obj ((Qh).obj ((Hh).obj E.L)) ≅ ModuleCat.of Sh (AdicCompletion Ih hat(R)) := by
  let K := (Hh).obj E.L
  have hd : E.L.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (_ : (Fin 1 ↪o Fin 0) → hat(R)) = _
    funext i
    exact Fin.elim0 (i 0)
  have hd' : K.d 0 1 = 0 := by
    change ToricPresentation.hCompletion.map (E.L.d 0 1) = 0
    rw [hd, Functor.map_zero]
  letI : Unique (Fin 0 ↪o Fin 0) :=
    ⟨⟨RelEmbedding.refl _⟩, fun _ => by ext i; exact Fin.elim0 i⟩
  exact (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
    K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl ≪≫
    zeroCochains K hd' ≪≫
    (AdicCompletion.congr Ih (LinearEquiv.funUnique (Fin 0 ↪o Fin 0) S hat(R))).toModuleIso

private theorem hatComplete (R : Type) [CommRing R] [Algebra S R] :
    IsAdicComplete Ih hat(R) := by
  rw [← IsAdicComplete.map_algebraMap_iff («S» := R), Ideal.map_span]
  change IsAdicComplete (Ideal.span (algebraMap S R '' {h})) hat(R)
  rw [Set.image_singleton]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

/-- Use the actual framed zigzag, choosing just a presentation extending
the empty frame. The special fibre is identified by the constant lift. -/
private def emptyFrameIso (A : Affine.smoothRings.FullSubcategory) (hA : Algebra.Etale ℤ A.obj) :
    (H₀(Sh)).obj (qOmegaSh.obj A) ≅
      ModuleCat.of Sh (AdicCompletion Ih hat(S ⊗[ℤ] A.obj)) := by
  let e := MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)
  let x := (Algebra.ofId ℤ A.obj).comp e.toAlgHom
  have hx : x.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective)
      (RingHom.etale_algebraMap.mpr hA)
  let E : ZFrame 0 A.obj := ⟨x, hx⟩
  have : Algebra.Smooth ℤ A.obj := A.property
  let P := (Affine.exists_framedPresentation (by infer_instance) E.lift).choose_spec.choose
  let u := qOmegaShFramedIso P A (Affine.fiberEquiv A)
  exact (H₀(Sh)).mapIso u.symm ≪≫ jacksonZero P.toEtaleFrame

attribute [local instance high] Ring.toIntAlgebra
local notation "R₂" => (S ⊗[ℤ] G(B₂))

/-- The affine comparison fixed by compatibility with completion and pullback,
followed by restriction of the framed comparison along the Taylor map. -/
private def siteIso :
    cohomologyHabiro gaussian.hom gs 0 ≅
      (Res).obj (ModuleCat.of Sh (AdicCompletion Ih hat(R₂))) := by
  have := etaleInt
  let A : Affine.smoothRings.FullSubcategory :=
    ⟨CommRingCat.of G(B₂), by change Algebra.Smooth ℤ G(B₂); infer_instance⟩
  let e := completedCrisAffineIso A ≪≫ (qOmegaSh_restrict_iso.app A).symm
  exact (H₀(Habiro)).mapIso e ≪≫ ((Res).mapDerivedCategoryHomologyIso 0).app _ ≪≫
    (Res).mapIso (emptyFrameIso A etaleInt)

private def removeSecondCompletion (R : Type) [CommRing R] [Algebra S R] :
    AdicCompletion Ih hat(R) ≃ₗ[S] hat(R) :=
  have := hatComplete R
  (AdicCompletion.ofLinearEquiv Ih hat(R)).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Evaluation in the empty frame,
before inverting the parameter. The output is a power series with coefficients
in the Gaussian algebra, with its ordinary multiplication. -/
def gaussianSections : cohomologyD gaussian.hom gs 0 ≃+ PowerSeries G(B₂) :=
  (siteIso.toLinearEquiv.toAddEquiv.trans (removeSecondCompletion R₂).toAddEquiv).trans
    (constLiftEquiv G(B₂)).toAddEquiv

/-- The Taylor parameter acts through the variable of the completed constant lift. -/
theorem gaussianSections_X (x : cohomologyD gaussian.hom gs 0) :
    gaussianSections ((PowerSeries.X : D₂) • x) = PowerSeries.X * gaussianSections x := by
  let H := algebraMap S Habiro h
  have he : habiroToD 2 H = PowerSeries.X := by
    unfold H
    rw [h, map_sub, map_one, map_sub, map_one,
      habiroToD_q, add_sub_cancel_left]
  let y : cohomologyHabiro gaussian.hom gs 0 := x
  have hx : (PowerSeries.X : D₂) • x = H • y := by
    rw [← he]
    exact habiroToD_smul _ gs 0 H y
  rw [hx]
  let e := siteIso.toLinearEquiv
  let f := removeSecondCompletion R₂
  let u := constLiftEquiv G(B₂)
  change u (f (e (H • y))) = PowerSeries.X * u (f (e y))
  rw [map_smul, ModuleCat.restrictScalars.smul_def, taylor_algebraMap]
  let a : AdicCompletion Ih hat(R₂) := e y
  change u (f (algebraMap S Sh h • a)) = PowerSeries.X * u (f a)
  rw [IsScalarTower.algebraMap_smul, map_smul, Algebra.smul_def]
  erw [map_mul, (constLiftEquiv_spec G(B₂)).1]

end EmptyFrame

section ConstantFrame

open Hab.TaylorNatural Masullo.Foundations Opposite

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "hat(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "H₀(" R ")" => DerivedCategory.homologyFunctor (ModuleCat R) 0
local notation "Res" => ModuleCat.restrictScalars taylor

private theorem emptyFrameIso_eq (A : Affine.smoothRings.FullSubcategory)
    (hA : Algebra.Etale ℤ A.obj) :
    ∃ (k : ℕ) (P : FramedPresentation 0 k (S ⊗[ℤ] A.obj)),
      emptyFrameIso A hA =
        (H₀(Sh)).mapIso (qOmegaShFramedIso P A (Affine.fiberEquiv A)).symm ≪≫
          jacksonZero P.toEtaleFrame := by
  let u := MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)
  let a := (Algebra.ofId ℤ A.obj).comp u.toAlgHom
  have ha : a.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective u.bijective)
      (RingHom.etale_algebraMap.mpr hA)
  let E : ZFrame 0 A.obj := ⟨a, ha⟩
  have : Algebra.Smooth ℤ A.obj := A.property
  let P := (Affine.exists_framedPresentation (by infer_instance) E.lift).choose_spec.choose
  exact ⟨_, P, rfl⟩

attribute [local instance high] Ring.toIntAlgebra
local notation "R₂" => (S ⊗[ℤ] G(B₂))

private theorem jacksonZero_constant {R : Type} [CommRing R] [Algebra S R] (E : EtaleFrame 0 R)
    (y : (H₀(Sh)).obj ((Qh).obj ((Hh).obj E.L))) (x : hat(R))
    (he : (removeSecondCompletion R) ((jacksonZero E).hom.hom y) = x) :
    let K := (Hh).obj E.L
    let j := (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
      K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
    (K.iCycles 0).hom ((asIso (K.homologyπ 0)).inv.hom (j.hom.hom y)) =
      AdicCompletion.of Ih (E.L.X 0) (fun _ => x) := by
  intro K j
  let : Unique (Fin 0 ↪o Fin 0) :=
    ⟨⟨RelEmbedding.refl _⟩, fun _ => by ext i; exact Fin.elim0 i⟩
  let b := AdicCompletion.congr Ih (LinearEquiv.funUnique (Fin 0 ↪o Fin 0) S hat(R))
  apply b.injective
  apply (removeSecondCompletion R).injective
  exact he.trans ((removeSecondCompletion R).apply_symm_apply x).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. One empty frame works for all
Gaussian constants. The affine comparison extends a whole-chart projection.
Reading the resulting Jackson representative in degree zero gives the
completed constant lift. -/
theorem gaussianSections_constant_frame (hA : Algebra.Smooth ℤ G(B₂)) :
    let A : Affine.smoothRings.FullSubcategory := ⟨CommRingCat.of G(B₂), hA⟩
    let Y := smoothSpec.obj (op A)
    ∃ (ε : DerivedCategory.Plus.ι.obj (cohomology Y) ≅ habiroCohomology.obj A)
      (k : ℕ) (P : FramedPresentation 0 k R₂),
      (∃ c, IsChartProjection Y c ∧
        ε.hom ≫ habiroCohomologyComplex_comparison.exists.choose.hom.app A =
          c (ChartSite.AffineEtale.whole A.obj)) ∧
      let K := (Hh).obj P.L
      let e := (completedSiteCohomology_iso Y _ ε).exists.choose ≪≫
        (qOmegaSh_restrict_iso.app A).symm
      let j := (H₀(Sh)).mapIso (qOmegaShFramedIso P A (Affine.fiberEquiv A)).symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
        K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
      let f := (H₀(Habiro)).mapIso e ≪≫ ((Res).mapDerivedCategoryHomologyIso 0).app _ ≪≫
        (Res).mapIso j
      ∀ x : G(B₂), (K.iCycles 0).hom ((asIso (K.homologyπ 0)).inv.hom
          (f.hom.hom (gaussianSections.symm (PowerSeries.C x)))) =
        AdicCompletion.of Ih ((P.L).X 0) (fun _ => constIncl G(B₂) x) := by
  intro A Y
  obtain ⟨k, P, hP⟩ := emptyFrameIso_eq A etaleInt
  refine ⟨exists_crisPullback_comparison.choose A, k, P,
    exists_crisPullback_comparison.choose_spec.1 A, ?_⟩
  intro K e j f x
  let y := (((H₀(Habiro)).mapIso e ≪≫ ((Res).mapDerivedCategoryHomologyIso 0).app _).hom.hom
    (gaussianSections.symm (PowerSeries.C x)))
  have hy : removeSecondCompletion R₂ ((emptyFrameIso A etaleInt).hom.hom y) =
      constIncl G(B₂) x := by
    apply (constLiftEquiv G(B₂)).injective
    exact (gaussianSections.apply_symm_apply (PowerSeries.C x)).trans
      ((constLiftEquiv_spec G(B₂)).2 x).symm
  rw [hP] at hy
  exact jacksonZero_constant P.toEtaleFrame
    (((H₀(Sh)).map (qOmegaShFramedIso P A (Affine.fiberEquiv A)).inv).hom y) _ hy

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The comparison used to read
constants in the empty frame is one member of an affine natural family. -/
theorem gaussianSections_constant_frame_apply (hA : Algebra.Smooth ℤ G(B₂)) :
    let A : Affine.smoothRings.FullSubcategory := ⟨CommRingCat.of G(B₂), hA⟩
    ∃ (e₀ : ∀ B : Affine.smoothRings.FullSubcategory, DerivedCategory.Plus.ι.obj
        (completedSiteCohomology (smoothSpec.obj (op B))) ≅ qOmega.obj B)
      (k : ℕ) (P : FramedPresentation 0 k R₂),
      (∀ {B C : Affine.smoothRings.FullSubcategory} (f : B ⟶ C)
        (hi : IsIso (PairedSite.targetRestriction (smoothSpec.map f.op))),
        DerivedCategory.Plus.ι.map
          (@inv _ _ _ _ (PairedSite.targetRestriction (smoothSpec.map f.op)) hi ≫
            PairedSite.sourceRestriction (smoothSpec.map f.op)) ≫
          (e₀ C).hom = (e₀ B).hom ≫ qOmega.map f) ∧
      let K := (Hh).obj P.L
      let e := e₀ A ≪≫ (qOmegaSh_restrict_iso.app A).symm
      let j := (H₀(Sh)).mapIso (qOmegaShFramedIso P A (Affine.fiberEquiv A)).symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
        K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
      let f := (H₀(Habiro)).mapIso e ≪≫ ((Res).mapDerivedCategoryHomologyIso 0).app _ ≪≫
        (Res).mapIso j
      ∀ x : G(B₂), (K.iCycles 0).hom ((asIso (K.homologyπ 0)).inv.hom
          (f.hom.hom (gaussianSections.symm (PowerSeries.C x)))) =
        AdicCompletion.of Ih ((P.L).X 0) (fun _ => constIncl G(B₂) x) := by
  intro A
  obtain ⟨k, P, hP⟩ := emptyFrameIso_eq A etaleInt
  refine ⟨completedCrisAffineIso, k, P, ?_, ?_⟩
  · intro B C f hi
    exact (congrArg (· ≫ (completedCrisAffineIso C).hom)
      (RawSitePullback.completedPullback_affine f)).trans (completedCrisAffineIso_natural f)
  intro K e j f x
  let y := (((H₀(Habiro)).mapIso e ≪≫ ((Res).mapDerivedCategoryHomologyIso 0).app _).hom.hom
    (gaussianSections.symm (PowerSeries.C x)))
  have hy : removeSecondCompletion R₂ ((emptyFrameIso A etaleInt).hom.hom y) =
      constIncl G(B₂) x := by
    apply (constLiftEquiv G(B₂)).injective
    exact (gaussianSections.apply_symm_apply (PowerSeries.C x)).trans
      ((constLiftEquiv_spec G(B₂)).2 x).symm
  rw [hP] at hy
  exact jacksonZero_constant P.toEtaleFrame
    (((H₀(Sh)).map (qOmegaShFramedIso P A (Affine.fiberEquiv A)).inv).hom y) _ hy

end ConstantFrame

/-! ### The quadratic algebra over power series and Laurent series -/

section Coordinates

open Polynomial

/-- Reindex the monic power basis by the two coefficients. -/
private theorem pairBijective (R : Type) [CommRing R] [Nontrivial R] :
    Function.Bijective (fun p : R × R =>
      algebraMap R G(R) p.1 + algebraMap R G(R) p.2 * z(R)) := by
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial R).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : R)) (n := 2))
  let b := (AdjoinRoot.powerBasis' (quadMonic R)).basis.reindex (finCongr hd)
  let e := (LinearEquiv.piFinTwo R (fun _ => R)).symm.trans b.equivFun.symm
  have he : ⇑e = fun p : R × R =>
      algebraMap R G(R) p.1 + algebraMap R G(R) p.2 * z(R) := by
    funext p
    rw [LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
      AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
    change algebraMap R G(R) p.1 * z(R) ^ 0 + algebraMap R G(R) p.2 * z(R) ^ 1 = _
    rw [pow_zero, mul_one, pow_one]
  rw [← he]
  exact e.bijective

private def seriesRoot (R : Type) [CommRing R] : G(PowerSeries R) →+* PowerSeries G(R) :=
  AdjoinRoot.lift (PowerSeries.map (algebraMap R G(R))) (PowerSeries.C z(R)) (by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, ← map_pow, ← map_one PowerSeries.C,
      ← map_add, rootSq, map_zero])

private theorem coeffSeriesRoot {R : Type} [CommRing R] (a b : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (seriesRoot R
      (algebraMap (PowerSeries R) G(PowerSeries R) a +
       algebraMap (PowerSeries R) G(PowerSeries R) b * z(PowerSeries R))) =
    algebraMap R G(R) (PowerSeries.coeff n a) + algebraMap R G(R) (PowerSeries.coeff n b) * z(R) := by
  rw [map_add, map_mul, seriesRoot,
    AdjoinRoot.algebraMap_eq (Polynomial.X ^ 2 + 1 : Polynomial (PowerSeries R)),
    AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_root, map_add, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_map, PowerSeries.coeff_map]

/-- Split each coefficient of the series uniquely into its two coordinates. -/
private theorem seriesRoot_bijective (R : Type) [CommRing R] [Nontrivial R] :
    Function.Bijective (seriesRoot R) := by
  constructor
  · intro x y hxy
    obtain ⟨⟨a, b⟩, rfl⟩ := (pairBijective (PowerSeries R)).surjective x
    obtain ⟨⟨c, d⟩, rfl⟩ := (pairBijective (PowerSeries R)).surjective y
    have eq (n : ℕ) : (PowerSeries.coeff n a, PowerSeries.coeff n b) =
        (PowerSeries.coeff n c, PowerSeries.coeff n d) := by
      apply (pairBijective R).injective
      exact (coeffSeriesRoot a b n).symm.trans
        ((congrArg (PowerSeries.coeff n) hxy).trans (coeffSeriesRoot c d n))
    rw [show a = c from PowerSeries.ext fun n => congrArg Prod.fst (eq n),
      show b = d from PowerSeries.ext fun n => congrArg Prod.snd (eq n)]
  · intro f
    choose p hp using fun n => (pairBijective R).surjective (PowerSeries.coeff n f)
    refine ⟨algebraMap (PowerSeries R) G(PowerSeries R) (PowerSeries.mk fun n => (p n).1) +
      algebraMap (PowerSeries R) G(PowerSeries R) (PowerSeries.mk fun n => (p n).2) *
        z(PowerSeries R), ?_⟩
    apply PowerSeries.ext
    intro n
    rw [coeffSeriesRoot, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact hp n

private def quadBaseChange (R T : Type) [CommRing R] [CommRing T] [Algebra R T] :
    T ⊗[R] G(R) ≃ₐ[T] G(T) :=
  (AdjoinRoot.tensorAlgEquiv _ (Polynomial.X ^ 2 + 1) (by simp)).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid R T T) _ _ (by simp))

end Coordinates

section Linearity

open PowerSeries

private theorem constants {N : ℕ+} {M R : Type} [AddCommGroup M]
    [Module (PowerSeries (Localization.Away (N : ℤ))) M] [CommRing R]
    (φ : Localization.Away (N : ℤ) →+* R)
    (f : M →+ PowerSeries R) (b : Localization.Away (N : ℤ)) (x : M) :
    f (C b • x) = C (φ b) * f x := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (N : ℤ) b
  have hu := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (N : ℤ)) (N : ℤ)).pow n
  apply ((hu.map φ).map (C : R →+* PowerSeries R)).mul_left_cancel
  let d := algebraMap ℤ (Localization.Away (N : ℤ)) N ^ n
  have hh (z : M) : C (φ d) * f z = f (C d • z) := by
    simp only [d, map_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      map_nsmul, nsmul_eq_mul]
  rw [hh, ← mul_smul, ← map_mul C, ← mul_assoc, ← map_mul C, ← map_mul φ, mul_comm _ b, ha,
    eq_intCast (algebraMap ℤ (Localization.Away (N : ℤ))), map_intCast, map_intCast,
    map_intCast, Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul]

/-- To check linearity, compare coefficients by induction. The constant term
comes from localization of the integers and the tail uses compatibility with h. -/
private theorem seriesLinear {M R : Type} [AddCommGroup M] [Module D₂ M] [CommRing R]
    (φ : B₂ →+* R) (f : M →+ PowerSeries R)
    (hf : ∀ x, f ((PowerSeries.X : D₂) • x) = PowerSeries.X * f x)
    (a : D₂) (x : M) : f (a • x) = PowerSeries.map φ a * f x := by
  apply PowerSeries.ext
  intro n
  induction n generalizing a with
  | zero =>
    conv_lhs => rw [eq_X_mul_shift_add_const a]
    conv_rhs => rw [eq_X_mul_shift_add_const a]
    rw [add_smul, map_add, mul_smul, hf, constants φ f, map_add (PowerSeries.map φ),
      map_mul (PowerSeries.map φ), map_X, map_C, add_mul, mul_assoc, map_add, map_add,
      coeff_zero_X_mul, coeff_zero_X_mul]
  | succ n ih =>
    conv_lhs => rw [eq_X_mul_shift_add_const a]
    conv_rhs => rw [eq_X_mul_shift_add_const a]
    rw [add_smul, map_add, mul_smul, hf, constants φ f, map_add (PowerSeries.map φ),
      map_mul (PowerSeries.map φ), map_X, map_C, add_mul, mul_assoc, map_add, map_add,
      coeff_succ_X_mul, coeff_succ_X_mul, ih]

end Linearity

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Extending the two coefficients
of the basis `1,z` to power series commutes with multiplication. -/
def gaussianSeries : G(D₂) ≃+* PowerSeries G(B₂) :=
  have : Nontrivial B₂ := (bettiToComplex 2).domain_nontrivial
  RingEquiv.ofBijective (seriesRoot B₂) (seriesRoot_bijective B₂)

theorem gaussianSeries_root : gaussianSeries z(D₂) = PowerSeries.C z(B₂) := by
  change seriesRoot B₂ z(D₂) = _
  rw [seriesRoot, AdjoinRoot.lift_root]

theorem gaussianSeries_scalar (a : D₂) :
    gaussianSeries (algebraMap D₂ G(D₂) a) = PowerSeries.map (algebraMap B₂ G(B₂)) a := by
  change seriesRoot B₂ (AdjoinRoot.of _ a) = _
  rw [seriesRoot, AdjoinRoot.lift_of]

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The two coefficients of a section
in the empty frame, before localization. -/
def gaussianQD : cohomologyD gaussian.hom gs 0 ≃ₗ[D₂] G(D₂) where
  __ := gaussianSections.trans gaussianSeries.symm.toAddEquiv
  map_smul' a x := by
    apply gaussianSeries.injective
    change gaussianSeries (gaussianSeries.symm (gaussianSections (a • x))) =
      gaussianSeries (a • gaussianSeries.symm (gaussianSections x))
    rw [RingEquiv.apply_symm_apply, Algebra.smul_def, map_mul, gaussianSeries_scalar,
      RingEquiv.apply_symm_apply]
    exact seriesLinear (algebraMap B₂ G(B₂)) gaussianSections.toAddMonoidHom gaussianSections_X a x

theorem gaussianQD_sections (x : cohomologyD gaussian.hom gs 0) :
    gaussianSeries (gaussianQD x) = gaussianSections x :=
  gaussianSeries.apply_symm_apply _

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Localizing the algebra of
sections in the empty frame keeps the same monic relation. -/
def gaussianLocalization : L₂ ⊗[D₂] G(D₂) ≃ₐ[L₂] G(L₂) :=
  quadBaseChange D₂ L₂

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Degree-zero completed
q-crystalline cohomology after inverting `h`. -/
def gaussianQ : QY gaussian.hom gs 0 ≃ₗ[L₂] G(L₂) :=
  (gaussianQD.baseChange D₂ L₂ _ _).trans gaussianLocalization.toLinearEquiv

theorem gaussianQ_tmul (a : L₂) (x : cohomologyD gaussian.hom gs 0) :
    gaussianQ (a ⊗ₜ[D₂] x) = gaussianLocalization (a ⊗ₜ[D₂] gaussianQD x) := by
  exact congrArg gaussianLocalization (LinearEquiv.baseChange_tmul D₂ L₂ _ _ (e := gaussianQD) a x)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The localization identifies
the constant lift of the universal root with the universal root over L. -/
theorem gaussianQ_root :
    gaussianQ (toQY gaussian.hom gs 0 (gaussianSections.symm (PowerSeries.C z(B₂)))) = z(L₂) := by
  have he : gaussianQD (gaussianSections.symm (PowerSeries.C z(B₂))) = z(D₂) := by
    apply gaussianSeries.injective
    rw [gaussianQD_sections, AddEquiv.apply_symm_apply, gaussianSeries_root]
  change gaussianQ ((1 : L₂) ⊗ₜ[D₂] gaussianSections.symm (PowerSeries.C z(B₂))) = _
  rw [gaussianQ_tmul, he]
  simp only [gaussianLocalization, quadBaseChange, AlgEquiv.trans_apply,
    AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

section Precision

local notation "J" => Ideal.span {(PowerSeries.X : PowerSeries G(B₂))}

private theorem gaussian_toQY_injective :
    Function.Injective (toQY gaussian.hom gs 0) := by
  have hr : IsSMulRegular (cohomologyD gaussian.hom gs 0) (PowerSeries.X : D₂) := by
    intro x y hxy
    apply gaussianSections.injective
    apply PowerSeries.X_mul_injective
    dsimp only at hxy ⊢
    rw [← gaussianSections_X, ← gaussianSections_X, hxy]
  intro x y hxy
  have := isLocalizedModule_toQY gaussian.hom gs 0
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists
    (Submonoid.powers (PowerSeries.X : D₂)) (toQY gaussian.hom gs 0)).mp hxy
  exact hr.pow n hn

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. In the integral lattice, the
preimage of the Laurent algebra generator agrees at every precision with
the value of any lift of the Gaussian coefficients reducing to the identity. -/
theorem gaussianQ_root_mod (x : cohomologyD gaussian.hom gs 0)
    (hx : gaussianQ (toQY gaussian.hom gs 0 x) = z(L₂))
    (n : ℕ) (u : G(B₂) →+* PowerSeries G(B₂) ⧸ J ^ (n + 1))
    (hu : ∀ a, Ideal.Quotient.factor (Ideal.pow_le_self (I := J) (Nat.succ_ne_zero n)) (u a) =
      Ideal.Quotient.mk J (PowerSeries.C a)) :
    Ideal.Quotient.mk (J ^ (n + 1)) (gaussianSections x) = u z(B₂) := by
  have he := gaussian_toQY_injective (gaussianQ.injective (hx.trans gaussianQ_root.symm))
  rw [he, AddEquiv.apply_symm_apply, gaussianLift_unique n u hu]
  rfl

end Precision

/-! ### The two isolated complex points -/

section Points

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "cmap" => Spec.map (CommRingCat.ofHom (bettiToComplex 2))
local notation "pts" => complexPoints gaussian.hom

private def pointMap (p : pts) : G(B₂) →+* ℂ :=
  (Spec.preimage (p.1 ≫ pullback.fst gaussian.hom cmap)).hom

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Evaluate the coordinate z on
the complex fibre of the Gaussian scheme. -/
@[expose] def gaussianRoot (p : pts) : ℂ :=
  (Spec.preimage (p.1 ≫ pullback.fst gaussian.hom cmap)).hom z(B₂)

private theorem sameBase (f g : B₂ →+* ℂ) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (((2 : ℕ+) : ℕ) : ℤ)) (RingHom.ext_int _ _)

theorem gaussianRoot_injective : Function.Injective gaussianRoot := by
  intro p q hpq
  have he : pointMap p = pointMap q := AdjoinRoot.ringHom_ext (sameBase _ _) hpq
  apply Subtype.ext
  apply pullback.hom_ext
  · have hs : Spec.preimage (p.1 ≫ pullback.fst gaussian.hom cmap) =
        Spec.preimage (q.1 ≫ pullback.fst gaussian.hom cmap) := CommRingCat.hom_ext he
    exact (Spec.map_preimage _).symm.trans ((congrArg Spec.map hs).trans (Spec.map_preimage _))
  · exact p.2.trans q.2.symm

private def rootPoint (r : ℂ) (hr : r ^ 2 + 1 = 0) : pts :=
  let f : G(B₂) →+* ℂ := AdjoinRoot.lift (bettiToComplex 2) r (by
    rwa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one])
  let u : pt ⟶ gaussian.left := Spec.map (CommRingCat.ofHom f)
  have hu : u ≫ gaussian.hom = 𝟙 pt ≫ cmap := by
    rw [Category.id_comp]
    change Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom (algebraMap B₂ G(B₂))) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (sameBase _ _))
  ⟨pullback.lift u (𝟙 pt) hu, pullback.lift_snd _ _ _⟩

private theorem rootPoint_eval (r : ℂ) (hr : r ^ 2 + 1 = 0) :
    gaussianRoot (rootPoint r hr) = r := by
  simp only [gaussianRoot, rootPoint]
  erw [pullback.lift_fst, Spec.preimage_map, CommRingCat.hom_ofHom, AdjoinRoot.lift_root]

private def pointAt (i : Fin 2) : pts :=
  if i = 0 then rootPoint Complex.I (by rw [Complex.I_sq, neg_add_cancel])
  else rootPoint (-Complex.I) (by rw [neg_sq, Complex.I_sq, neg_add_cancel])

private theorem evalAt (i : Fin 2) :
    gaussianRoot (pointAt i) = if i = 0 then Complex.I else -Complex.I := by
  unfold pointAt
  split <;> apply rootPoint_eval

private theorem pointAt_bijective : Function.Bijective pointAt := by
  constructor
  · intro i j hij
    have he := congrArg (fun x => (gaussianRoot x).im) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [evalAt] at he
  · intro p
    have he : gaussianRoot p ^ 2 + 1 = 0 := by
      simpa only [map_add, map_pow, map_one, map_zero] using! congrArg (pointMap p) (rootSq B₂)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        ((eq_neg_of_add_eq_zero_left he).trans Complex.I_sq.symm) with h | h
    · exact ⟨0, gaussianRoot_injective (by rw [evalAt, ite_eq_left rfl, h])⟩
    · exact ⟨1, gaussianRoot_injective (by rw [evalAt, ite_eq_right (by decide), h])⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The two points, ordered as i, −i. -/
def gaussianPoints : Fin 2 ≃ pts := Equiv.ofBijective pointAt pointAt_bijective

theorem gaussianPoints_eval (i : Fin 2) :
    gaussianRoot (gaussianPoints i) = if i = 0 then Complex.I else -Complex.I := evalAt i

private theorem evalContinuous {Z : Scheme.{0}} {T : CommRingCat.{0}} (f : Z ⟶ pt)
    (u : Z ⟶ Spec T) (a : T) :
    @Continuous _ _ (complexPointTopology f) _
      (fun p : ComplexPointSet f => (Spec.preimage (p.1 ≫ u)).hom a) := by
  simp only [continuous_iSup_dom]
  intro A α j hj hj'
  apply continuous_coinduced_dom.mpr
  let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
  let b := (Spec.preimage (j ≫ u)).hom a
  have hc : Continuous fun p => affineComplexEval α p b :=
    (continuous_apply b).comp (continuous_induced_dom (f := affineComplexEval α))
  change Continuous (fun x : ComplexPointSet (Spec.map α) =>
    (Spec.preimage ((x.1 ≫ j) ≫ u)).hom a)
  have he (x : ComplexPointSet (Spec.map α)) :
      (Spec.preimage ((x.1 ≫ j) ≫ u)).hom a = affineComplexEval α x b := by
    rw [Category.assoc, Spec.preimage_comp]
    rfl
  exact (funext he).symm ▸ hc

theorem gaussianRoot_continuous : Continuous gaussianRoot :=
  evalContinuous (pullback.snd gaussian.hom cmap) (pullback.fst gaussian.hom cmap) z(B₂)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Both points are isolated
in the classical chart topology. -/
theorem gaussian_discrete : DiscreteTopology pts := by
  have : Finite pts := Finite.of_equiv _ gaussianPoints
  have : T1Space pts := t1Space_of_injective_of_continuous
    gaussianRoot_injective gaussianRoot_continuous
  infer_instance

end Points

/-! ### Singular cohomology by evaluation on vertices -/

section Singular
open AlgebraicTopology Opposite
open scoped Simplicial

local notation "chains(" T ")" =>
  Functor.obj (Functor.obj (singularChainComplexFunctor (ModuleCat ℤ)) (ModuleCat.of ℤ ℤ)) T

private theorem singular_d (T : TopCat.{0}) [TotallyDisconnectedSpace T] :
    (singularCochainComplexInt T).d 0 1 = 0 := by
  let e := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat ℤ)
    (ModuleCat.of ℤ ℤ) T
  have hd : (chains(T)).d 1 0 = 0 := by
    apply (cancel_mono (e.hom.f 0)).mp
    rw [← e.hom.comm, zero_comp]
    simp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  simp only [singularCochainComplexInt]
  change LinearMap.comp (f : (chains(T)).X 0 →ₗ[ℤ] ℤ) ((chains(T)).d 1 0).hom = 0
  rw [hd]
  exact LinearMap.comp_zero _

local notation "vertices(" T ")" => Functor.obj (TopCat.toSSet.obj T) (op ⦋0⦌)

private def vertexValues (T : TopCat.{0}) :
    ((chains(T)).X 0 →ₗ[ℤ] ℤ) ≃ₗ[ℤ] (vertices(T) → ℤ) := by
  let v (σ : vertices(T)) : (chains(T)).X 0 :=
    (Sigma.ι (fun _ : vertices(T) => ModuleCat.of ℤ ℤ) σ).hom (1 : ℤ)
  let ev : ((chains(T)).X 0 →ₗ[ℤ] ℤ) →ₗ[ℤ] (vertices(T) → ℤ) :=
    { toFun := fun f σ => f (v σ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro φ ψ h
    have he : ModuleCat.ofHom φ = ModuleCat.ofHom ψ := by
      refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj T) (R := ModuleCat.of ℤ ℤ)
        fun σ => ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact congrFun h σ
    exact congrArg ModuleCat.Hom.hom he
  · intro g
    let f : (∐ fun _ : vertices(T) => ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ ℤ :=
      Sigma.desc fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (g σ))
    refine ⟨f.hom, funext fun σ => ?_⟩
    have he : Sigma.ι (fun _ : vertices(T) => ModuleCat.of ℤ ℤ) σ ≫ f =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (g σ)) := Sigma.ι_comp_desc _ _
    exact (congrArg (fun u => u.hom (1 : ℤ)) he).trans
      ((LinearMap.toSpanSingleton_apply ℤ ℤ (g σ) 1).trans (one_smul _ _))

private def singularValues (T : TopCat.{0}) [TotallyDisconnectedSpace T] :
    singularCohomologyInt T 0 ≃ₗ[ℤ] (T → ℤ) :=
  let i := ((TopCat.toSSetIsoConst T).app (op ⦋0⦌)).toEquiv
  (zeroCochains (singularCochainComplexInt T) (singular_d T)).toLinearEquiv.trans
    ((vertexValues T).trans (LinearEquiv.funCongrLeft ℤ ℤ i.symm))

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Evaluate an integral singular
class on the constant zero-simplex at each complex point. -/
def gaussianValues : bettiCoh gaussian.hom 0 ≃ₗ[ℤ] (complexPoints gaussian.hom → ℤ) :=
  have := gaussian_discrete
  singularValues (complexPoints gaussian.hom)

local notation "Tg" => complexPoints gaussian.hom

/-- The generator of the singular chains associated to a complex point. -/
@[expose] def gaussianVertex (p : Tg) :
    (chains(Tg)).X 0 :=
  let σ := (TopCat.toSSetObjEquiv Tg (op ⦋0⦌)).symm (ContinuousMap.const _ p)
  (Sigma.ι (fun _ : (TopCat.toSSet.obj Tg).obj (op ⦋0⦌) => ModuleCat.of ℤ ℤ) σ).hom (1 : ℤ)

/-- Evaluation on a class agrees with evaluation of its representative
on the vertex, before scalar extension. -/
theorem gaussianValues_cycle (c : (singularCochainComplexInt Tg).cycles 0) (p : Tg) :
    gaussianValues (((singularCochainComplexInt Tg).homologyπ 0).hom c) p =
      (show (chains(Tg)).X 0 →ₗ[ℤ] ℤ from
        ((singularCochainComplexInt Tg).iCycles 0).hom c) (gaussianVertex p) := by
  let K := singularCochainComplexInt Tg
  let e := asIso (K.homologyπ 0)
  have he : e.inv.hom ((K.homologyπ 0).hom c) = c :=
    congrArg (fun f => f.hom c) e.hom_inv_id
  change (show (chains(Tg)).X 0 →ₗ[ℤ] ℤ from
    (K.iCycles 0).hom (e.inv.hom ((K.homologyπ 0).hom c))) (gaussianVertex p) = _
  rw [he]

end Singular

section Components

-- Match the integer scalar action used by the singular complex and by VY.
attribute [local instance high] Ring.toIntAlgebra

local notation "pts" => complexPoints gaussian.hom

private def evalPair {T : Type} (R : Type) [CommRing R] (e : Fin 2 ≃ T) :
    (T → R) ≃ₐ[R] R × R :=
  AlgEquiv.ofLinearEquiv
    ((LinearEquiv.funCongrLeft R R e).trans
      (LinearEquiv.piFinTwo R (fun _ => R))) (fun _ _ => rfl)

private def pointExtension {T : Type} (R : Type) [CommRing R] (e : Fin 2 ≃ T) :
    R ⊗[ℤ] (T → ℤ) ≃ₐ[R] R × R := by
  classical
  letI := Fintype.ofEquiv _ e
  exact (Algebra.TensorProduct.piScalarRight ℤ R R T).trans (evalPair R e)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Scalar extension of the ring
of integral functions on the two points, evaluated at i and −i. -/
def gaussianComponents : L₂ ⊗[ℤ] (pts → ℤ) ≃ₐ[L₂] L₂ × L₂ :=
  pointExtension L₂ gaussianPoints

theorem gaussianComponents_tmul (a : L₂) (f : pts → ℤ) :
    gaussianComponents (a ⊗ₜ[ℤ] f) =
      (f (gaussianPoints 0) • a, f (gaussianPoints 1) • a) := by rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The Betti module in degree
zero, with the first factor corresponding to i and the second to −i. -/
def gaussianV : VY gaussian.hom 0 ≃ₗ[L₂] L₂ × L₂ :=
  (gaussianValues.baseChange ℤ L₂ _ _).trans gaussianComponents.toLinearEquiv

theorem gaussianV_tmul (a : L₂) (x : bettiCoh gaussian.hom 0) :
    gaussianV (a ⊗ₜ[ℤ] x) =
      (gaussianValues x (gaussianPoints 0) • a, gaussianValues x (gaussianPoints 1) • a) :=
  gaussianComponents_tmul a (gaussianValues x)

end Components

/-! Both source modules are defined by scalar extension. We use their degree-zero
representatives to give the two operations explicitly. The formulas on pure tensors
specify these operations independently of the final algebra identifications. -/

section Products

variable {R T M A : Type} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

private def productOn (T : Type) [CommRing T] [Algebra R T] (e : M ≃ₗ[R] A)
    (x y : T ⊗[R] M) : T ⊗[R] M :=
  let b := e.baseChange R T _ _
  b.symm (b x * b y)

private theorem productOn_tmul (e : M ≃ₗ[R] A) (a b : T) (x y : M) :
    productOn T e (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) =
      (a * b) ⊗ₜ[R] e.symm (e x * e y) := by
  simp only [productOn, LinearEquiv.baseChange_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, LinearEquiv.baseChange_symm_tmul]

private theorem productOn_map {P : Type} [CommRing P] [Algebra T P]
    (e : M ≃ₗ[R] A) (u : T ⊗[R] A ≃ₐ[T] P) (x y : T ⊗[R] M) :
    let f := (e.baseChange R T _ _).trans u.toLinearEquiv
    f (productOn T e x y) = f x * f y := by
  let b := e.baseChange R T _ _
  change u (b (b.symm (b x * b y))) = u (b x) * u (b y)
  rw [LinearEquiv.apply_symm_apply, map_mul]

end Products

section CrystallineProduct

/-- The constant section 1, localized. -/
@[expose] def gaussianQOne : QY gaussian.hom gs 0 :=
  (1 : L₂) ⊗ₜ[D₂] gaussianSections.symm 1

/-- The scalar extension of the product on empty-frame sections. -/
def gaussianQMul (x y : QY gaussian.hom gs 0) : QY gaussian.hom gs 0 :=
  productOn L₂ gaussianQD x y

/-- On pure tensors multiply Laurent scalars and multiply the two power series. -/
theorem gaussianQMul_tmul (a b : L₂) (x y : cohomologyD gaussian.hom gs 0) :
    gaussianQMul (a ⊗ₜ[D₂] x) (b ⊗ₜ[D₂] y) =
      (a * b) ⊗ₜ[D₂] gaussianSections.symm (gaussianSections x * gaussianSections y) := by
  have he : gaussianQD.symm (gaussianQD x * gaussianQD y) =
      gaussianSections.symm (gaussianSections x * gaussianSections y) := by
    apply gaussianSections.injective
    rw [AddEquiv.apply_symm_apply, ← gaussianQD_sections, LinearEquiv.apply_symm_apply,
      map_mul, gaussianQD_sections, gaussianQD_sections]
  exact (productOn_tmul gaussianQD a b x y).trans (congrArg (fun t => (a * b) ⊗ₜ[D₂] t) he)

theorem gaussianQ_one : gaussianQ gaussianQOne = 1 := by
  have he : gaussianQD (gaussianSections.symm 1) = 1 := by
    apply gaussianSeries.injective
    rw [gaussianQD_sections, AddEquiv.apply_symm_apply, map_one]
  rw [gaussianQOne, gaussianQ_tmul, he]
  exact map_one gaussianLocalization

theorem gaussianQ_mul (x y : QY gaussian.hom gs 0) :
    gaussianQ (gaussianQMul x y) = gaussianQ x * gaussianQ y :=
  productOn_map gaussianQD gaussianLocalization x y

end CrystallineProduct

section BettiProduct
attribute [local instance high] Ring.toIntAlgebra

/-- The class of the constant function 1, extended to Laurent series. -/
@[expose] def gaussianVOne : VY gaussian.hom 0 := (1 : L₂) ⊗ₜ[ℤ] gaussianValues.symm 1

/-- The scalar extension of the pointwise product of integral zero-cocycles. -/
def gaussianVMul (x y : VY gaussian.hom 0) : VY gaussian.hom 0 :=
  productOn L₂ gaussianValues x y

/-- On pure tensors multiply Laurent scalars and multiply the values at each point. -/
theorem gaussianVMul_tmul (a b : L₂) (x y : bettiCoh gaussian.hom 0) :
    gaussianVMul (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] y) =
      (a * b) ⊗ₜ[ℤ] gaussianValues.symm (fun p => gaussianValues x p * gaussianValues y p) :=
  productOn_tmul gaussianValues a b x y

theorem gaussianV_one : gaussianV gaussianVOne = 1 := by
  rw [gaussianVOne, gaussianV_tmul, LinearEquiv.apply_symm_apply]
  simp only [Pi.one_apply, one_smul]
  rfl

theorem gaussianV_mul (x y : VY gaussian.hom 0) :
    gaussianV (gaussianVMul x y) = gaussianV x * gaussianV y :=
  productOn_map gaussianValues gaussianComponents x y

end BettiProduct

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. No linear equivalence over L
can carry the degree-zero multiplication on sections to pointwise multiplication
on the two complex components. -/
theorem gaussian_no_multiplicative_equiv
    (f : QY gaussian.hom gs 0 ≃ₗ[L₂] VY gaussian.hom 0) :
    ¬ ∀ x y, f (gaussianQMul x y) = gaussianVMul (f x) (f y) := by
  intro hf
  let u := gaussianQ.symm.trans (f.trans gaussianV)
  have hu : ∀ x y, u (x * y) = u x * u y := by
    intro x y
    obtain ⟨x, rfl⟩ := gaussianQ.surjective x
    obtain ⟨y, rfl⟩ := gaussianQ.surjective y
    rw [← gaussianQ_mul]
    simp only [u, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hf, gaussianV_mul]
  exact split_obstruction.1 ⟨AlgEquiv.ofLinearEquiv u hu⟩

end Masullo.Complete.BettiLattices
