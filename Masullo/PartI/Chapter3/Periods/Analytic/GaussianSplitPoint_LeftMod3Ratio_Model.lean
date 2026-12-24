module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightClosure
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Gaussian
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftPointWitt
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_ProperModel
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Model_Imports

/-!
# Gaussian integral model and the degree-0 affine q-site classes

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BS Theorem 17.2 (`PrismaticAOmegaComp`).

* `gaussianModelIso`: the integral model `pullback gaussian.hom (base d)` of the Gaussian scheme
  `Spec ℤ[1/2][i]` is isomorphic over `Spec 𝒪[ℂ₃]` to the affine model
  `Spec (𝒪[ℂ₃] ⊗[ℤ] ℤ[1/2][i])`. Both are pullbacks over `Spec ℤ` (`integralSquare` and
  `affineIntegralPullback`). Hence the affine model map is proper.
* `qSiteMorph`, `smoothAffineClassOfData`, `affineFormalClassOfData`, `affineFormalClass`: the
  degree-0 class of `x : ℤ[1/2][i]` on the q-crystalline site (through `qTestLift`), transported by
  BS Theorem 17.2 data to the formal cohomology of the Gaussian model.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec IsProper)
open TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite Masullo.Foundations.ChartSite
open Masullo.ADI.Scholze
open ProEtale AnalyticSite Analytification AOmega AOmega.InvertMu AOmega.ConstantsArrow
open AOmega.ConstantsAssembly AOmega.GaussianSplit AOmega.IntegralQPeriod AOmega.PeriodCech
open AOmega.FixedCech AOmega.GlobalComparison
open EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued TensorProduct Simplicial ChangeOfRings

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "GaussA" => G(B₂)
local notation "O₃" => 𝒪[ℂ_[3]]
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)

local instance leftMod3RatioPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-! ## Section 1: Canonical isomorphism of integral Gaussian models -/

section GaussianModelIso

variable (d : PeriodData 2 three)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. Canonical scheme isomorphism between the pullback
integral model of `gaussian.hom` and the affine integral model `Spec (𝒪[ℂ₃] ⊗[ℤ] ℤ[1/2][i])`
(the scheme of `QIntegralModel.ofAffine`). Both are pullbacks of `Spec ℤ[1/2][i]` and
`Spec 𝒪[ℂ₃]` over `Spec ℤ`. -/
def gaussianModelIso :
    Limits.pullback gaussian.hom (base d) ≅ (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).Z :=
  (integralSquare d gaussian.hom).isoIsPullback _ _ (affineIntegralPullback (cyclo d) Gaussian.algebra)

/-- `gaussianModelIso d` commutes with the structure projections to `Spec 𝒪[ℂ₃]`. -/
theorem gaussianModelIso_over :
    (gaussianModelIso d).hom ≫ (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a =
      structureMap d gaussian.hom :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The affine integral model of the Gaussian algebra over `𝒪[ℂ₃]` is proper. -/
theorem frameModelMap_gaussian_isProper :
    IsProper (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a := by
  have : IsProper (structureMap d gaussian.hom) := properStructure d gaussian.hom gp
  rw [← ((gaussianModelIso d).inv_comp_eq).mpr (gaussianModelIso_over d).symm]
  exact MorphismProperty.RespectsIso.precomp @IsProper _ _ this

/-- `gaussianModelIso d` commutes with the projections to the Gaussian scheme (additive,
task 2502). -/
theorem gaussianModelIso_hom_fst :
    (gaussianModelIso d).hom ≫ (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).π =
      Limits.pullback.fst gaussian.hom (base d) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

end GaussianModelIso

section SquareHelpers

private theorem sqComp {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ X} {g : Y ⟶ Y} {h : Z ⟶ Z}
    {e₁ : X ⟶ Y} {e₂ : Y ⟶ Z} (h₁ : f ≫ e₁ = e₁ ≫ g) (h₂ : g ≫ e₂ = e₂ ≫ h) :
    f ≫ e₁ ≫ e₂ = (e₁ ≫ e₂) ≫ h := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

private theorem sqInv {C : Type*} [Category C] {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y} (e : X ≅ Y)
    (h : f ≫ e.hom = e.hom ≫ g) : e.inv ≫ f = g ≫ e.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem sqMap {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y : C}
    {f : X ⟶ X} {g : Y ⟶ Y} {e : X ⟶ Y} (h : f ≫ e = e ≫ g) :
    F.map f ≫ F.map e = F.map e ≫ F.map g := by
  rw [← F.map_comp, h, F.map_comp]

end SquareHelpers

section ExtendSingleHelper

private theorem leftMod3ExtendSingle_natural {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {X Y : C} (φ : X ⟶ Y) :
    HomologicalComplex.extendMap ((CochainComplex.single₀ C).map φ) ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Y 0 0 rfl).hom =
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).hom ≫
        (CochainComplex.singleFunctor C 0).map φ := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst hn
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f _ _ (i := 0) (i' := 0) rfl,
      HomologicalComplex.extendSingleIso_hom_f, HomologicalComplex.extendSingleIso_hom_f]
    rw [show (CochainComplex.singleFunctor C 0).map φ =
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map φ from rfl]
    simp [HomologicalComplex.single_map_f_self]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_tgt _ _

end ExtendSingleHelper

/-! ## Section 2: Canonical degree-0 affine formal cohomology classes -/

section QSiteGeneric

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

/-- Cone over any cosimplicial family `K` of pointed q-PD tests of `Gaussian.algebra` given by
`qTestLift` of `x : ℤ[1/2][i]`: the vertex is the period ring itself, and level `n` sends `1` to
the value `qTestLift (K n) x`. -/
@[expose] def qTestLiftConeOf (hl : l.val = 3) (K : SimplexCategory ⥤
      Functor.Elements ((qPoints (QBase.period c)).obj (op Gaussian.algebra)))
    (x : GaussA) : Cone (levelModules (coefficients K)) where
  pt := ModuleCat.of (QBase.period c).ring (QBase.period c).ring
  π :=
    { app := fun n => ModuleCat.ofHom
        (LinearMap.toSpanSingleton (QBase.period c).ring ((levelModules (coefficients K)).obj n)
          (qTestLift c hl (K.obj n) x))
      naturality := fun {m n} f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have hn := RingHom.congr_fun (qTestLift_natural c hl (K.map f)) x
        rw [RingHom.comp_apply] at hn
        erw [Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one, LinearMap.toSpanSingleton_apply_one]
        exact hn.symm }

/-- The legs of `qTestLiftConeOf`: level `n` sends `r` to `r • qTestLift (K n) x`. -/
theorem qTestLiftConeOf_π_app (hl : l.val = 3) (K : SimplexCategory ⥤
      Functor.Elements ((qPoints (QBase.period c)).obj (op Gaussian.algebra)))
    (x : GaussA) (n : SimplexCategory) :
    (qTestLiftConeOf c hl K x).π.app n = ModuleCat.ofHom
        (LinearMap.toSpanSingleton (QBase.period c).ring ((levelModules (coefficients K)).obj n)
          (qTestLift c hl (K.obj n) x)) := by
  rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 16.16. The degree-0 morphism from the unit
complex to the q-crystalline sections of `Gaussian.algebra` given by `x : ℤ[1/2][i]`: the
augmentation of the small Čech nerve by `qTestLiftConeOf`, followed by the inverse of the
small-envelope comparison. -/
@[expose] def qSiteMorph (hl : l.val = 3) [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)]
    [IsIso (smallRes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame))] (x : GaussA) :
    (NormalizedLimit.liftComplex (QBase.period c).ring).obj
        ((CochainComplex.single₀ (ModuleCat.{0} (QBase.period c).ring)).obj
          (ModuleCat.of (QBase.period c).ring (QBase.period c).ring)) ⟶
      (qSections (QBase.period c)).obj Gaussian.algebra :=
  nerveAugmentation (smallNerve (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame))
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra
        (framePolynomial (QBase.period c) Gaussian.frame)) x) ≫
    (asIso (smallRes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame))).inv

end QSiteGeneric


section AffineFormalClass

variable (d : PeriodData 2 three) [PeriodPair (cyclo d)]

local instance leftMod3W : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "H₀(" R ")" => DerivedCategory.homologyFunctor (ModuleCat R) 0
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame

/-- The degree-0 unit complex over `d.W` in `DerivedCategory (ModuleCat.{1} d.W)` used as
source of cone augmentations into `qSections`. -/
@[expose] def qSiteSource : DerivedCategory (ModuleCat.{1} d.W) :=
  (NormalizedLimit.liftComplex d.W).obj
    ((CochainComplex.single₀ (ModuleCat.{0} d.W)).obj (ModuleCat.of d.W d.W))

/-- Canonical isomorphism identifying `H⁰` of the localized unit source complex with
`T₃ ⊗[d.W] ULift d.W`. -/
private def qSiteUnitIso :
    (H₀(T₃)).obj ((invertMuLarge d).obj (qSiteSource d)) ≅
      (ModuleCat.extendScalars.{0, 0, 1} (algebraMap d.W T₃)).obj
        ((ModuleCat.uliftFunctor.{1, 0} d.W).obj (ModuleCat.of d.W d.W)) := by
  let U := ModuleCat.uliftFunctor.{1, 0} d.W
  let E := ModuleCat.extendScalars.{0, 0, 1} (algebraMap d.W T₃)
  let K₀ := (CochainComplex.single₀ (ModuleCat.{0} d.W)).obj (ModuleCat.of d.W d.W)
  let iso1 : (invertMuLarge d).obj (qSiteSource d) ≅
      DerivedCategory.Q.obj
        ((E.mapHomologicalComplex (.up ℤ)).obj
          ((U.mapHomologicalComplex (.up ℤ)).obj (K₀.extend ComplexShape.embeddingUpNat))) :=
    (invertMuLarge d).mapIso (U.mapDerivedCategoryFactors.app (K₀.extend ComplexShape.embeddingUpNat))
      ≪≫ (invertMuLargeFactors d).app ((U.mapHomologicalComplex (.up ℤ)).obj
        (K₀.extend ComplexShape.embeddingUpNat))
  let iso2 : (E.mapHomologicalComplex (.up ℤ)).obj
        ((U.mapHomologicalComplex (.up ℤ)).obj (K₀.extend ComplexShape.embeddingUpNat)) ≅
      (CochainComplex.singleFunctor (ModuleCat.{1} T₃) 0).obj
        (E.obj (U.obj (ModuleCat.of d.W d.W))) :=
    (E.mapHomologicalComplex (.up ℤ)).mapIso
        ((U.mapHomologicalComplex (.up ℤ)).mapIso
          (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
            (ModuleCat.of d.W d.W) 0 0 rfl) ≪≫
          (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app
            (ModuleCat.of d.W d.W)) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).app
        (U.obj (ModuleCat.of d.W d.W))
  exact (H₀(T₃)).mapIso (iso1 ≪≫ DerivedCategory.Q.mapIso iso2) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} T₃) 0).app _ ≪≫
    (HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{1} T₃) (.up ℤ) 0).app
      (E.obj (U.obj (ModuleCat.of d.W d.W)))

/-- Canonical unit generator of `H⁰((invertMuLarge d).obj (qSiteSource d))`. -/
def qSiteUnitGen : (H₀(T₃)).obj ((invertMuLarge d).obj (qSiteSource d)) :=
  (qSiteUnitIso d).inv.hom ((1 : T₃) ⊗ₜ[d.W, algebraMap d.W T₃]
    (ULift.up (1 : d.W) : (ModuleCat.uliftFunctor.{1, 0} d.W).obj (ModuleCat.of d.W d.W)))

/-- Multiplication by `w : d.W` on `ModuleCat.of d.W d.W` acts on `qSiteUnitGen d` by
`algebraMap d.W T₃ w`. -/
theorem qSiteUnitGen_smul (w : d.W) :
    let m : ModuleCat.of d.W d.W ⟶ ModuleCat.of d.W d.W := w • 𝟙 _
    ((H₀(T₃)).map ((invertMuLarge d).map
      ((NormalizedLimit.liftComplex d.W).map ((CochainComplex.single₀ _).map m)))).hom
      (qSiteUnitGen d) = (algebraMap d.W T₃ w) • qSiteUnitGen d := by
  intro m
  let U := ModuleCat.uliftFunctor.{1, 0} d.W
  let E := ModuleCat.extendScalars.{0, 0, 1} (algebraMap d.W T₃)
  let K₀ := (CochainComplex.single₀ (ModuleCat.{0} d.W)).obj (ModuleCat.of d.W d.W)
  let extM := HomologicalComplex.extendMap ((CochainComplex.single₀ _).map m)
    ComplexShape.embeddingUpNat
  let ext := HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
    (ModuleCat.of d.W d.W) 0 0 rfl
  let sU := HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0
  let sE := HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0
  have h1 : (NormalizedLimit.liftComplex d.W).map ((CochainComplex.single₀ _).map m) ≫
      U.mapDerivedCategoryFactors.hom.app (K₀.extend ComplexShape.embeddingUpNat) =
    U.mapDerivedCategoryFactors.hom.app (K₀.extend ComplexShape.embeddingUpNat) ≫
      DerivedCategory.Q.map ((U.mapHomologicalComplex (.up ℤ)).map extM) :=
    U.mapDerivedCategoryFactors.hom.naturality extM
  have h2 := (invertMuLargeFactors d).hom.naturality ((U.mapHomologicalComplex (.up ℤ)).map extM)
  have h3 : extM ≫ ext.hom = ext.hom ≫ (CochainComplex.singleFunctor _ 0).map m :=
    leftMod3ExtendSingle_natural m
  have h4 := sqComp (sqMap (U.mapHomologicalComplex (.up ℤ)) h3) (sU.hom.naturality m)
  have h5 := sqComp (sqMap (E.mapHomologicalComplex (.up ℤ)) h4) (sE.hom.naturality (U.map m))
  have hD := sqComp (sqComp (sqMap (invertMuLarge d) h1) h2) (sqMap DerivedCategory.Q h5)
  have hH := sqComp (sqComp (sqMap (H₀(T₃)) hD)
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} T₃) 0).hom.naturality
        ((CochainComplex.singleFunctor _ 0).map (E.map (U.map m)))))
    ((HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{1} T₃) (.up ℤ) 0).hom.naturality
      (E.map (U.map m)))
  have hnat : (H₀(T₃)).map ((invertMuLarge d).map
        ((NormalizedLimit.liftComplex d.W).map ((CochainComplex.single₀ _).map m))) ≫
      (qSiteUnitIso d).hom =
      (qSiteUnitIso d).hom ≫ E.map (U.map m) := hH
  have hnat_inv : (qSiteUnitIso d).inv ≫
      (H₀(T₃)).map ((invertMuLarge d).map
        ((NormalizedLimit.liftComplex d.W).map ((CochainComplex.single₀ _).map m))) =
      E.map (U.map m) ≫ (qSiteUnitIso d).inv :=
    sqInv _ hnat
  let g : E.obj (U.obj (ModuleCat.of d.W d.W)) :=
    (1 : T₃) ⊗ₜ[d.W, algebraMap d.W T₃] (ULift.up (1 : d.W) : U.obj (ModuleCat.of d.W d.W))
  have hpt := ConcreteCategory.congr_hom hnat_inv g
  change ((H₀(T₃)).map ((invertMuLarge d).map
      ((NormalizedLimit.liftComplex d.W).map ((CochainComplex.single₀ _).map m)))).hom
      ((qSiteUnitIso d).inv.hom g) =
    (algebraMap d.W T₃ w) • (qSiteUnitIso d).inv.hom g
  refine (hpt.trans ?_)
  have hEU : (E.map (U.map m)).hom g = (algebraMap d.W T₃ w) • g :=
    (ModuleCat.ExtendRestrictScalarsAdj.Unit.map (algebraMap d.W T₃)
      (X := U.obj (ModuleCat.of d.W d.W))).hom.map_smul w (ULift.up (1 : d.W))
  change (qSiteUnitIso d).inv.hom ((E.map (U.map m)).hom g) = _
  rw [hEU, map_smul]

/-- Degree-0 formal cohomology class on `smoothModel (cyclo d) Gaussian.algebra` induced by
`x : GaussA` and comparison data `a`. -/
def smoothAffineClassOfData [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d)) (x : GaussA) :
    @modelTarget _ _ _ d _ _ (smoothModel (cyclo d) Gaussian.algebra)
      (frameModelMap_gaussian_isProper d) 0 :=
  ((H₀(T₃)).map ((invertMuLarge d).map (qSiteMorph (cyclo d) rfl x ≫ (a.iso Gaussian.algebra).hom))).hom
    (qSiteUnitGen d)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2. Degree-0 formal cohomology class on
the Gaussian integral model `model d gaussian.hom gs` induced by `x : ℤ[1/2][i]` and
prismatic-AΩ comparison data `a`. -/
def affineFormalClassOfData [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d)) (x : GaussA) :
    formalH d gaussian.hom gs gp 0 :=
  have := properStructure d gaussian.hom gp
  have := smoothStructure d gaussian.hom gs
  haveI : IsProper (Analytification.sp (algebraMap _ _)) := frameModelMap_gaussian_isProper d
  (targetMap d (model d gaussian.hom gs) (smoothModel (cyclo d) Gaussian.algebra)
    (gaussianModelIso d).hom (gaussianModelIso_over d) 0).hom
    (smoothAffineClassOfData d a x)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2. Canonical degree-0 formal cohomology
class on the Gaussian integral model induced by `x : ℤ[1/2][i]`, instantiated with
`bs_16_10_smallEnvelopes`, `bs_16_16`, and `bs_17_2_prismatic_aomega_comparison`. -/
def affineFormalClass (x : GaussA) : formalH d gaussian.hom gs gp 0 :=
  letI := chosenSmallEnvelopes (cyclo d) P₀
  letI := bs_16_16 (.period (cyclo d)) (period_V_regular_and_complete (cyclo d)).1
    (period_V_regular_and_complete (cyclo d)).2 Gaussian.algebra P₀
  affineFormalClassOfData d (bs_17_2_prismatic_aomega_comparison (cyclo d)).some x

/-- Defining formula of `smoothAffineClassOfData` (additive, task 2502). -/
theorem smoothAffineClassOfData_def [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d)) (x : GaussA) :
    smoothAffineClassOfData d a x =
      ((H₀(T₃)).map ((invertMuLarge d).map
        (qSiteMorph (cyclo d) rfl x ≫ (a.iso Gaussian.algebra).hom))).hom (qSiteUnitGen d) := by
  rfl

/-- Defining formula of `affineFormalClassOfData` (additive, task 2502). -/
theorem affineFormalClassOfData_def [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d)) (x : GaussA) :
    have := properStructure d gaussian.hom gp
    have := smoothStructure d gaussian.hom gs
    haveI : IsProper (Analytification.sp (algebraMap _ _)) := frameModelMap_gaussian_isProper d
    affineFormalClassOfData d a x =
      (targetMap d (model d gaussian.hom gs) (smoothModel (cyclo d) Gaussian.algebra)
        (gaussianModelIso d).hom (gaussianModelIso_over d) 0).hom
        (smoothAffineClassOfData d a x) := by
  rfl

/-- Evaluation of the localized single-complex generator before changing
the model for the single complex. -/
theorem qSiteUnitGen_eq :
    let e :
        (H₀(T₃)).obj ((invertMuLarge d).obj (qSiteSource d)) ≅
          (ModuleCat.extendScalars.{0, 0, 1} (algebraMap d.W T₃)).obj
            ((ModuleCat.uliftFunctor.{1, 0} d.W).obj (ModuleCat.of d.W d.W)) := by
      let U := ModuleCat.uliftFunctor.{1, 0} d.W
      let E := ModuleCat.extendScalars.{0, 0, 1} (algebraMap d.W T₃)
      let K₀ := (CochainComplex.single₀ (ModuleCat.{0} d.W)).obj (ModuleCat.of d.W d.W)
      let iso1 : (invertMuLarge d).obj (qSiteSource d) ≅
          DerivedCategory.Q.obj
            ((E.mapHomologicalComplex (.up ℤ)).obj
              ((U.mapHomologicalComplex (.up ℤ)).obj (K₀.extend ComplexShape.embeddingUpNat))) :=
        (invertMuLarge d).mapIso (U.mapDerivedCategoryFactors.app (K₀.extend ComplexShape.embeddingUpNat))
          ≪≫ (invertMuLargeFactors d).app ((U.mapHomologicalComplex (.up ℤ)).obj
            (K₀.extend ComplexShape.embeddingUpNat))
      let iso2 : (E.mapHomologicalComplex (.up ℤ)).obj
            ((U.mapHomologicalComplex (.up ℤ)).obj (K₀.extend ComplexShape.embeddingUpNat)) ≅
          (CochainComplex.singleFunctor (ModuleCat.{1} T₃) 0).obj
            (E.obj (U.obj (ModuleCat.of d.W d.W))) :=
        (E.mapHomologicalComplex (.up ℤ)).mapIso
            ((U.mapHomologicalComplex (.up ℤ)).mapIso
              (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
                (ModuleCat.of d.W d.W) 0 0 rfl) ≪≫
              (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app
                (ModuleCat.of d.W d.W)) ≪≫
          (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).app
            (U.obj (ModuleCat.of d.W d.W))
      exact (H₀(T₃)).mapIso (iso1 ≪≫ DerivedCategory.Q.mapIso iso2) ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} T₃) 0).app _ ≪≫
        (HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{1} T₃) (.up ℤ) 0).app
          (E.obj (U.obj (ModuleCat.of d.W d.W)))
    qSiteUnitGen d = e.inv.hom ((1 : T₃) ⊗ₜ[d.W, algebraMap d.W T₃]
      (ULift.up (1 : d.W) : (ModuleCat.uliftFunctor.{1, 0} d.W).obj (ModuleCat.of d.W d.W))) := by
  rfl

end AffineFormalClass

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
