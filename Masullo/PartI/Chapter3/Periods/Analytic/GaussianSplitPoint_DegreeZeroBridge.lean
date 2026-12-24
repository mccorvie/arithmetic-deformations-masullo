module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_SingletonBridge
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_DegreeZeroBridge_Imports

/-!
# Gaussian c5: degree-0 class calibration through the one-chart cover

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2
(`PrismaticAOmegaComp`); BMS Theorem 5.7. Task 2502.

* `globalViaCoverOfIso_gaussian`, `properIntegralQOfIso_gaussian`: the actual integral comparison
  `properIntegralQOfIso` of the Gaussian scheme (built from `coverTaylorQObjectwiseIso` and the
  canonical combined BS 17.2 data) is `completedDWPeriod`, the pullback along `gaussianSchemeIso`,
  the singleton Habiro-side leg, the completion-unit twist (kept explicit), `taylorQ`, the affine
  BS 17.2 isomorphism and `formalSections_pullback` along `gaussianModelMap`. Both take a
  cover-level Taylor datum `t` with `t.iso = coverTaylorQObjectwiseIso`.
* `qSiteSourceIso`, `qSiteSourceIso_smul`: the source `qSiteSource d` of the q-site classes is the
  lift of `W[0]` (`CoherentChange.unitSingle`), compatibly with multiplication by scalars.
* `exists_unit_twist_class`: the twist acts on the degree-0 classes of all maps out of `W[0]`
  (after lifting, `invertMu` and `H⁰`, evaluated on `qSiteUnitGen`) by multiplication with one
  universal unit. No representability `Hom(W[0], K) ≃ H⁰(K)` is used.
* `pulledAffineClass`: the degree-0 class of `x : ℤ[1/2][i]` on the Gaussian model through
  `qSiteMorph x`, the affine BS 17.2 isomorphism and `formalSections_pullback` along the actual
  model map `gaussianModelMap`.
* `DegreeZeroCalibration`: the calibration of one class. It asks for a map `σ` representing the
  localized crystalline class, and the two Habiro-singleton equations: the singleton leg of `σ` is
  the lift of a map `y` out of `W[0]`, and `taylorQ` sends that lift to `qSiteMorph x` up to a
  scalar `w`.
* `exists_unit_properQToFormalObjectwise_eq`: given calibrations, the actual objectwise comparison
  `properQToFormalObjectwise` sends `1 ⊗ q` to `(u * w) • pulledAffineClass d x`, where the unit
  `u` is the same for all calibrated classes.
* `no_gaussian_descent_objectwise_of_cover_and_splitPull`: the c5 non-descent statement for the
  actual objectwise comparison, from the two calibrations for `1` and `z` and the split-pull ratios
  of `pulledAffineClass`. The common factor cancels from the ratios. No hypothesis
  `ProperPullbackCompatibility` is used. The variant `_affine_splitPull` takes 2496's ratios on
  `affineFormalClassOfData` plus their agreement with `pulledAffineClass` on `1` and `z`.
-/

public section
noncomputable section

/-! ## The completed Taylor sections over `W` -/

namespace Masullo.Foundations.PrismaticSite.PeriodLabels

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze ToricNerve Hab.TaylorNatural
open Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars CoherentChange

section TaylorHat

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance degreeZeroHatNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance degreeZeroHatComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- The completed (unlifted) Taylor sections `R̂Γ` of a smooth `ℤ`-algebra `E` over `W`, whose
lift to the large universe is `(taylorOverPeriod c).obj E`. -/
@[expose] def taylorHat (E : SmoothZ) : DerivedCategory (ModuleCat.{0} W) :=
  (DerivedCompletion.derivedCompletionFunctor W PJ).obj
    ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj E))

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–104 (completion unit). The twist
`taylorCompletionTwist c` commutes past the lift of every map `x : W[0] ⟶ R̂Γ(E)` as
multiplication by one universal unit `u` on `W[0]`. -/
theorem exists_unit_taylorCompletionTwist_comp :
    ∃ u : Wˣ, ∀ (E : SmoothZ) (x : unitSingle W ⟶ taylorHat c E),
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map x ≫
          (taylorCompletionTwist c).hom.app E =
        (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map ((u : W) • 𝟙 (unitSingle W)) ≫
          (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map x := by
  obtain ⟨u, hu⟩ := exists_unit_taylorCompletionTwist c
  refine ⟨u, fun E x => ?_⟩
  refine (hu E x).trans ?_
  rw [← Functor.map_comp, Linear.smul_comp, Category.id_comp]
  rfl

end TaylorHat

end Masullo.Foundations.PrismaticSite.PeriodLabels

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec IsProper)
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure Masullo.ADII.Hab.TaylorNatural
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "SmSch" => Masullo.ADII.Descent.smoothSchemes.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

local instance degreeZeroBridgePrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance degreeZeroBridgePeriodPair (d : PeriodData 2 three) : PeriodPair (cyclo d) :=
  instPeriodPairCyclo (cyclo d)

/-- The separatedness field of the affine Gaussian model, pinned as an instance. -/
local instance degreeZeroBridgeAffineSeparated (d : PeriodData 2 three) :
    AlgebraicGeometry.IsSeparated (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a :=
  QIntegralModel.separated _

/-- The separatedness field of the pullback Gaussian model, pinned as an instance. -/
local instance degreeZeroBridgeProperSeparated (d : PeriodData 2 three) :
    AlgebraicGeometry.IsSeparated (integralModel d gaussian.hom gs gp).a :=
  QIntegralModel.separated _

/-! ## Step 1: the actual integral comparison through the one-chart cover -/

section CoverBridge

variable (d : PeriodData 2 three)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. Pullback along `gaussianSchemeIso` on the global
sections of the completed site with period coefficients, as an isomorphism. -/
@[expose] def gaussianPeriodGlobalIso :
    periodGlobal (cyclo d) Sp(Gaussian.algebra) ≅
      periodGlobal (cyclo d) (smoothScheme gaussian.hom gs) :=
  haveI := isIso_periodGlobalMap_gaussianSchemeIso d
  asIso (periodGlobalMap (cyclo d) (gaussianSchemeIso).hom)

/-- The forward map of `gaussianPeriodGlobalIso` is the pullback `periodGlobalMap`. -/
theorem gaussianPeriodGlobalIso_hom :
    (gaussianPeriodGlobalIso d).hom = periodGlobalMap (cyclo d) (gaussianSchemeIso).hom :=
  rfl

variable (a : CombinedPrismaticAOmegaComparisonData (cyclo d))

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2. For a cover-level
Taylor datum `t` with `t.iso = coverTaylorQObjectwiseIso`, the objectwise global comparison
`globalViaCoverOfIso` along `coverTaylorQObjectwiseIso` of the Gaussian scheme, through any finite
affine cover `V` and the pullback model, after pullback along `gaussianSchemeIso`, is the
singleton Habiro-side leg, the twist `taylorCompletionTwist`, `taylorQ`, the affine comparison
`a.affine.iso` and `formalSections_pullback` along `gaussianModelMap d`. -/
theorem globalViaCoverOfIso_gaussian (t : CoverTaylorQData (cyclo d))
    (ht : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U)
    (V : FiniteAffines (smoothScheme gaussian.hom gs).obj) :
    periodGlobalMap (cyclo d) (gaussianSchemeIso).hom ≫
        (globalViaCoverOfIso a.coherent (coverTaylorQObjectwiseIso (cyclo d))
          (smoothScheme gaussian.hom gs) V (integralModel d gaussian.hom gs gp)).hom =
      (singletonHabiroLeg (cyclo d) Gaussian.algebra).hom ≫
        (PeriodLabels.taylorCompletionTwist (cyclo d)).hom.app Gaussian.algebra ≫
        (taylorQ (cyclo d)).hom.app Gaussian.algebra ≫ (a.affine.iso Gaussian.algebra).hom ≫
        formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
          (gaussianModelMap_a d) := by
  have e : coverTaylorQObjectwiseIso (cyclo d) = t.iso :=
    funext fun Y => funext fun U => (ht Y U).symm
  have hg : globalViaCoverOfIso a.coherent (coverTaylorQObjectwiseIso (cyclo d)) =
      globalViaCover a.coherent t := by
    rw [e]
    exact globalViaCoverOfIso_eq (cyclo d) a.coherent t
  rw [hg]
  exact globalViaCover_gaussian_singleton d a t ht (globalViaCover_hom (cyclo d) _ _ _ _ _)
    (CoherentPrismaticAOmegaComparisonData.coverComparison_hom (cyclo d) _ _ _ _) V

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2. The actual integral
comparison `properIntegralQOfIso` of the Gaussian scheme, built from `coverTaylorQObjectwiseIso`,
is `completedDWPeriod`, the inverse pullback along `gaussianSchemeIso`, the singleton Habiro-side
leg, the twist `taylorCompletionTwist` (kept explicit), `taylorQ`, the affine comparison
`a.affine.iso` and `formalSections_pullback` along `gaussianModelMap d`. -/
theorem properIntegralQOfIso_gaussian (t : CoverTaylorQData (cyclo d))
    (ht : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U) :
    (properIntegralQOfIso d gaussian.hom a.coherent (coverTaylorQObjectwiseIso (cyclo d))
        gs gp).hom =
      (completedDWPeriod d gaussian.hom gs).hom ≫ (gaussianPeriodGlobalIso d).inv ≫
        (singletonHabiroLeg (cyclo d) Gaussian.algebra).hom ≫
        (PeriodLabels.taylorCompletionTwist (cyclo d)).hom.app Gaussian.algebra ≫
        (taylorQ (cyclo d)).hom.app Gaussian.algebra ≫ (a.affine.iso Gaussian.algebra).hom ≫
        formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
          (gaussianModelMap_a d) := by
  refine (properIntegralQOfIso_hom d gaussian.hom a.coherent
    (coverTaylorQObjectwiseIso (cyclo d)) gs gp).trans ?_
  exact congrArg ((completedDWPeriod d gaussian.hom gs).hom ≫ ·)
    ((Iso.eq_inv_comp _).mpr (globalViaCoverOfIso_gaussian d a t ht _))

end CoverBridge

/-! ## Step 2: the source `W[0]` and the twist scalar on degree-0 classes -/

section ExtendSingleHelper

/-- Naturality of `extendSingleIso` for maps of degree-0 single complexes. -/
private theorem degreeZeroExtendSingle_natural {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] {X Y : C} (φ : X ⟶ Y) :
    HomologicalComplex.extendMap ((CochainComplex.single₀ C).map φ) ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Y 0 0 rfl).hom =
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).hom ≫
        (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map φ := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst hn
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f _ _ (i := 0) (i' := 0) rfl,
      HomologicalComplex.extendSingleIso_hom_f, HomologicalComplex.extendSingleIso_hom_f]
    simp [HomologicalComplex.single_map_f_self]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_tgt _ _

/-- Abstract pasting of two naturality squares under two functors. -/
private theorem degreeZeroPasteTwo {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (Q : C ⥤ D) (L : D ⥤ E) {X Y : C} {Z : D} {e : X ⟶ X} {ext : X ⟶ Y} {sφ : Y ⟶ Y}
    {s : Q.obj Y ⟶ Z} {g : Z ⟶ Z} (h1 : e ≫ ext = ext ≫ sφ) (h2 : Q.map sφ ≫ s = s ≫ g) :
    L.map (Q.map e) ≫ L.map (Q.map ext ≫ s) = L.map (Q.map ext ≫ s) ≫ L.map g := by
  rw [← L.map_comp, ← L.map_comp, ← Category.assoc, ← Q.map_comp, h1, Q.map_comp,
    Category.assoc, h2, Category.assoc]

/-- Abstract pasting: a twist that commutes past `Y` as `s`, and `s` that commutes past `i`
as `m`. -/
private theorem degreeZeroPasteTwist {C : Type*} [Category* C] {A B P E : C} (i : A ⟶ B)
    (Y : B ⟶ P) (tw : P ⟶ P) (k : P ⟶ E) (s : B ⟶ B) (m : A ⟶ A)
    (h1 : Y ≫ tw = s ≫ Y) (h0 : m ≫ i = i ≫ s) : i ≫ Y ≫ tw ≫ k = m ≫ i ≫ Y ≫ k := by
  rw [← Category.assoc Y, h1, Category.assoc, ← Category.assoc i, ← h0, Category.assoc]

end ExtendSingleHelper

section SourceIso

open CoherentChange Masullo.Foundations.ChartSite

variable (d : PeriodData 2 three)

local instance degreeZeroBridgeW : CommRing d.W := PeriodData.instCommRingW d

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The degree-0 unit source `qSiteSource d` of the q-site
classes is the lift of `W[0]` (`unitSingle`) to the large module universe. -/
@[expose] def qSiteSourceIso : qSiteSource d ≅ (liftW d).obj (unitSingle d.W) :=
  (liftW d).mapIso
    (DerivedCategory.Q.mapIso
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
          (ModuleCat.of d.W d.W) 0 0 rfl) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} d.W) 0).app
        (ModuleCat.of d.W d.W)).symm)

/-- `qSiteSourceIso` intertwines multiplication by `w` on the degree-0 module with
multiplication by `w` on `W[0]`. -/
theorem qSiteSourceIso_smul (w : d.W) :
    (NormalizedLimit.liftComplex d.W).map
        ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
        (qSiteSourceIso d).hom =
      (qSiteSourceIso d).hom ≫ (liftW d).map (w • 𝟙 (unitSingle d.W)) := by
  let φ : ModuleCat.of d.W d.W ⟶ ModuleCat.of d.W d.W := w • 𝟙 _
  let G := DerivedCategory.singleFunctor (ModuleCat.{0} d.W) 0
  have hG : w • 𝟙 (unitSingle d.W) = G.map φ := by
    rw [Functor.map_smul, G.map_id]
    rfl
  have h1 := degreeZeroExtendSingle_natural φ
  have h2 := ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} d.W) 0).inv.naturality φ)
  rw [hG]
  exact degreeZeroPasteTwo DerivedCategory.Q (liftW d) h1 h2

end SourceIso

section TwistClass

open CoherentChange Masullo.Foundations.ChartSite Masullo.ADII Masullo.ADII.Scholze
open CochainComplex.DerivedExtensionScalars DerivedCompletion

variable (d : PeriodData 2 three)

local instance degreeZeroTwistW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ

/-- The scalar action of `W` on the degree-0 class of a map out of `qSiteSource d`, through the
localized degree-0 cohomology functor. -/
private theorem localized_class_smul_source (w : d.W) {K : DerivedCategory (ModuleCat.{1} d.W)}
    (r : qSiteSource d ⟶ K) :
    ((ProperBetaMaster.localized d 0).map ((NormalizedLimit.liftComplex d.W).map
        ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
        r)).hom (qSiteUnitGen d) =
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map r).hom (qSiteUnitGen d) := by
  have h := qSiteUnitGen_smul d w
  dsimp only at h
  have hc := ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
    ((NormalizedLimit.liftComplex d.W).map
      ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W)))) r)
    (qSiteUnitGen d)
  exact hc.trans ((congrArg (((ProperBetaMaster.localized d 0).map r).hom) h).trans
    (map_smul _ _ _))

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–104 (completion unit). The completion-unit
twist `taylorCompletionTwist` acts on degree-0 classes by one universal unit: there is `u : Wˣ`
such that for every map `y : W[0] ⟶ R̂Γ` into the completed Taylor sections of
`Gaussian.algebra` and every further map `k`, the degree-0 class (after lifting, inverting `μ` and
`H⁰`, evaluated on `qSiteUnitGen`) of `ι ≫ y ≫ twist ≫ k` is `u` times that of `ι ≫ y ≫ k`. -/
theorem exists_unit_twist_class :
    ∃ u : d.Wˣ, ∀ (y : unitSingle d.W ⟶ PeriodLabels.taylorHat (cyclo d) Gaussian.algebra)
      {K : DerivedCategory (ModuleCat.{1} d.W)}
      (k : (taylorOverPeriod (cyclo d)).obj Gaussian.algebra ⟶ K),
      ((ProperBetaMaster.localized d 0).map ((qSiteSourceIso d).hom ≫ (liftW d).map y ≫
          (PeriodLabels.taylorCompletionTwist (cyclo d)).hom.app Gaussian.algebra ≫ k)).hom
          (qSiteUnitGen d) =
        algebraMap d.W T₃ u • ((ProperBetaMaster.localized d 0).map
          ((qSiteSourceIso d).hom ≫ (liftW d).map y ≫ k)).hom (qSiteUnitGen d) := by
  obtain ⟨u₀, hu⟩ := PeriodLabels.exists_unit_taylorCompletionTwist_comp (cyclo d)
  let u : d.Wˣ := u₀
  refine ⟨u, fun y K k => ?_⟩
  have h1 : (liftW d).map y ≫
      (PeriodLabels.taylorCompletionTwist (cyclo d)).hom.app Gaussian.algebra =
      (liftW d).map ((u : d.W) • 𝟙 (unitSingle d.W)) ≫ (liftW d).map y :=
    hu Gaussian.algebra y
  have h2 : (qSiteSourceIso d).hom ≫ (liftW d).map y ≫
      (PeriodLabels.taylorCompletionTwist (cyclo d)).hom.app Gaussian.algebra ≫ k =
      (NormalizedLimit.liftComplex d.W).map
        ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map
          ((u : d.W) • 𝟙 (ModuleCat.of d.W d.W))) ≫
        (qSiteSourceIso d).hom ≫ (liftW d).map y ≫ k := by
    exact degreeZeroPasteTwist _ _ _ _ _ _ h1 (qSiteSourceIso_smul d (u : d.W))
  rw [h2]
  exact localized_class_smul_source d (u : d.W) _

end TwistClass

/-! ## Step 3: calibration of the actual objectwise comparison and the c5 obstruction -/

section PasteHelpers

/-- Abstract pasting of a calibration leg into a longer composite. -/
private theorem degreeZeroPasteLeg {C : Type*} [Category* C] {A B P G S Q E : C}
    (σ : A ⟶ B) (c : B ⟶ P) (g : P ⟶ G) (s : G ⟶ S) (rest : S ⟶ E) (i : A ⟶ Q) (Y : Q ⟶ S)
    (h : σ ≫ c ≫ g ≫ s = i ≫ Y) : σ ≫ c ≫ g ≫ s ≫ rest = i ≫ Y ≫ rest := by
  rw [← Category.assoc i, ← h]
  simp only [Category.assoc]

/-- Abstract pasting of the `taylorQ` calibration into a longer composite. -/
private theorem degreeZeroPasteQ {C : Type*} [Category* C] {A Q P R F E : C}
    (i : A ⟶ Q) (Y : Q ⟶ P) (tq : P ⟶ R) (m : A ⟶ R) (aI : R ⟶ F) (fs : F ⟶ E)
    (h : i ≫ Y ≫ tq = m) : i ≫ Y ≫ tq ≫ aI ≫ fs = m ≫ aI ≫ fs := by
  rw [← h]
  simp only [Category.assoc]

/-- A common scalar factor leaves a ratio under a linear map unchanged. -/
private theorem degreeZeroRatioTransfer {T M N : Type*} [CommRing T] [CommRing M] [Algebra T M]
    [AddCommGroup N] [Module T N] (F : N →ₗ[T] M) (c : T) {A₁ A_z B₁ B_z : N}
    (h₁ : B₁ = c • A₁) (h_z : B_z = c • A_z) (h : ∃ I : M, I * I = -1 ∧ F A_z = I * F A₁) :
    ∃ I : M, I * I = -1 ∧ F B_z = I * F B₁ := by
  obtain ⟨I, hI, hr⟩ := h
  exact ⟨I, hI, by rw [h_z, h₁, map_smul, map_smul, hr, mul_smul_comm]⟩

end PasteHelpers

section Calibration

open CoherentChange Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open ProperBeta EtaleComparison

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "GaussA" => G(B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

variable (d : PeriodData 2 three)

local instance degreeZeroCalW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local instance degreeZeroCalPeriod : Algebra L₂ T₃ := d.toTp.toAlgebra
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame
local notation "Kg" => completedDW d (siteD gaussian.hom gs)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2. The degree-0 class of `x : ℤ[1/2][i]`
on the Gaussian integral model given by the q-site class `qSiteMorph x`, the affine BS 17.2
isomorphism of combined comparison data `a`, and the pullback `formalSections_pullback` along the
actual model map `gaussianModelMap d` (localized and in `H⁰`, evaluated on `qSiteUnitGen`). -/
@[expose] def pulledAffineClassOfData [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : CombinedPrismaticAOmegaComparisonData (cyclo d)) (x : GaussA) :
    formalH d gaussian.hom gs gp 0 :=
  ((ProperBetaMaster.localized d 0).map (qSiteMorph (cyclo d) rfl x ≫
      (a.affine.iso Gaussian.algebra).hom ≫
      formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
        (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
        (gaussianModelMap_a d))).hom (qSiteUnitGen d)

/-- Defining formula of `pulledAffineClassOfData`. -/
theorem pulledAffineClassOfData_def [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : CombinedPrismaticAOmegaComparisonData (cyclo d)) (x : GaussA) :
    pulledAffineClassOfData d a x =
      ((ProperBetaMaster.localized d 0).map (qSiteMorph (cyclo d) rfl x ≫
        (a.affine.iso Gaussian.algebra).hom ≫
        formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
          (gaussianModelMap_a d))).hom (qSiteUnitGen d) :=
  rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2. The class `pulledAffineClassOfData`
for the canonical combined BS Theorem 17.2 data, the data used by `properQToFormalObjectwise`. -/
@[expose] def pulledAffineClass [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (x : GaussA) :
    formalH d gaussian.hom gs gp 0 :=
  pulledAffineClassOfData d (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some x

/-- Defining formula of `pulledAffineClass`. -/
theorem pulledAffineClass_def [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (x : GaussA) :
    pulledAffineClass d x =
      pulledAffineClassOfData d (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some x :=
  rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16. The two calibration equations for one
degree-0 class `q` of `Q₀` against the q-site class `qSiteMorph x`: there are `σ` and `y` with

* `σ` a map out of the unit source whose localized degree-0 class is the scalar extension of
  `q` (the class `localizationH ∘ qIso (1 ⊗ q)` entering `properQToFormalObjectwise`);
* the singleton Habiro-side leg of `σ` (after `completedDWPeriod` and the inverse pullback along
  `gaussianSchemeIso`) factors through the lift of a map `y` out of `W[0]`;
* `taylorQ` sends that lift to `qSiteMorph x`.

These are the two actual Habiro-singleton calibration statements; the completion-unit twist
between them is handled by `exists_unit_twist_class`, so `y` need not be compatible with it. -/
@[expose] def DegreeZeroCalibration [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (w : d.W) (q : Q₀) (x : GaussA) :
    Prop :=
  ∃ (σ : qSiteSource d ⟶ (liftW d).obj Kg)
    (y : unitSingle d.W ⟶ PeriodLabels.taylorHat (cyclo d) Gaussian.algebra),
    ((ProperBetaMaster.localized d 0).map σ).hom (qSiteUnitGen d) =
        ((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ q))) ∧
      σ ≫ (completedDWPeriod d gaussian.hom gs).hom ≫ (gaussianPeriodGlobalIso d).inv ≫
          (singletonHabiroLeg (cyclo d) Gaussian.algebra).hom =
        (qSiteSourceIso d).hom ≫ (liftW d).map y ∧
      (qSiteSourceIso d).hom ≫ (liftW d).map y ≫
          (taylorQ (cyclo d)).hom.app Gaussian.algebra =
        (NormalizedLimit.liftComplex d.W).map
          ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
          qSiteMorph (cyclo d) rfl x

/-- The actual objectwise comparison on `1 ⊗ q`, as the localized class of the actual integral
comparison `properIntegralQOfIso` applied to `localizationH ∘ qIso (1 ⊗ q)`. -/
theorem properQToFormalObjectwise_apply_eq (q : Q₀) :
    properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ q) =
      ((ProperBetaMaster.localized d 0).map (properIntegralQOfIso d gaussian.hom
        (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.coherent
        (coverTaylorQObjectwiseIso (cyclo d)) gs gp).hom).hom
        (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ q)))) := by
  rw [properQToFormalObjectwise_eq d gaussian.hom gs gp 0]
  exact ConcreteCategory.congr_hom (properLocalizedIsoOfIso_hom d gaussian.hom
    (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.coherent
    (coverTaylorQObjectwiseIso (cyclo d)) gs gp 0) _

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2. For a cover-level
Taylor datum `t` with `t.iso = coverTaylorQObjectwiseIso`, there is one unit `u` of `W` such
that the actual objectwise comparison `properQToFormalObjectwise` sends `1 ⊗ q` to
`(u * w) • pulledAffineClass d x` for every scalar `w` and every pair `(q, x)` calibrated up to
`w`. The unit is the completion-unit twist scalar of `exists_unit_twist_class`; it is not assumed
to be `1`. -/
theorem exists_unit_properQToFormalObjectwise_eq
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (t : CoverTaylorQData (cyclo d))
    (ht : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U) :
    ∃ u : d.Wˣ, ∀ (w : d.W) (q : Q₀) (x : GaussA), DegreeZeroCalibration d w q x →
      properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ q) =
        algebraMap d.W T₃ (u * w) • pulledAffineClass d x := by
  obtain ⟨u, hu⟩ := exists_unit_twist_class d
  refine ⟨u, fun w q x ⟨σ, y, hσ, hleg, hq⟩ => ?_⟩
  let a := (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some
  let fs := formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
    (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
    (gaussianModelMap_a d)
  let k := (taylorQ (cyclo d)).hom.app Gaussian.algebra ≫ (a.affine.iso Gaussian.algebra).hom ≫ fs
  have e0 := properQToFormalObjectwise_apply_eq d q
  rw [← hσ] at e0
  have e1 := (ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp σ
    (properIntegralQOfIso d gaussian.hom a.coherent (coverTaylorQObjectwiseIso (cyclo d))
      gs gp).hom) (qSiteUnitGen d)).symm
  have e2 : σ ≫ (properIntegralQOfIso d gaussian.hom a.coherent
      (coverTaylorQObjectwiseIso (cyclo d)) gs gp).hom =
      (qSiteSourceIso d).hom ≫ (liftW d).map y ≫
        (PeriodLabels.taylorCompletionTwist (cyclo d)).hom.app Gaussian.algebra ≫ k := by
    rw [properIntegralQOfIso_gaussian d a t ht]
    exact degreeZeroPasteLeg _ _ _ _ _ _ _ hleg
  have e3 := hu y k
  have e4 : (qSiteSourceIso d).hom ≫ (liftW d).map y ≫ k =
      (NormalizedLimit.liftComplex d.W).map
          ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
        qSiteMorph (cyclo d) rfl x ≫ (a.affine.iso Gaussian.algebra).hom ≫ fs :=
    (degreeZeroPasteQ _ _ _ _ _ _ hq).trans (Category.assoc _ _ _)
  refine e0.trans (e1.trans ?_)
  rw [e2, e3, e4, map_mul, mul_smul]
  exact congrArg (algebraMap d.W T₃ (u : d.W) • ·) (localized_class_smul_source d w _)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2; SGA 4 XVI Thm. 4.1;
BMS Theorem 5.7. The c5 non-descent statement for the actual objectwise comparison
`properQToFormalObjectwise`, with no hypothesis `ProperPullbackCompatibility`. Inputs: a
cover-level Taylor datum `t` with `t.iso = coverTaylorQObjectwiseIso`, the two degree-0
calibrations of `gaussianQOne ↦ 1` and `gaussianZ ↦ z` up to one common scalar `w`, and the
split-pull ratios of the classes `pulledAffineClass` at both split points `±integralRoot e`. The
common factor `u * w` (twist unit times `w`) cancels from both ratios. -/
theorem no_gaussian_descent_objectwise_of_cover_and_splitPull (e : Embeddings three)
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (t : CoverTaylorQData (cyclo d))
    (ht : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U)
    (w : d.W) (c₁ : DegreeZeroCalibration d w gaussianQOne 1)
    (c_z : DegreeZeroCalibration d w gaussianZ gaussZ)
    (hplus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (integralRoot e) (integralRoot_sq e) (pulledAffineClass d gaussZ) =
        I • splitPull d (integralRoot e) (integralRoot_sq e) (pulledAffineClass d 1))
    (hminus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (-integralRoot e) (neg_integralRoot_sq e) (pulledAffineClass d gaussZ) =
        I • splitPull d (-integralRoot e) (neg_integralRoot_sq e) (pulledAffineClass d 1)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) =
        properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ x) := by
  obtain ⟨u, hu⟩ := exists_unit_properQToFormalObjectwise_eq d t ht
  have h₁ := hu _ _ _ c₁
  have h_z := hu _ _ _ c_z
  exact no_gaussian_descent_of_left_mod3_ratios_objectwise d e
    (degreeZeroRatioTransfer (pointSplitEvalPlus d e) _ h₁ h_z
      (pointSplitEvalPlus_ratio_of_splitPull_ratio d e _ _ hplus))
    (degreeZeroRatioTransfer (pointSplitEvalMinus d e) _ h₁ h_z
      (pointSplitEvalMinus_ratio_of_splitPull_ratio d e _ _ hminus))

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2; BMS Theorem 5.7. The same statement
with the split-pull ratios on task 2496's classes `affineFormalClassOfData` (built with the
independently defined `targetMap` pullback along `gaussianModelIso`), given that they agree on
`1` and `z` with `pulledAffineClass` (built with `formalSections_pullback` along
`gaussianModelMap`). That agreement is an instance of the localized pullback comparison of
`formalSections_pullback_eq_iff`; it is an explicit hypothesis here. -/
theorem no_gaussian_descent_objectwise_of_cover_and_affine_splitPull (e : Embeddings three)
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (t : CoverTaylorQData (cyclo d))
    (ht : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U)
    (w : d.W) (c₁ : DegreeZeroCalibration d w gaussianQOne 1)
    (c_z : DegreeZeroCalibration d w gaussianZ gaussZ)
    (h₁ : pulledAffineClass d 1 = affineFormalClassOfData d
      (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine 1)
    (h_z : pulledAffineClass d gaussZ = affineFormalClassOfData d
      (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine gaussZ)
    (hplus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d
        (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine gaussZ) =
        I • splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d
          (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine 1))
    (hminus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (-integralRoot e) (neg_integralRoot_sq e) (affineFormalClassOfData d
        (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine gaussZ) =
        I • splitPull d (-integralRoot e) (neg_integralRoot_sq e) (affineFormalClassOfData d
          (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine 1)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) =
        properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ x) := by
  rw [← h₁, ← h_z] at hplus hminus
  exact no_gaussian_descent_objectwise_of_cover_and_splitPull d e t ht w c₁ c_z hplus hminus

end Calibration

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
