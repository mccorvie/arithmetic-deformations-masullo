module

public import Masullo.PartI.Chapter3.Periods.GaussianObstruction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Gaussian
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_ProperModel
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_SingletonBridge_Twist
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperObjectwiseComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalCoverPullbackCompatibility
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_TaylorAffine
public import Masullo.Foundations.PrismaticSite.QCrystallinePeriod

/-!
# The Gaussian singleton bridge

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2
(`PrismaticAOmegaComp`). Task 2498, parts (B) and (C).

* `gaussianSchemeIso`: the Gaussian scheme `smoothScheme gaussian.hom gs` is the spectrum
  `Sp(Gaussian.algebra)` in the category of smooth `ℤ`-schemes (both are `Spec ℤ[1/2][i]`).
* `gaussianModelMap`, `gaussianModelMap_a`, `gaussianModelMap_π`: the map of integral models
  from `integralModel d gaussian.hom gs gp` to `QIntegralModel.ofAffine (cyclo d) Gaussian.algebra`,
  given by the pullback universal property of `affineIntegralPullback` over `Spec ℤ` (no tensor
  product algebra maps are touched), with both projection equations; `gaussianModelMap_eq`
  identifies it with the canonical isomorphism of the pullbacks `integralSquare` and
  `affineIntegralPullback` (the same isomorphism as task 2496's `gaussianModelIso`).
* `globalViaCover_gaussian`: for any cover-level Taylor datum `t`, the global comparison of the
  Gaussian scheme through any finite affine cover and its pullback integral model is the global
  comparison of `Sp(Gaussian.algebra)` through the one-chart cover `spectrumCover` and the affine
  model, followed by `formalSections_pullback` along `gaussianModelMap`.
* `coverTaylorQ_spectrumCover_eval` (and `_combined`): on the one-chart cover of any smooth
  `ℤ`-algebra `E` and its affine model, the defining composite
  `periodDescent ≫ coverTaylorQObjectwiseIso ≫ coverComparison` of `globalViaCover` is the
  singleton Habiro-side leg `singletonHabiroLeg`, the completion-unit twist
  `taylorCompletionTwist` (kept explicit), the algebraic comparison `taylorQ`, and the affine
  BS 17.2 isomorphism (`affineIsoOfCoherent`, resp. `a.affine.iso E`).
* `globalViaCover_gaussian_singleton`: the two combined for the Gaussian scheme, for any cover-level
  Taylor datum `t` with `t.iso = coverTaylorQObjectwiseIso`. It takes as hypotheses the two
  defining equations of `globalViaCover` and `coverComparison`, which hold by `rfl` in their own
  module but are not exposed here.

The twist itself acts by one universal unit of `W` on maps out of `W[0]`; see
`PeriodLabels.exists_unit_taylorCompletionTwist` in `GaussianSplitPoint_SingletonBridge_Twist`.
-/

public section
noncomputable section

/-! ## Part (C): evaluation on the one-chart cover of a spectrum -/

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Scholze Hab.TaylorNatural
open Masullo.Complete.BettiLattices FiniteAffines PeriodLabels
open AOmega

section SingletonPaste

/-- Abstract pasting for the singleton evaluation of the cover comparison. -/
private theorem singleton_paste {𝒞 : Type*} [Category* 𝒞]
    {PG PC RP RQ RF FS EP ET EQ TOt TOE QSt QSE : 𝒞}
    (pd : PG ⟶ PC) (rl : PC ⟶ RP) (RHTQ : RP ⟶ RQ) (Rα : RQ ⟶ RF) (di : RF ⟶ FS)
    (uP : RP ⟶ EP) (uQ : RQ ⟶ EQ) (uQi : EQ ⟶ RQ) (eHT : EP ⟶ ET) (eTQ : ET ⟶ EQ)
    (tDA : ET ⟶ TOt) (iρ : TOt ⟶ TOE) (twE : TOE ⟶ TOE) (tqE : TOE ⟶ QSE)
    (qρ : QSE ⟶ QSt) (qDA : EQ ⟶ QSt) (qDAi : QSt ⟶ EQ)
    (twt : TOt ⟶ TOt) (tqt : TOt ⟶ QSt) (qiρ : QSt ⟶ QSE)
    (hu : RHTQ ≫ uQ = uP ≫ eHT ≫ eTQ) (huQ : uQ ≫ uQi = 𝟙 _)
    (hA : eTQ ≫ qDA = tDA ≫ twt ≫ tqt) (hqDA : qDA ≫ qDAi = 𝟙 _)
    (htw : iρ ≫ twE = twt ≫ iρ) (htq : iρ ≫ tqE = tqt ≫ qiρ) (hq : qiρ ≫ qρ = 𝟙 _) :
    pd ≫ (rl ≫ RHTQ) ≫ Rα ≫ di =
      (pd ≫ rl ≫ uP ≫ eHT ≫ tDA ≫ iρ) ≫ twE ≫ tqE ≫ qρ ≫ qDAi ≫ uQi ≫ Rα ≫ di := by
  have h1 : tDA ≫ iρ ≫ twE ≫ tqE ≫ qρ = eTQ ≫ qDA := by
    rw [reassoc_of% htw, reassoc_of% htq, hq, Category.comp_id, hA]
  have h2 : RHTQ = uP ≫ eHT ≫ eTQ ≫ uQi := by
    rw [← Category.comp_id RHTQ, ← huQ, reassoc_of% hu]
  rw [h2]
  simp only [Category.assoc, reassoc_of% h1, reassoc_of% hqDA]

end SingletonPaste

section SingletonEval

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (Opposite.op R)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local instance singletonEvalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance singletonEvalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Mw" => (ModuleCat W : Type 2)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16. The Habiro-side leg of
the cover comparison on the one-chart cover of a smooth `ℤ`-algebra `E`: finite descent, the Roos
identification `periodCover_iso_rlim_periodDiagramCoherent`, derived evaluation at the unique
intersection (`coverDerivedLimitUniqueIso`), the evaluated coherent Habiro→Taylor isomorphism
`coherentHabiroToTaylorIso_taylorDiagram`, the evaluation identification `taylorDiagramAt` and
the restriction isomorphism back to `E`. -/
def singletonHabiroLeg (E : SmoothZ) :
    periodGlobal c Sp(E) ≅ (taylorOverPeriod c).obj E :=
  have := spectrumTop_restriction_iso E
  periodDescent c Sp(E) (spectrumCover E) ≪≫
    periodCover_iso_rlim_periodDiagramCoherent c Sp(E) (spectrumCover E) ≪≫
    (coverDerivedLimitUniqueIso c E).app (periodDiagramCoherent c Sp(E) (spectrumCover E)) ≪≫
    ((evaluation (spectrumCover E).intersections Mw).obj (spectrumTop E)).mapDerivedCategory.mapIso
      (coherentHabiroToTaylorIso_taylorDiagram c Sp(E) (spectrumCover E)) ≪≫
    taylorDiagramAt c (FiniteAffines.rings Sp(E) (spectrumCover E)) (spectrumTop E) ≪≫
    (taylorOverPeriod c).mapIso
      (asIso (periodRestriction E (spectrumCover E) (spectrumTop E))).symm

/-- Defining formula of `singletonHabiroLeg`. -/
theorem singletonHabiroLeg_hom (E : SmoothZ) :
    have := spectrumTop_restriction_iso E
    (singletonHabiroLeg c E).hom =
      (periodDescent c Sp(E) (spectrumCover E)).hom ≫
        (periodCover_iso_rlim_periodDiagramCoherent c Sp(E) (spectrumCover E)).hom ≫
        (coverDerivedLimitUniqueIso c E).hom.app (periodDiagramCoherent c Sp(E) (spectrumCover E)) ≫
        ((evaluation (spectrumCover E).intersections Mw).obj (spectrumTop E)).mapDerivedCategory.map
          (coherentHabiroToTaylorIso_taylorDiagram c Sp(E) (spectrumCover E)).hom ≫
        (taylorDiagramAt c (FiniteAffines.rings Sp(E) (spectrumCover E)) (spectrumTop E)).hom ≫
        (taylorOverPeriod c).map (inv (periodRestriction E (spectrumCover E) (spectrumTop E))) := by
  intro _
  rfl

/-- Paper: Complete I.3.5.3.2, pp. 103–104; BS Remark 16.16 and Theorem 17.2. On the one-chart
cover `spectrumCover E` of a smooth `ℤ`-algebra `E` and its affine integral model, the comparison
`periodDescent ≫ coverTaylorQObjectwiseIso ≫ coverComparison` (the defining composite of
`globalViaCover` for any cover-level Taylor datum with `iso = coverTaylorQObjectwiseIso`) is the
Habiro-side leg `singletonHabiroLeg`, the completion-unit twist `taylorCompletionTwist` (kept
explicit, not assumed to be the identity), the algebraic comparison `taylorQ` and the affine BS
Theorem 17.2 isomorphism `affineIsoOfCoherent` extracted from the same coherent data. -/
theorem coverTaylorQ_spectrumCover_eval (a : CoherentPrismaticAOmegaComparisonData c)
    (E : SmoothZ) :
    (periodDescent c Sp(E) (spectrumCover E)).hom ≫
        (coverTaylorQObjectwiseIso c Sp(E) (spectrumCover E)).hom ≫
        (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map
          (a.iso Sp(E) (spectrumCover E) (.ofAffine c E)).hom ≫
        (formalCoverDescent c Sp(E) (spectrumCover E) (.ofAffine c E)).inv =
      (singletonHabiroLeg c E).hom ≫ (taylorCompletionTwist c).hom.app E ≫
        (taylorQ c).hom.app E ≫ (affineIsoOfCoherent c a.iso E).hom := by
  have := spectrumTop_restriction_iso E
  rw [coverTaylorQObjectwiseIso_hom, affineIsoOfCoherent_hom, singletonHabiroLeg_hom]
  have hp : inv (periodRestriction E (spectrumCover E) (spectrumTop E)) ≫
      periodRestriction E (spectrumCover E) (spectrumTop E) = 𝟙 _ := IsIso.inv_hom_id _
  refine singleton_paste _ _ _ _ _ _
    ((coverDerivedLimitUniqueIso c E).hom.app (qDiagram (.period c) Sp(E) (spectrumCover E)))
    _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ (taylorToQDiagramIso_eval_twist c Sp(E) (spectrumCover E) (spectrumTop E)) ?_
    ((taylorCompletionTwist c).hom.naturality _) ((taylorQ c).hom.naturality _) ?_
  · exact ((coverDerivedLimitUniqueIso c E).hom.naturality _).trans
      (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))
  · exact (coverDerivedLimitUniqueIso c E).hom_inv_id_app _
  · exact (qDiagramAt (.period c) Sp(E) (spectrumCover E) (spectrumTop E)).hom_inv_id
  · exact ((qSections (.period c)).map_comp _ _).symm.trans
      ((congrArg (qSections (.period c)).map hp).trans ((qSections (.period c)).map_id _))

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2. The singleton evaluation in terms of
the affine isomorphism of the canonical combined BS Theorem 17.2 data. -/
theorem coverTaylorQ_spectrumCover_eval_combined (a : CombinedPrismaticAOmegaComparisonData c)
    (E : SmoothZ) :
    (periodDescent c Sp(E) (spectrumCover E)).hom ≫
        (coverTaylorQObjectwiseIso c Sp(E) (spectrumCover E)).hom ≫
        (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map
          (a.coherent.iso Sp(E) (spectrumCover E) (.ofAffine c E)).hom ≫
        (formalCoverDescent c Sp(E) (spectrumCover E) (.ofAffine c E)).inv =
      (singletonHabiroLeg c E).hom ≫ (taylorCompletionTwist c).hom.app E ≫
        (taylorQ c).hom.app E ≫ (a.affine.iso E).hom := by
  rw [a.agree E]
  exact coverTaylorQ_spectrumCover_eval c a.coherent E

end SingletonEval

end Masullo.Foundations.PrismaticSite

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec IsProper)
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure Masullo.ADII.Hab.TaylorNatural
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "SmSch" => Masullo.ADII.Descent.smoothSchemes.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

local instance singletonBridgePrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance singletonBridgePeriodPair (d : PeriodData 2 three) : PeriodPair (cyclo d) :=
  instPeriodPairCyclo (cyclo d)

/-! ## Part (B): the Gaussian scheme and its integral models -/

section SchemeIso

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The Gaussian scheme `Spec ℤ[1/2][i]` over `ℤ[1/2]`,
viewed as a smooth `ℤ`-scheme, is the spectrum of the smooth `ℤ`-algebra `Gaussian.algebra`. -/
@[expose] def gaussianSchemeIso : smoothScheme gaussian.hom gs ≅ Sp(Gaussian.algebra) :=
  (ObjectProperty.fullyFaithfulι _).preimageIso (Iso.refl _)

/-- The underlying map of schemes of `gaussianSchemeIso` is the identity. -/
theorem gaussianSchemeIso_hom_hom :
    (gaussianSchemeIso).hom.hom = 𝟙 (smoothScheme gaussian.hom gs).obj :=
  rfl

end SchemeIso

section ModelMap

variable (d : PeriodData 2 three)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The map of integral models from the pullback model
`integralModel d gaussian.hom gs gp` of the Gaussian scheme to the affine model
`QIntegralModel.ofAffine (cyclo d) Gaussian.algebra`, induced by the pullback universal property
of `affineIntegralPullback` over `Spec ℤ` from the two projections of the pullback model (whose
square over `Spec ℤ` is `integralSquare`). -/
@[expose] def gaussianModelMap :
    (integralModel d gaussian.hom gs gp).Z ⟶
      (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).Z :=
  (affineIntegralPullback (cyclo d) Gaussian.algebra).lift
    (integralModel d gaussian.hom gs gp).π (integralModel d gaussian.hom gs gp).a
    (integralSquare d gaussian.hom).w

/-- `gaussianModelMap d` commutes with the structure maps to `Spec 𝒪[ℂ₃]`. -/
theorem gaussianModelMap_a :
    gaussianModelMap d ≫ (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a =
      (integralModel d gaussian.hom gs gp).a :=
  IsPullback.lift_snd _ _ _ _

/-- `gaussianModelMap d` commutes with the projections to the Gaussian scheme, along
`gaussianSchemeIso`. -/
theorem gaussianModelMap_π :
    gaussianModelMap d ≫ (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).π =
      (integralModel d gaussian.hom gs gp).π ≫ (gaussianSchemeIso).hom.hom := by
  rw [gaussianSchemeIso_hom_hom]
  exact (IsPullback.lift_fst _ _ _ _).trans
    (Category.comp_id (integralModel d gaussian.hom gs gp).π).symm

/-- `gaussianModelMap d` is the canonical isomorphism of the two pullbacks over `Spec ℤ`. -/
theorem gaussianModelMap_eq :
    gaussianModelMap d = ((integralSquare d gaussian.hom).isoIsPullback _ _
      (affineIntegralPullback (cyclo d) Gaussian.algebra)).hom :=
  (affineIntegralPullback (cyclo d) Gaussian.algebra).hom_ext
    ((IsPullback.lift_fst _ _ _ _).trans (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm)
    ((IsPullback.lift_snd _ _ _ _).trans (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm)

/-- `gaussianModelMap d` is an isomorphism. -/
theorem isIso_gaussianModelMap : IsIso (gaussianModelMap d) := by
  rw [gaussianModelMap_eq]
  exact Iso.isIso_hom _

end ModelMap

/-- The separatedness field of the affine Gaussian model, pinned as an instance (instance search
does not see through the projection `(QIntegralModel.ofAffine _ _).a`). -/
local instance singletonBridgeAffineSeparated (d : PeriodData 2 three) :
    AlgebraicGeometry.IsSeparated (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a :=
  QIntegralModel.separated _

/-- The separatedness field of the pullback Gaussian model, pinned as an instance. -/
local instance singletonBridgeProperSeparated (d : PeriodData 2 three) :
    AlgebraicGeometry.IsSeparated (integralModel d gaussian.hom gs gp).a :=
  QIntegralModel.separated _

section GlobalTransfer

variable (d : PeriodData 2 three)
  (a : CoherentPrismaticAOmegaComparisonData (cyclo d)) (t : CoverTaylorQData (cyclo d))

/-- Paper: Complete I.3.5.3.2 c3–c5, pp. 103–104; BS Theorem 17.2. For every cover-level Taylor
datum `t` and every finite affine cover `V` of the Gaussian scheme, the global comparison through
`V` and the pullback integral model, precomposed with the pullback along `gaussianSchemeIso`, is
the global comparison of `Sp(Gaussian.algebra)` through the one-chart cover `spectrumCover` and the
affine model, followed by `formalSections_pullback` along `gaussianModelMap d`. -/
theorem globalViaCover_gaussian (V : FiniteAffines (smoothScheme gaussian.hom gs).obj) :
    periodGlobalMap (cyclo d) (gaussianSchemeIso).hom ≫
        (globalViaCover a t (smoothScheme gaussian.hom gs) V
          (integralModel d gaussian.hom gs gp)).hom =
      (globalViaCover a t Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra)).hom ≫
        formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
          (gaussianModelMap_a d) :=
  globalViaCover_natural_anyCover a t (formalCoverPullbackCompatibility (cyclo d))
    (gaussianSchemeIso).hom V (spectrumCover Gaussian.algebra)
    (integralModel d gaussian.hom gs gp) (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra)
    (gaussianModelMap d) (gaussianModelMap_a d) (gaussianModelMap_π d)

/-- The pullback `periodGlobalMap` along `gaussianSchemeIso` is an isomorphism. -/
theorem isIso_periodGlobalMap_gaussianSchemeIso :
    IsIso (periodGlobalMap (cyclo d) (gaussianSchemeIso).hom) :=
  have : IsIso ((periodGlobalFunctor (cyclo d)).map (gaussianSchemeIso).hom.op) := inferInstance
  this

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The global comparison of the Gaussian scheme through
any finite affine cover and the pullback model, written through the one-chart cover of
`Sp(Gaussian.algebra)` and the affine model. -/
theorem globalViaCover_gaussian_eq (V : FiniteAffines (smoothScheme gaussian.hom gs).obj) :
    have := isIso_periodGlobalMap_gaussianSchemeIso d
    (globalViaCover a t (smoothScheme gaussian.hom gs) V
        (integralModel d gaussian.hom gs gp)).hom =
      inv (periodGlobalMap (cyclo d) (gaussianSchemeIso).hom) ≫
        (globalViaCover a t Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra)).hom ≫
        formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
          (gaussianModelMap_a d) := by
  intro _
  rw [← globalViaCover_gaussian d a t V]
  exact (IsIso.inv_hom_id_assoc (periodGlobalMap (cyclo d) (gaussianSchemeIso).hom) _).symm

end GlobalTransfer

/-! ## The Gaussian bridge through the one-chart cover -/

section AssocHelper

private theorem assoc_five {𝒞 : Type*} [Category* 𝒞] {A B C D E F : 𝒞} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) (k : D ⟶ E) (l : E ⟶ F) : (f ≫ g ≫ h ≫ k) ≫ l = f ≫ g ≫ h ≫ k ≫ l := by
  simp only [Category.assoc]

end AssocHelper

section GaussianSingleton

variable (d : PeriodData 2 three) (a : CombinedPrismaticAOmegaComparisonData (cyclo d))
  (t : CoverTaylorQData (cyclo d))

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2. For a cover-level
Taylor datum `t` with `t.iso = coverTaylorQObjectwiseIso` and the combined BS Theorem 17.2 data
`a`, the global comparison of the Gaussian scheme through any finite affine cover `V` and its
pullback integral model, after pullback along `gaussianSchemeIso`, is the singleton Habiro-side
leg, the completion-unit twist `taylorCompletionTwist` (kept explicit), the algebraic comparison
`taylorQ`, the affine comparison `a.affine.iso Gaussian.algebra`, and `formalSections_pullback`
along `gaussianModelMap d`.

The hypotheses `hgv` and `hcc` are the defining equations of `globalViaCover` and
`CoherentPrismaticAOmegaComparisonData.coverComparison` at the one-chart cover; both hold by `rfl`
in their defining module (`CoherentPrismaticAOmega_Ready`), whose bodies are not exposed here. -/
theorem globalViaCover_gaussian_singleton
    (ht : ∀ (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U)
    (hgv : (globalViaCover a.coherent t Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
        (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra)).hom =
      (periodDescent (cyclo d) Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)).hom ≫
        (t.iso Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)).hom ≫
        (a.coherent.coverComparison Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra)).hom)
    (hcc : (a.coherent.coverComparison Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
        (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra)).hom =
      (coverDerivedLimit (spectrumCover Gaussian.algebra).intersections (Ainf (cyclo d))).map
          (a.coherent.iso Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
            (.ofAffine (cyclo d) Gaussian.algebra)).hom ≫
        (formalCoverDescent (cyclo d) Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
          (.ofAffine (cyclo d) Gaussian.algebra)).inv)
    (V : FiniteAffines (smoothScheme gaussian.hom gs).obj) :
    periodGlobalMap (cyclo d) (gaussianSchemeIso).hom ≫
        (globalViaCover a.coherent t (smoothScheme gaussian.hom gs) V
          (integralModel d gaussian.hom gs gp)).hom =
      (singletonHabiroLeg (cyclo d) Gaussian.algebra).hom ≫
        (PeriodLabels.taylorCompletionTwist (cyclo d)).hom.app Gaussian.algebra ≫
        (taylorQ (cyclo d)).hom.app Gaussian.algebra ≫
        (a.affine.iso Gaussian.algebra).hom ≫
        formalSections_pullback (cyclo d) (integralModel d gaussian.hom gs gp).atlas
          (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
          (gaussianModelMap_a d) := by
  rw [globalViaCover_gaussian d a.coherent t V, hgv, hcc,
    ht Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)]
  exact (congrArg (· ≫ _) (coverTaylorQ_spectrumCover_eval_combined (cyclo d) a Gaussian.algebra)).trans
    (assoc_five _ _ _ _ _)

end GaussianSingleton

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
