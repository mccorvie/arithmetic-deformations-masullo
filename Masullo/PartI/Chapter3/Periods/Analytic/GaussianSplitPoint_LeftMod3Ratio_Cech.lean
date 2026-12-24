module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_DegreeZero
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Cech_Imports

/-!
# Gaussian c5: the degree-0 q-site classes through the enlarged Čech complex

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BS Theorem 17.2; BMS Proposition 9.14.

Everything is stated for a general `c : Cyclo l` with `hl : l.val = 3` (the Gaussian algebra
`ℤ[1/2][i]` needs `2` invertible) and a general enlarged parameter
`s : Set.Ici (Gaussian.frame.completedUnits (.period c))`; the hypothesis that `l` is not a unit
in the completed Kummer ring is a theorem argument (`Gaussian.nonunit c hl s` supplies it).

* `gaussianChain x`, `qSiteMorph_directContinuous`: the degree-0 q-site class `qSiteMorph x` of
  `x : ℤ[1/2][i]` restricts, on the continuous cochains of the enlarged Gaussian frame, to the
  augmentation of the cone of values `qTestLift (powerTest n) x` (`gaussianChain_zero` computes it
  in degree `0`).
* `gaussianDiffChain I`, `qSiteMorph_diff_direct`: the same for the difference
  `qSiteMorph z - I · qSiteMorph 1`.
* `exists_global_witt_z`: the degree-0 Witt evaluation of `z` on the base of the cover extends to
  a global section `s_z` of the analytic period module of `affineGeneric c Gaussian.algebra`, with
  `s_z * s_z = -1` in the Witt ring on every pro-étale object (`periodModuleWitt`).
* `globalOneSection`, `globalDiffSection s_z I` (`r ↦ r • s_z - (I r) • 1`) and
  `globalDiffSection_eval`: the latter restricts on the base of the cover to the Witt evaluation of
  `gaussianDiffChain I`.
* `qSiteMorph_diff_localized`: for BS Theorem 17.2 data `a`, the difference
  `qSiteMorph z - I · qSiteMorph 1`, sent through `a` after inverting `μ`, is the derived
  global-sections unit of `globalDiffSection s_z I` followed by the derived completion unit and
  transport to the smooth model, up to an explicit isomorphism of sources
  (`PrismaticAOmegaComparisonData.localized_comp_single`).

Not done here: evaluating the two affine classes after `wittPullback` at a split point
(`affineSplitPull_ratio_of_data` in the downstream leaf).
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

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)

section CompositionHelpers

private theorem cechLegs {C : Type*} [Category C] {A B C' D E : C} {a : A ⟶ B} {n : B ⟶ C'}
    {i' : C' ⟶ E} {i : B ⟶ D} {m : D ⟶ E} {κ : A ⟶ D} {κ' : A ⟶ E} {a' : A ⟶ C'}
    (h1 : n ≫ i' = i ≫ m) (h2 : a ≫ i = κ) (h3 : κ ≫ m = κ') (h4 : a' ≫ i' = κ') :
    (a ≫ n) ≫ i' = a' ≫ i' := by
  rw [Category.assoc, h1, ← Category.assoc, h2, h3, h4]

private theorem cechInvComp {C : Type*} [Category C] {X Y Z W : C} (s : X ⟶ Y) [IsIso s]
    (t : Y ⟶ Z) (u : Z ⟶ W) : (asIso s).inv ≫ (s ≫ t) ≫ u = t ≫ u := by
  simp only [asIso_inv, Category.assoc, IsIso.inv_hom_id_assoc]

private theorem cechMain {C : Type*} [Category C] {A B C' D G H Z : C} {nA : A ⟶ B}
    {inv : B ⟶ C'} {dC : C' ⟶ Z} {La : A ⟶ D} {NX : D ⟶ B} {T : B ⟶ G} {nTC : G ⟶ Z}
    {LN : D ⟶ H} {NY : H ⟶ G} {NYi : G ⟶ H} {LP : H ⟶ Z} {res : A ⟶ Z}
    (hA : La ≫ NX = nA) (h1 : inv ≫ dC = T ≫ nTC) (h3 : LN ≫ NY = NX ≫ T)
    (h4 : nTC = NYi ≫ LP) (hi : NY ≫ NYi = 𝟙 _) (hf : La ≫ LN ≫ LP = res) :
    (nA ≫ inv) ≫ dC = res := by
  rw [← hA, Category.assoc, Category.assoc, h1, ← Category.assoc NX, ← h3, h4, Category.assoc,
    ← Category.assoc NY, hi, Category.id_comp, hf]

private theorem cechFunctor {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y Z W : C}
    {a : X ⟶ Y} {n : Y ⟶ Z} {b : X ⟶ Z} {p : Z ⟶ W} (h : a ≫ n = b) :
    F.map a ≫ F.map n ≫ F.map p = F.map (b ≫ p) := by
  rw [← F.map_comp, ← F.map_comp, ← Category.assoc, h]

private theorem cechDiff {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X Y : C} {Q : D} (a b : F.obj X ⟶ Q) (m : X ⟶ X)
    (d : Q ⟶ F.obj Y) (fa fb : X ⟶ Y) (ha : a ≫ d = F.map fa) (hb : b ≫ d = F.map fb) :
    (a - F.map m ≫ b) ≫ d = F.map (fa - m ≫ fb) := by
  rw [Preadditive.sub_comp, Category.assoc, ha, hb, F.map_sub, F.map_comp]

end CompositionHelpers

section LiftAdditive

/-- `liftComplex W` is additive: it is extension by zero, localization and lifting of universes. -/
instance gaussianCechLiftComplexAdditive (W : Type) [CommRing W] :
    (NormalizedLimit.liftComplex W).Additive :=
  inferInstanceAs (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} W) ⋙
    DerivedCategory.Q) ⋙ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory).Additive)

end LiftAdditive

section CechGeneric

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  (s : Set.Ici (Gaussian.frame.completedUnits (.period c)))

local notation "E₃" => Gaussian.algebra
local notation "F₃" => Gaussian.frame
local notation "P₀" => framePolynomial (QBase.period c) Gaussian.frame
local notation "Wc" => QBase.ring (QBase.period c)
local notation "W₀" => WittVector (l : ℕ) (PreTilt 𝒪[Cyclo.C c] (l : ℕ))
local notation "X₃" => affineGeneric c Gaussian.algebra
local notation "hX₃" => affineGeneric_isLocallyNoetherianAnalytic c Gaussian.algebra
local notation "M₃" => analyticPeriodModule c (affineGenericScalars c Gaussian.algebra)
  (affineGeneric_isLocallyNoetherianAnalytic c Gaussian.algebra)
local notation "R₃" => (ULift (Ainf c) : Type 1)
local notation "Wt₃" => WittVector (l : ℕ)
  (PreTilt (Completed c (coeff c Gaussian.frame) (periodUnits c Gaussian.frame s)) (l : ℕ))
local notation "V₃" => continuousCochains c (coeff c Gaussian.frame) (periodUnits c Gaussian.frame s)

/-- Paper: Complete I.3.5.3.1, p. 102. The degree-0 chain map into the continuous cochains of
the enlarged Gaussian frame given by `x : ℤ[1/2][i]`: the augmentation of the cone of values
`qTestLift (powerTest n) x` on the geometric Witt tests, followed by the continuous coordinates. -/
def gaussianChain (hl : l.val = 3)
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (x : GaussA) :
    (CochainComplex.single₀ (ModuleCat.{0} W₀)).obj (ModuleCat.of W₀ W₀) ⟶ V₃ :=
  NormalizedLimit.augment (qTestLiftConeOf c hl (tests c F₃ s) x) ≫
    NormalizedLimit.inclusion _ ≫ powerComplex c F₃ s

private theorem gaussian_augment_comparison (hl : l.val = 3)
    [SmallEnvelopes (.period c) E₃ P₀]
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (x : GaussA) :
    NormalizedLimit.augment (qTestLiftConeOf c hl (SmallEnvelopes.tests (.period c) E₃ P₀) x) ≫
        NormalizedLimit.normMap (nerveModulesMap (IntegralQPeriod.comparison c F₃ s)) =
      NormalizedLimit.augment (qTestLiftConeOf c hl (tests c F₃ s) x) := by
  have hlegs : (qTestLiftConeOf c hl (SmallEnvelopes.tests (.period c) E₃ P₀) x).π.app ⦋0⦌ ≫
      (nerveModulesMap (IntegralQPeriod.comparison c F₃ s)).app ⦋0⦌ =
      (qTestLiftConeOf c hl (tests c F₃ s) x).π.app ⦋0⦌ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hn := RingHom.congr_fun
      (qTestLift_natural c hl ((IntegralQPeriod.evaluation c F₃ s).app ⦋0⦌)) x
    rw [RingHom.comp_apply] at hn
    erw [qTestLiftConeOf_π_app, qTestLiftConeOf_π_app, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one,
      LinearMap.toSpanSingleton_apply_one]
    exact hn
  have hinc : (NormalizedLimit.normMap (nerveModulesMap (IntegralQPeriod.comparison c F₃ s))).f 0 ≫
      (NormalizedLimit.inclusion _).f 0 =
      (NormalizedLimit.inclusion _).f 0 ≫
        (nerveModulesMap (IntegralQPeriod.comparison c F₃ s)).app ⦋0⦌ := by
    rfl
  have key := cechLegs hinc (NormalizedLimit.augment_f _) hlegs
    (NormalizedLimit.augment_f (qTestLiftConeOf c hl (tests c F₃ s) x))
  apply HomologicalComplex.from_single_hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  exact ConcreteCategory.congr_hom key r

/-- Paper: Complete I.3.5.3.1, p. 102. The degree-0 q-site class `qSiteMorph x` restricted to
the continuous cochains of the enlarged Gaussian frame is the chain map `gaussianChain x`. -/
theorem qSiteMorph_directContinuous (hl : l.val = 3)
    [SmallEnvelopes (.period c) E₃ P₀] [IsIso (smallRes (.period c) E₃ P₀)]
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (x : GaussA) :
    qSiteMorph c hl x ≫ directContinuous c F₃ s =
      (NormalizedLimit.liftComplex W₀).map (gaussianChain c s hl x) := by
  have h1 : (asIso (smallRes (.period c) E₃ P₀)).inv ≫ directContinuous c F₃ s =
      nerveTotalMap (IntegralQPeriod.comparison c F₃ s) ≫ nerveToContinuous c F₃ s :=
    (congrArg (fun t => (asIso (smallRes (.period c) E₃ P₀)).inv ≫ t ≫ nerveToContinuous c F₃ s)
      (toNerve_fac c F₃ s)).symm.trans (cechInvComp _ _ _)
  exact cechMain (normalizationLimit_augmentation (smallNerve (.period c) E₃ P₀)
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (.period c) E₃ P₀) x)) h1
    (normalizationLimit_natural (IntegralQPeriod.comparison c F₃ s))
    (nerveToContinuous_eq c F₃ s) (normalizationLimit _).hom_inv_id
    (cechFunctor (NormalizedLimit.liftComplex W₀) (gaussian_augment_comparison c s hl x))

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The difference chain `z - I · 1` into the continuous
cochains of the enlarged Gaussian frame. -/
def gaussianDiffChain (hl : l.val = 3)
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (I : W₀) :
    (CochainComplex.single₀ (ModuleCat.{0} W₀)).obj (ModuleCat.of W₀ W₀) ⟶ V₃ :=
  gaussianChain c s hl gaussZ -
    (CochainComplex.single₀ (ModuleCat.{0} W₀)).map (I • 𝟙 (ModuleCat.of W₀ W₀)) ≫
      gaussianChain c s hl 1


/-- Paper: Complete I.3.5.3.2 c5, p. 104. The difference `qSiteMorph z - I · qSiteMorph 1` of the
degree-0 q-site classes restricts, on the continuous cochains of the enlarged Gaussian frame, to
the difference chain `gaussianDiffChain I`. -/
theorem qSiteMorph_diff_direct (hl : l.val = 3)
    [SmallEnvelopes (.period c) E₃ P₀] [IsIso (smallRes (.period c) E₃ P₀)]
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (I : Wc) :
    (qSiteMorph c hl gaussZ -
        (NormalizedLimit.liftComplex Wc).map
          ((CochainComplex.single₀ (ModuleCat.{0} Wc)).map (I • 𝟙 (ModuleCat.of Wc Wc))) ≫
          qSiteMorph c hl 1) ≫ directContinuous c F₃ s =
      (NormalizedLimit.liftComplex W₀).map (gaussianDiffChain c s hl I) :=
  cechDiff (NormalizedLimit.liftComplex W₀) (qSiteMorph c hl gaussZ) (qSiteMorph c hl 1)
    ((CochainComplex.single₀ (ModuleCat.{0} W₀)).map (@id W₀ I • 𝟙 (ModuleCat.of W₀ W₀)))
    (directContinuous c F₃ s) _ _ (qSiteMorph_directContinuous c s hl gaussZ)
    (qSiteMorph_directContinuous c s hl 1)

/-- A section of the analytic period module of `affineGeneric c Gaussian.algebra`, read in the
Witt ring `W(𝒪^♭)` of the same pro-étale object (the period module is the underlying module of
the Witt sheaf). -/
@[expose] def periodModuleWitt (U : (AnalyticProEtale X₃ hX₃)ᵒᵖ) (m : (M₃).obj.obj U) :
    (analyticWitt hX₃ (l : ℕ)).obj.obj U :=
  m

/-- A Witt section, read as a section of the analytic period module (inverse of
`periodModuleWitt`). -/
@[expose] def wittPeriodModule (U : (AnalyticProEtale X₃ hX₃)ᵒᵖ)
    (a : (analyticWitt hX₃ (l : ℕ)).obj.obj U) : (M₃).obj.obj U :=
  a

/-- `wittPeriodModule` is additive for differences. -/
theorem wittPeriodModule_sub (U : (AnalyticProEtale X₃ hX₃)ᵒᵖ)
    (a b : (analyticWitt hX₃ (l : ℕ)).obj.obj U) :
    wittPeriodModule c U (a - b) = wittPeriodModule c U a - wittPeriodModule c U b := by
  rfl

/-- The Witt reading `periodModuleWitt` is additive. -/
theorem periodModuleWitt_add (U : (AnalyticProEtale X₃ hX₃)ᵒᵖ) (m m' : (M₃).obj.obj U) :
    periodModuleWitt c U (m + m') = periodModuleWitt c U m + periodModuleWitt c U m' := by
  rfl

/-- Restriction maps of the period module are the restriction maps of the Witt sheaf. -/
theorem periodModuleWitt_map {U V : (AnalyticProEtale X₃ hX₃)ᵒᵖ} (f : U ⟶ V) (m : (M₃).obj.obj U) :
    periodModuleWitt c V (((M₃).obj.map f).hom m) =
      ((analyticWitt hX₃ (l : ℕ)).obj.map f).hom (periodModuleWitt c U m) := by
  rfl

/-- The degree-0 component of `gaussianChain x` sends `1` to the edge values of
`qTestLift (powerTest 0) x`. -/
theorem gaussianChain_zero (hl : l.val = 3)
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (x : GaussA) :
    ((gaussianChain c s hl x).f 0).hom (1 : W₀) =
      edgeValues c F₃ s 0 (qTestLift c hl (powerTest c F₃ s 0) x) := by
  have h : (gaussianChain c s hl x).f 0 =
      (qTestLiftConeOf c hl (tests c F₃ s) x).π.app ⦋0⦌ ≫ powerLinear c F₃ s 0 := by
    change ((NormalizedLimit.augment (qTestLiftConeOf c hl (tests c F₃ s) x)).f 0 ≫
      (NormalizedLimit.inclusion _).f 0) ≫ (powerComplex c F₃ s).f 0 = _
    erw [NormalizedLimit.augment_f, powerComplex_f]
    rfl
  rw [h]
  change (powerLinear c F₃ s 0).hom (((qTestLiftConeOf c hl (tests c F₃ s) x).π.app ⦋0⦌).hom
    (1 : W₀)) = _
  rw [qTestLiftConeOf_π_app]
  have h1 : (ModuleCat.ofHom (LinearMap.toSpanSingleton Wc
      ((levelModules (coefficients (tests c F₃ s))).obj ⦋0⦌)
      (qTestLift c hl ((tests c F₃ s).obj ⦋0⦌) x))).hom (1 : Wc) =
      qTestLift c hl ((tests c F₃ s).obj ⦋0⦌) x :=
    LinearMap.toSpanSingleton_apply_one _ _ _
  exact (congrArg (fun v => (powerLinear c F₃ s 0).hom v) h1).trans
    (powerLinear_apply c F₃ s 0 _)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BMS Proposition 9.14. The Witt evaluation of `z` on the
base of the enlarged Gaussian cover extends to a global section `s_z` of the analytic period
module of `affineGeneric c Gaussian.algebra`, and `s_z² = -1` in the Witt ring on every
pro-étale object. -/
theorem exists_global_witt_z (hl : l.val = 3)
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    ∃ s_z : (limit (M₃).obj : ModuleCat.{1} R₃),
      (limit.π (M₃).obj (op (periodFibrePowers c F₃ s 0).Z)).hom s_z =
          cochainEvaluation c F₃ s 0 (((gaussianChain c s hl gaussZ).f 0).hom (1 : W₀)) ∧
      ∀ U : (AnalyticProEtale X₃ hX₃)ᵒᵖ,
        periodModuleWitt c U ((limit.π (M₃).obj U).hom s_z) *
          periodModuleWitt c U ((limit.π (M₃).obj U).hom s_z) = -1 := by
  letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let hC : PeriodCech.PreservesConstants c F₃ s :=
    PeriodCech.preservesConstants_of_integral c F₃ s (periodNormalization c F₃ s)
  let T := ModuleCat.of (Ainf c) (Ainf c)
  let α : (CochainComplex.single₀ (ModuleCat.{1} R₃)).obj ((largeMod (Ainf c)).obj T) ⟶
      PeriodCech.wittCech c F₃ s :=
    (HomologicalComplex.singleMapHomologicalComplex (largeMod (Ainf c)) (.up ℕ) 0).inv.app T ≫
      ((largeMod (Ainf c)).mapHomologicalComplex (.up ℕ)).map (gaussianChain c s hl gaussZ) ≫
      PeriodCech.toWittCech c F₃ s hC
  have hsm : ∀ r, (((HomologicalComplex.singleMapHomologicalComplex (largeMod (Ainf c)) (.up ℕ)
      0).inv.app T).f 0).hom r = r := fun r => by
    simp [HomologicalComplex.singleMapHomologicalComplex]
  have hα0 : (α.f 0).hom (ULift.up (1 : W₀)) =
      cochainEvaluation c F₃ s 0 (((gaussianChain c s hl gaussZ).f 0).hom (1 : W₀)) := by
    change ((PeriodCech.toWittCech c F₃ s hC).f 0).hom (((largeMod (Ainf c)).map
      ((gaussianChain c s hl gaussZ).f 0)).hom
      ((((HomologicalComplex.singleMapHomologicalComplex (largeMod (Ainf c)) (.up ℕ) 0).inv.app
        T).f 0).hom (ULift.up (1 : W₀)))) = _
    erw [hsm, PeriodCech.toWittCech_apply]
    rfl
  have hcyc : (((PeriodCech.cech (ProEtale.analyticTopology X₃ hX₃)
      (TiltedCech.periodDiagram c F₃ s) R₃).obj (M₃)).d 0 1).hom
      (cochainEvaluation c F₃ s 0 (((gaussianChain c s hl gaussZ).f 0).hom (1 : W₀))) = 0 := by
    rw [← hα0]
    have hcomm := ConcreteCategory.congr_hom (α.comm 0 1) (ULift.up (1 : W₀))
    have hd0 : ((CochainComplex.single₀ (ModuleCat.{1} R₃)).obj
        ((largeMod (Ainf c)).obj T)).d 0 1 = 0 :=
      (HomologicalComplex.isZero_single_obj_X _ _ _ 1 (by decide)).eq_of_tgt _ _
    rw [hd0, Limits.zero_comp] at hcomm
    exact hcomm
  obtain ⟨s_z, hs_z0, -⟩ :=
    existsUnique_global_of_cechCycle c F₃ s R₃ (M₃) _ hcyc
  refine ⟨s_z, hs_z0, ?_⟩
  let Z₀ : (AnalyticProEtale X₃ hX₃)ᵒᵖ := op (periodFibrePowers c F₃ s 0).Z
  let v : ∀ U : (AnalyticProEtale X₃ hX₃)ᵒᵖ, (analyticWitt hX₃ (l : ℕ)).obj.obj U :=
    fun U => periodModuleWitt c U ((limit.π (M₃).obj U).hom s_z)
  have hsq0 : v Z₀ * v Z₀ = -1 := by
    have hv : v Z₀ = cochainEvaluation c F₃ s 0
        (edgeValues c F₃ s 0 (qTestLift c hl (powerTest c F₃ s 0) gaussZ)) :=
      hs_z0.trans (congrArg _ (gaussianChain_zero c s hl gaussZ))
    rw [hv]
    letI : TopologicalSpace Wt₃ := weakTopology c (coeff c F₃) (periodUnits c F₃ s)
    letI : IsTopologicalRing Wt₃ := topologicalWitt c (coeff c F₃) (periodUnits c F₃ s)
    haveI := periodNerve_nonunit c F₃ s 0
    have h : cochainEvaluation c F₃ s 0
          (edgeValues c F₃ s 0 (qTestLift c hl (powerTest c F₃ s 0) gaussZ)) *
        cochainEvaluation c F₃ s 0
          (edgeValues c F₃ s 0 (qTestLift c hl (powerTest c F₃ s 0) gaussZ)) = -1 := by
      have hq : qTestLift c hl (powerTest c F₃ s 0) gaussZ *
          qTestLift c hl (powerTest c F₃ s 0) gaussZ = -1 :=
        (map_mul (qTestLift c hl (powerTest c F₃ s 0)) _ _).symm.trans
          ((congrArg _ z_mul_z).trans ((map_neg _ _).trans (congrArg _ (map_one _))))
      have he : edgeValues c F₃ s 0 (qTestLift c hl (powerTest c F₃ s 0) gaussZ) *
          edgeValues c F₃ s 0 (qTestLift c hl (powerTest c F₃ s 0) gaussZ) = -1 :=
        (map_mul (edgeValues c F₃ s 0) _ _).symm.trans
          ((congrArg _ hq).trans ((map_neg _ _).trans (congrArg _ (map_one _))))
      exact (map_mul (cochainEvaluation c F₃ s 0) _ _).symm.trans
        ((congrArg _ he).trans ((map_neg _ _).trans (congrArg _ (map_one _))))
    exact h
  let w : ∀ U : (AnalyticProEtale X₃ hX₃)ᵒᵖ, (M₃).obj.obj U :=
    fun U => wittPeriodModule c U (v U * v U + 1)
  have hw : ∀ {U V : (AnalyticProEtale X₃ hX₃)ᵒᵖ} (f : U ⟶ V),
      ((M₃).obj.map f).hom (w U) = w V := by
    intro U V f
    have hπ : ((analyticWitt hX₃ (l : ℕ)).obj.map f).hom (v U) = v V :=
      (periodModuleWitt_map c f _).symm.trans
        (congrArg (periodModuleWitt c V) (ConcreteCategory.congr_hom (limit.w (M₃).obj f) s_z))
    have h : ((analyticWitt hX₃ (l : ℕ)).obj.map f).hom (v U * v U + 1) = v V * v V + 1 := by
      rw [map_add, map_mul, map_one, hπ]
    exact h
  let κ : Cone (M₃).obj :=
    { pt := ModuleCat.of R₃ R₃
      π :=
        { app := fun U => ModuleCat.ofHom (LinearMap.toSpanSingleton R₃ ((M₃).obj.obj U) (w U))
          naturality := fun {U V} f => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext_ring
            erw [Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one,
              LinearMap.toSpanSingleton_apply_one]
            exact (hw f).symm } }
  let s₂ : (limit (M₃).obj : ModuleCat.{1} R₃) := (limit.lift (M₃).obj κ).hom (1 : R₃)
  have hs₂ : ∀ U, (limit.π (M₃).obj U).hom s₂ = w U := by
    intro U
    have h := ConcreteCategory.congr_hom (limit.lift_π κ U) (1 : R₃)
    exact h.trans (one_smul R₃ (w U))
  have hs₂0 : (limit.π (M₃).obj Z₀).hom s₂ = 0 := by
    rw [hs₂]
    have h : v Z₀ * v Z₀ + 1 = 0 := by rw [hsq0, neg_add_cancel]
    exact h
  obtain ⟨x₀, -, huniq⟩ := existsUnique_global_of_cechCycle c F₃ s R₃ (M₃) 0 (map_zero _)
  have hs₂_eq : s₂ = 0 := (huniq s₂ hs₂0).trans (huniq 0 (map_zero _)).symm
  intro U
  have hU := hs₂ U
  rw [hs₂_eq, map_zero] at hU
  have hU' : v U * v U + 1 = 0 := hU.symm
  exact eq_neg_of_add_eq_zero_left hU'

/-- The cone of constant sections `1` of the analytic period module. -/
def globalOneCone : Cone (M₃).obj where
  pt := ModuleCat.of R₃ R₃
  π :=
    { app := fun U => ModuleCat.ofHom
        (LinearMap.toSpanSingleton R₃ ((M₃).obj.obj U) (wittPeriodModule c U 1))
      naturality := fun {U V} f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        erw [Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one,
          LinearMap.toSpanSingleton_apply_one]
        exact (map_one ((analyticWitt hX₃ (l : ℕ)).obj.map f).hom).symm }

/-- Paper: BMS Proposition 9.14. The constant global section `1` of the analytic period module of
`affineGeneric c Gaussian.algebra`, as a map out of the lifted period ring. -/
def globalOneSection :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    ModuleCat.of R₃ R₃ ⟶ limit (M₃).obj :=
  letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  limit.lift (M₃).obj (globalOneCone c)

/-- The restrictions of `globalOneSection` are the constants `r • 1`. -/
theorem globalOneSection_π (U : (AnalyticProEtale X₃ hX₃)ᵒᵖ) (r : R₃) :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    (limit.π (M₃).obj U).hom ((globalOneSection c).hom r) = r • wittPeriodModule c U 1 := by
  letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  exact ConcreteCategory.congr_hom (limit.lift_π (globalOneCone c) U) r

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BMS Proposition 9.14. The global section map
`r ↦ r • s_z - (I r) • 1` of the analytic period module. -/
def globalDiffSection
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : W₀) :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    ModuleCat.of R₃ R₃ ⟶ limit (M₃).obj :=
  letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  ModuleCat.ofHom (LinearMap.toSpanSingleton R₃ (↑(limit (M₃).obj : ModuleCat.{1} R₃)) s_z) -
    ((⟨I⟩ : R₃) • 𝟙 (ModuleCat.of R₃ R₃)) ≫ globalOneSection c

/-- Defining formula of `globalDiffSection` (additive, task 2504). -/
theorem globalDiffSection_def
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : W₀) :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    globalDiffSection c s_z I =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R₃ (↑(limit (M₃).obj : ModuleCat.{1} R₃)) s_z) -
        ((⟨I⟩ : R₃) • 𝟙 (ModuleCat.of R₃ R₃)) ≫ globalOneSection c := by
  rfl

private theorem cochainEvaluation_smul
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))]
    (y : W₀) (x : (V₃).X 0) :
    wittPeriodModule c (op (periodFibrePowers c F₃ s 0).Z) (cochainEvaluation c F₃ s 0 (y • x)) =
      (⟨y⟩ : R₃) • wittPeriodModule c (op (periodFibrePowers c F₃ s 0).Z)
        (cochainEvaluation c F₃ s 0 x) := by
  let hC : PeriodCech.PreservesConstants c F₃ s :=
    PeriodCech.preservesConstants_of_integral c F₃ s (periodNormalization c F₃ s)
  have h := ((PeriodCech.toWittCech c F₃ s hC).f 0).hom.map_smul (⟨y⟩ : R₃) (ULift.up x)
  exact (PeriodCech.toWittCech_apply c F₃ s hC 0 (y • x)).symm.trans
    (h.trans (congrArg _ (PeriodCech.toWittCech_apply c F₃ s hC 0 x)))

private theorem gaussianChain_apply (hl : l.val = 3)
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (x : GaussA) (y : W₀) :
    ((gaussianChain c s hl x).f 0).hom y = y • ((gaussianChain c s hl x).f 0).hom (1 : W₀) := by
  rw [← map_smul, smul_eq_mul, mul_one]

private theorem gaussianDiffChain_apply (hl : l.val = 3)
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))] (I y : W₀) :
    ((gaussianDiffChain c s hl I).f 0).hom y =
      ((gaussianChain c s hl gaussZ).f 0).hom y - ((gaussianChain c s hl 1).f 0).hom (I * y) := by
  change ((gaussianChain c s hl gaussZ).f 0 -
      ((CochainComplex.single₀ (ModuleCat.{0} W₀)).map (I • 𝟙 (ModuleCat.of W₀ W₀))).f 0 ≫
        (gaussianChain c s hl 1).f 0).hom y = _
  erw [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    CochainComplex.single₀_map_f_zero]
  rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BMS Proposition 9.14. If `s_z` restricts on the base of
the enlarged Gaussian cover to the Witt evaluation of `z`, then `globalDiffSection s_z I` restricts
there to the degree-0 Witt evaluation of the difference chain `gaussianDiffChain I`. -/
theorem globalDiffSection_eval (hl : l.val = 3)
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))]
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃))
    (hs_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit.π (M₃).obj (op (periodFibrePowers c F₃ s 0).Z)).hom s_z =
        cochainEvaluation c F₃ s 0 (((gaussianChain c s hl gaussZ).f 0).hom (1 : W₀)))
    (I y : W₀) :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    (limit.π (M₃).obj (op (periodFibrePowers c F₃ s 0).Z)).hom
        ((globalDiffSection c s_z I).hom (⟨y⟩ : R₃)) =
      cochainEvaluation c F₃ s 0 (((gaussianDiffChain c s hl I).f 0).hom y) := by
  letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let Z₀ : (AnalyticProEtale X₃ hX₃)ᵒᵖ := op (periodFibrePowers c F₃ s 0).Z
  have hL : (limit.π (M₃).obj Z₀).hom ((globalDiffSection c s_z I).hom (⟨y⟩ : R₃)) =
      (⟨y⟩ : R₃) • (limit.π (M₃).obj Z₀).hom s_z -
        ((⟨I⟩ : R₃) * ⟨y⟩) • wittPeriodModule c Z₀ 1 := by
    change (limit.π (M₃).obj Z₀).hom
        ((LinearMap.toSpanSingleton R₃ (↑(limit (M₃).obj : ModuleCat.{1} R₃)) s_z) ⟨y⟩ -
          (globalOneSection c).hom ((⟨I⟩ : R₃) • (⟨y⟩ : R₃))) = _
    rw [map_sub, LinearMap.toSpanSingleton_apply, map_smul, globalOneSection_π, smul_eq_mul]
  letI : TopologicalSpace Wt₃ := weakTopology c (coeff c F₃) (periodUnits c F₃ s)
  letI : IsTopologicalRing Wt₃ := topologicalWitt c (coeff c F₃) (periodUnits c F₃ s)
  haveI := periodNerve_nonunit c F₃ s 0
  have h1 : wittPeriodModule c Z₀ (cochainEvaluation c F₃ s 0
      (((gaussianChain c s hl 1).f 0).hom (1 : W₀))) = wittPeriodModule c Z₀ 1 := by
    rw [gaussianChain_zero, map_one]
    exact congrArg (wittPeriodModule c Z₀) ((congrArg (cochainEvaluation c F₃ s 0)
      (map_one (edgeValues c F₃ s 0))).trans (map_one (cochainEvaluation c F₃ s 0)))
  have hz : wittPeriodModule c Z₀ (cochainEvaluation c F₃ s 0
      (((gaussianChain c s hl gaussZ).f 0).hom (1 : W₀))) = (limit.π (M₃).obj Z₀).hom s_z :=
    hs_z.symm
  rw [hL, gaussianDiffChain_apply, gaussianChain_apply c s hl gaussZ y,
    gaussianChain_apply c s hl 1 (I * y)]
  refine Eq.trans ?_ ((congrArg (wittPeriodModule c Z₀) (map_sub (cochainEvaluation c F₃ s 0)
    (y • ((gaussianChain c s hl gaussZ).f 0).hom (1 : W₀))
    ((I * y) • ((gaussianChain c s hl 1).f 0).hom (1 : W₀)))).trans
    (wittPeriodModule_sub c Z₀ _ _)).symm
  refine Eq.trans ?_ (congrArg₂ (· - ·) (cochainEvaluation_smul c s y _)
    (cochainEvaluation_smul c s (I * y) _)).symm
  rw [h1, hz]
  rfl

/-- The lifted unit module `largeMod (Ainf c) (Ainf c)` is the lifted period ring itself. -/
def liftedUnitIso : (largeMod (Ainf c)).obj (ModuleCat.of (Ainf c) (Ainf c)) ≅ ModuleCat.of R₃ R₃ :=
  Iso.refl _

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2; BMS Proposition 9.14. For comparison
data `a` as in BS Theorem 17.2 and a global section `s_z` of the analytic period module lifting the
Witt evaluation of `z` on the base of the enlarged Gaussian cover, the difference
`qSiteMorph z - I · qSiteMorph 1` is sent by `a`, after inverting `μ` and the localized
formal-to-pro-étale identification, to the derived global-sections unit of the global section
`s_z - I · 1` followed by the derived completion unit and transport to the smooth model, up to an
explicit isomorphism of sources. -/
theorem qSiteMorph_diff_localized (hl : l.val = 3)
    [SmallEnvelopes (.period c) E₃ P₀] [IsIso (smallRes (.period c) E₃ P₀)]
    [Fact ¬IsUnit (l.val : Completed c (coeff c F₃) (periodUnits c F₃ s))]
    (a : PrismaticAOmegaComparisonData c) (I : Wc)
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃))
    (hs_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit.π (M₃).obj (op (periodFibrePowers c F₃ s 0).Z)).hom s_z =
        cochainEvaluation c F₃ s 0 (((gaussianChain c s hl gaussZ).f 0).hom (1 : W₀))) :
    ∃ src : (NormalizedLimit.liftComplex (Ainf c)).obj
        ((CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj (ModuleCat.of (Ainf c) (Ainf c))) ≅
        (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{1} R₃) 0).obj (ModuleCat.of R₃ R₃)),
      (invertMu (periodMu c)).map ((qSiteMorph c hl gaussZ -
          (NormalizedLimit.liftComplex Wc).map
            ((CochainComplex.single₀ (ModuleCat.{0} Wc)).map (I • 𝟙 (ModuleCat.of Wc Wc))) ≫
            qSiteMorph c hl 1) ≫ (a.iso E₃).hom) ≫ (formalToProEtaleLocalized c E₃).hom =
        (invertMu (periodMu c)).map (src.hom ≫
          (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
            (PeriodCech.globalSectionsUnit c R₃ (M₃) (globalDiffSection c s_z I) ≫
              FixedCech.completeToModel c E₃)) :=
  PrismaticAOmegaComparisonData.localized_comp_single c F₃ s a (ModuleCat.of (Ainf c) (Ainf c))
    (ModuleCat.of R₃ R₃) (liftedUnitIso c) (gaussianDiffChain c s hl I) _
    (qSiteMorph_diff_direct c s hl I) (globalDiffSection c s_z I)
    (fun y => globalDiffSection_eval c s hl s_z hs_z I y)

end CechGeneric

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
