module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Model
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodSiteEval

/-!
# Gaussian c5: `taylorQ` on the Gaussian period basis, reduced to the labelled period cochains

Paper: Complete, Theorem I.3.5.3.1, p. 102, and Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16.
Task 2506 (calibration fork 2, right half of `gaussianSingletonChain d ≫ taylorQ`).

* `gaussianPeriodBasis`: a `PeriodBasis` with `A = Gaussian.algebra` on the nose. It is a standard
  smooth period basis (`periodBasis_of_standardSmooth`; `ℤ[1/2][i]` is étale over `ℤ`) enlarged by
  graph equations (`period_graph_enlargement`) so that its first labels are the units `2, 1/2, z`
  of `Gaussian.frame` (`gaussianPeriodBasis_label`). Hence `taylorQ_app`/`taylorQ_restrict` compute
  `(taylorQ c).hom.app Gaussian.algebra` (`taylorQ_restrict_gaussian`).
* `gaussian_smallRes_present`: restriction to the small nerve of `gaussianPeriodBasis` factors
  through restriction to the frame nerve used by `qSiteMorph`, via the substitution
  `gaussianNerveSubst` (frame coordinates ↦ first labels).
* `qSiteMorph_smallRes_present`: `qSiteMorph x` restricted to the small nerve of
  `gaussianPeriodBasis` is the augmentation of the `qTestLift` cone of `x` on that nerve.
* `taylorQ_eval_iff_labelled`: for any map `y` into the completed Taylor sections and any
  endomorphism `m` of the unit source, `y ≫ taylorQ = m ≫ qSiteMorph x` iff
  `y ≫ labelledComparison = m ≫ toricAugmentation (gaussianBlockCone x)`, where
  `gaussianBlockCone x` is the `qTestLift` cone carried to the labelled period blocks by
  `blockNerveIso`. So the q-site side of the class equation is moved entirely onto
  `commonPeriodComparison` of `gaussianPeriodBasis`.

The degree-0 Taylor classes of `1` and `z` and their evaluation through `commonPeriodComparison`
are not constructed here (see the task report).
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.ChartSite
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open AOmega AOmega.GaussianSplit
open scoped NormedField Valued TensorProduct Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)

section Basis

/-- Paper: Complete I.3.5.3.2, p. 104. The Gaussian algebra `ℤ[1/2][i]` is étale, hence standard
smooth of relative dimension `0`, over `ℤ`. -/
theorem gaussian_isStandardSmooth : Algebra.IsStandardSmooth ℤ Gaussian.algebra.obj := by
  have h1 : (algebraMap ℤ B₂).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (((2 : ℕ+) : ℕ) : ℤ))
  have h2 : (algebraMap B₂ GaussA).Etale := RingHom.etale_algebraMap.mpr gaussian_etale_algebra
  have h : (algebraMap ℤ Gaussian.algebra.obj).Etale := by
    rw [RingHom.ext_int (algebraMap ℤ Gaussian.algebra.obj)
      ((algebraMap B₂ GaussA).comp (algebraMap ℤ B₂))]
    exact RingHom.Etale.stableUnderComposition _ _ h1 h2
  have : Algebra.Etale ℤ Gaussian.algebra.obj := RingHom.etale_algebraMap.mp h
  have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp this
  exact Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 0

local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "kU" => Gaussian.frame.units.card

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A period basis of the Gaussian algebra, which is
standard smooth over `ℤ` (`gaussian_isStandardSmooth`). -/
def gaussianBaseBasis : PeriodBasis :=
  (periodBasis_of_standardSmooth Gaussian.algebra gaussian_isStandardSmooth).choose

private theorem gaussianBaseBasis_A : gaussianBaseBasis.A = Gaussian.algebra :=
  (periodBasis_of_standardSmooth Gaussian.algebra gaussian_isStandardSmooth).choose_spec

/-- The special-fibre identification of `gaussianBaseBasis`, with target `Gaussian.algebra`. -/
def gaussianBaseEquiv : red(gaussianBaseBasis.R) ≃+* Gaussian.algebra.obj :=
  gaussianBaseBasis.φ.trans (PeriodLabels.smoothZIsoToRingEquiv (eqToIso gaussianBaseBasis_A))

/-- The residues of the frame units in the special fibre of `gaussianBaseBasis`. -/
def gaussianFrameResidue (i : Fin kU) : red(gaussianBaseBasis.R) :=
  gaussianBaseEquiv.symm (Gaussian.frame.units.equivFin.symm i).val.val

/-- Paper: Complete Theorem I.3.5.3.1, p. 102 (graph enlargement). The presentation of
`gaussianBaseBasis` can be enlarged by labels lifting the frame units. -/
theorem gaussian_enlargement :
    ∃ U : ToricPresentation (kU + gaussianBaseBasis.l) gaussianBaseBasis.R, Nonempty (Equations U) ∧
      (∀ j, U.ε (MvPolynomial.X (Fin.natAdd kU j)) = gaussianBaseBasis.V.ε (MvPolynomial.X j)) ∧
      ∀ i, Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (Fin.castAdd gaussianBaseBasis.l i))) =
        gaussianFrameResidue i :=
  period_graph_enlargement gaussianBaseBasis.q gaussianFrameResidue

/-- The toric presentation of `gaussianBaseBasis` enlarged by the frame units `2, 1/2, z`. -/
@[expose] def gaussianToric : ToricPresentation (kU + gaussianBaseBasis.l) gaussianBaseBasis.R :=
  gaussian_enlargement.choose

/-- The regular equations of `gaussianToric`. -/
@[expose] def gaussianEquations : Equations gaussianToric :=
  gaussian_enlargement.choose_spec.1.some

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. A period basis of the
Gaussian algebra `ℤ[1/2][i]` whose first labels are the units `2, 1/2, z` of `Gaussian.frame`
(empty étale coordinates), followed by the labels of a standard smooth period basis. Its smooth
algebra is `Gaussian.algebra` on the nose. -/
@[expose] def gaussianPeriodBasis : PeriodBasis where
  A := Gaussian.algebra
  R := gaussianBaseBasis.R
  l := kU + gaussianBaseBasis.l
  V := gaussianToric
  q := gaussianEquations
  φ := gaussianBaseEquiv

/-- The smooth algebra of `gaussianPeriodBasis` is `Gaussian.algebra` definitionally. -/
theorem gaussianPeriodBasis_A : gaussianPeriodBasis.A = Gaussian.algebra := rfl

/-- The first labels of `gaussianPeriodBasis` are the frame units. -/
theorem gaussianPeriodBasis_label (i : Fin kU) :
    periodLabel gaussianPeriodBasis.q gaussianPeriodBasis.A gaussianPeriodBasis.φ
        (Fin.castAdd gaussianBaseBasis.l i) =
      (Gaussian.frame.units.equivFin.symm i).val.val := by
  have h := gaussian_enlargement.choose_spec.2.2 i
  change gaussianBaseEquiv (Ideal.Quotient.mk _ (gaussianToric.ε (MvPolynomial.X _))) = _
  erw [h]
  exact gaussianBaseEquiv.apply_symm_apply _

end Basis

section NerveAugmentation

variable {D : Type} [CommRing D] {X Y : SimplexCategory ⥤ CommAlgCat.{0} D}

/-- Postcomposing the augmenting cone by a map of cosimplicial algebras (normalized form). -/
private theorem taylorQEval_augment_map (a : X ⟶ Y) (z : Cone (levelModules X)) :
    normalizedAugmentation X z ≫ liftNormalizedMap a =
      normalizedAugmentation Y ((Cone.postcompose (nerveModulesMap a)).obj z) := by
  unfold normalizedAugmentation liftNormalizedMap
  erw [← CategoryTheory.Functor.map_comp]
  apply congrArg (NormalizedLimit.liftComplex D).map
  apply HomologicalComplex.from_single_hom_ext
  let z' := (Cone.postcompose (nerveModulesMap a)).obj z
  change (NormalizedLimit.augment z ≫ NormalizedLimit.normMap (nerveModulesMap a)).f 0 =
    (NormalizedLimit.augment z').f 0
  have : Mono ((NormalizedLimit.inclusion (levelModules Y)).f 0) :=
    (ModuleCat.mono_iff_injective _).mpr
      (cosimplicialNormSubmodule _ 0).injective_subtype
  apply (cancel_mono ((NormalizedLimit.inclusion (levelModules Y)).f 0)).mp
  rw [NormalizedLimit.augment_f, HomologicalComplex.comp_f, Category.assoc]
  have e : (NormalizedLimit.normMap (nerveModulesMap a)).f 0 ≫
      (NormalizedLimit.inclusion (levelModules Y)).f 0 =
      (NormalizedLimit.inclusion (levelModules X)).f 0 ≫ (nerveModulesMap a).app ⦋0⦌ := by rfl
  erw [e, ← Category.assoc, NormalizedLimit.augment_f]
  rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102 (auxiliary). The derived augmentation of a cone
followed by the derived map of a morphism of cosimplicial algebras is the derived augmentation of
the postcomposed cone. -/
theorem nerveAugmentation_nerveTotalMap (a : X ⟶ Y) (z : Cone (levelModules X)) :
    nerveAugmentation X z ≫ nerveTotalMap a =
      nerveAugmentation Y ((Cone.postcompose (nerveModulesMap a)).obj z) := by
  rw [← normalizationLimit_augmentation, Category.assoc, ← normalizationLimit_natural,
    ← Category.assoc, taylorQEval_augment_map, normalizationLimit_augmentation]

/-- Augmentations of two cones with the same vertex and equal legs agree. -/
private theorem taylorQEval_aug_congr (pt : ModuleCat.{0} D)
    {π π' : (Functor.const SimplexCategory).obj pt ⟶ levelModules X} (h : π = π') :
    nerveAugmentation X ⟨pt, π⟩ = nerveAugmentation X ⟨pt, π'⟩ := by
  rw [h]

end NerveAugmentation

section Cancel

private theorem taylorQEval_cancel {C : Type*} [Category* C] {X Y Z T : C} (a : X ⟶ Z)
    (r : Y ⟶ Z) [IsIso r] (n : Z ⟶ T) : (a ≫ (asIso r).inv) ≫ r ≫ n = a ≫ n := by
  rw [asIso_inv, Category.assoc, IsIso.inv_hom_id_assoc]

end Cancel

section Substitution

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local notation "kU" => Gaussian.frame.units.card

local instance taylorQEvalNonunit : Fact ¬IsUnit (l.val : valuationRing c.C) := c.nonunit

local instance taylorQEvalComplete :
    IsAdicComplete (Ideal.span {(l.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "P₀" => framePolynomial (QBase.period c) Gaussian.frame
local notation "PG" => present c gaussianEquations Gaussian.algebra gaussianBaseEquiv

/-- The frame coordinates are the first coordinates of the presentation of
`gaussianPeriodBasis`. -/
theorem gaussianPeriodBasis_coord (i : Fin kU) :
    ((qTarget (QBase.period c)).map (𝟙 Gaussian.algebra)).hom
        ((P₀).coord (QBase.period c) Gaussian.algebra i) =
      (PG).coord (QBase.period c) Gaussian.algebra (Fin.castAdd gaussianBaseBasis.l i) := by
  rw [CategoryTheory.Functor.map_id]
  simp only [QPresentation.coord, present, framePolynomial]
  erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, gaussianPeriodBasis_label]
  rfl

attribute [local instance] chosenSmallEnvelopes

/-- The substitution of small envelope nerves from the frame presentation to the presentation of
`gaussianPeriodBasis`, sending the frame coordinates to the first labels. -/
@[expose] def gaussianNerveSubst
    [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)] :
    smallNerve (QBase.period c) Gaussian.algebra P₀ ⟶ smallNerve (QBase.period c) Gaussian.algebra PG :=
  smallNerveSubstitution (𝟙 Gaussian.algebra) (Fin.castAdd gaussianBaseBasis.l)
    (gaussianPeriodBasis_coord c)

/-- Paper: BS Remark 16.16, p. 113; Complete Theorem I.3.5.3.1, p. 102. Restriction to the small
nerve of `gaussianPeriodBasis` is restriction to the small nerve of the frame presentation followed
by the substitution `gaussianNerveSubst`. -/
theorem gaussian_smallRes_present
    [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)] :
    smallRes (QBase.period c) Gaussian.algebra PG =
      smallRes (QBase.period c) Gaussian.algebra P₀ ≫ nerveTotalMap (gaussianNerveSubst c) := by
  have h := smallRes_substitution (B := QBase.period c) (t := P₀) (s := PG) (𝟙 Gaussian.algebra)
    (Fin.castAdd gaussianBaseBasis.l) (gaussianPeriodBasis_coord c)
  rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- `qTestLift` does not see the restriction of the point along the identity. -/
private theorem qTestLift_pull_id (hl : l.val = 3)
    (E : ((qPoints (QBase.period c)).obj (op Gaussian.algebra)).Elements) :
    qTestLift c hl ((NatTrans.mapElements ((qPoints (QBase.period c)).map
      (𝟙 Gaussian.algebra).op)).obj E) = qTestLift c hl E := by
  refine (qTestLift_unique c hl E (qTestLift c hl ((NatTrans.mapElements ((qPoints
    (QBase.period c)).map (𝟙 Gaussian.algebra).op)).obj E)) fun x => ?_)
  refine (qTestLift_reduce c hl _ x).trans ?_
  have hpt : ((qPoints (QBase.period c)).map (𝟙 Gaussian.algebra).op).app E.1 E.2 = E.2 := by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (fun u => qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) u
    (integralInput (.period c) Gaussian.algebra x)) hpt

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The substitution `gaussianNerveSubst` carries the
`qTestLift` cone of `x` on the frame nerve to the `qTestLift` cone of `x` on the nerve of
`gaussianPeriodBasis` (equality of legs; the vertex is the period ring in both cases). -/
theorem qTestLiftConeOf_gaussianNerveSubst_π
    [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)] (hl : l.val = 3) (x : GaussA) :
    ((Cone.postcompose (nerveModulesMap (gaussianNerveSubst c))).obj
        (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra P₀) x)).π =
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x).π := by
  ext n : 2
  apply LinearMap.ext_ring
  let f := smallSubstitution (t := P₀) (s := PG) (𝟙 Gaussian.algebra)
    (Fin.castAdd gaussianBaseBasis.l) (gaussianPeriodBasis_coord c) n
  have hn := RingHom.congr_fun (qTestLift_natural c hl f) x
  rw [qTestLift_pull_id] at hn
  change ((nerveModulesMap (gaussianNerveSubst c)).app n).hom
      ((LinearMap.toSpanSingleton (QBase.period c).ring
        ((levelModules (IntegralQPeriod.coefficients
          (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra P₀))).obj n)
        (qTestLift c hl ((SmallEnvelopes.tests (QBase.period c) Gaussian.algebra P₀).obj n) x)) 1) =
    (LinearMap.toSpanSingleton (QBase.period c).ring
        ((levelModules (IntegralQPeriod.coefficients
          (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG))).obj n)
        (qTestLift c hl ((SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG).obj n) x)) 1
  erw [LinearMap.toSpanSingleton_apply_one, LinearMap.toSpanSingleton_apply_one]
  exact hn

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16. The q-site class `qSiteMorph x`,
restricted to the small nerve of `gaussianPeriodBasis`, is the derived augmentation of the
`qTestLift` cone of `x` on that nerve. -/
theorem qSiteMorph_smallRes_present
    [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)]
    [IsIso (smallRes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame))] (hl : l.val = 3) (x : GaussA) :
    qSiteMorph c hl x ≫ smallRes (QBase.period c) Gaussian.algebra PG =
      nerveAugmentation (smallNerve (QBase.period c) Gaussian.algebra PG)
        (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x) := by
  rw [gaussian_smallRes_present]
  refine (taylorQEval_cancel _ _ _).trans ?_
  exact (nerveAugmentation_nerveTotalMap _ _).trans
    (taylorQEval_aug_congr _ (qTestLiftConeOf_gaussianNerveSubst_π c hl x))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The `qTestLift` cone of `x`
on the small nerve of `gaussianPeriodBasis`, carried back to the labelled period blocks
`cech gaussianEquations ⋙ period` by the block isomorphism `blockNerveIso`. -/
@[expose] def gaussianBlockCone (hl : l.val = 3) (x : GaussA) :
    Cone (levelModules (cech gaussianEquations ⋙ period l c.C c.ε c.roots)) :=
  (Cone.postcompose (nerveModulesMap (blockNerveIso c gaussianEquations Gaussian.algebra
    gaussianBaseEquiv).inv)).obj
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x)

/-- The block isomorphism carries `gaussianBlockCone` back to the `qTestLift` cone (legs). -/
theorem gaussianBlockCone_postcompose_π (hl : l.val = 3) (x : GaussA) :
    ((Cone.postcompose (nerveModulesMap (blockNerveIso c gaussianEquations Gaussian.algebra
      gaussianBaseEquiv).hom)).obj (gaussianBlockCone c hl x)).π =
      (qTestLiftConeOf c hl (SmallEnvelopes.tests (QBase.period c) Gaussian.algebra PG) x).π := by
  have e : nerveModulesMap (blockNerveIso c gaussianEquations Gaussian.algebra
      gaussianBaseEquiv).inv ≫ nerveModulesMap (blockNerveIso c gaussianEquations
        Gaussian.algebra gaussianBaseEquiv).hom = 𝟙 _ := by
    unfold nerveModulesMap
    exact (Functor.whiskerRight_comp _ _ _).symm.trans
      ((congrArg (fun a => Functor.whiskerRight a _) (Iso.inv_hom_id _)).trans
        (Functor.whiskerRight_id' _))
  exact (Category.assoc _ _ _).trans ((congrArg _ e).trans (Category.comp_id _))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102 (`taylorQ_restrict` on `gaussianPeriodBasis`). -/
theorem taylorQ_restrict_gaussian :
    (taylorQ c).hom.app Gaussian.algebra ≫ smallRes (QBase.period c) Gaussian.algebra PG =
      (labelledComparison c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom ≫
        (labelledN c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom :=
  taylorQ_restrict c gaussianPeriodBasis

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16.
Reduction of the right half of the Gaussian degree-0 calibration to the labelled period
cochains. For every map `y` from the unit complex to the completed Taylor sections of
`Gaussian.algebra` and every endomorphism `m` of the unit complex (e.g. a scalar), `taylorQ`
sends `y` to `m ≫ qSiteMorph x` iff the labelled comparison `labelledComparison` of
`gaussianPeriodBasis` sends `y` to `m` followed by the toric augmentation of the period-block
cone `gaussianBlockCone x`. -/
theorem taylorQ_eval_iff_labelled
    [SmallEnvelopes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame)]
    [IsIso (smallRes (QBase.period c) Gaussian.algebra
      (framePolynomial (QBase.period c) Gaussian.frame))] (hl : l.val = 3) (x : GaussA)
    (y : (NormalizedLimit.liftComplex (QBase.period c).ring).obj
        ((CochainComplex.single₀ (ModuleCat.{0} (QBase.period c).ring)).obj
          (ModuleCat.of (QBase.period c).ring (QBase.period c).ring)) ⟶
      (taylorOverPeriod c).obj Gaussian.algebra)
    (m : (NormalizedLimit.liftComplex (QBase.period c).ring).obj
        ((CochainComplex.single₀ (ModuleCat.{0} (QBase.period c).ring)).obj
          (ModuleCat.of (QBase.period c).ring (QBase.period c).ring)) ⟶
      (NormalizedLimit.liftComplex (QBase.period c).ring).obj
        ((CochainComplex.single₀ (ModuleCat.{0} (QBase.period c).ring)).obj
          (ModuleCat.of (QBase.period c).ring (QBase.period c).ring))) :
    y ≫ (taylorQ c).hom.app Gaussian.algebra = m ≫ qSiteMorph c hl x ↔
      y ≫ (labelledComparison c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom =
        m ≫ toricAugmentation (period l c.C c.ε c.roots) (cech gaussianEquations)
          (gaussianBlockCone c hl x) := by
  have : IsIso (smallRes (QBase.period c) Gaussian.algebra PG) :=
    smallRes_isIso_period c Gaussian.algebra PG
  have hR : m ≫ qSiteMorph c hl x ≫ smallRes (QBase.period c) Gaussian.algebra PG =
      (m ≫ toricAugmentation (period l c.C c.ε c.roots) (cech gaussianEquations)
        (gaussianBlockCone c hl x)) ≫
        (labelledN c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom := by
    rw [qSiteMorph_smallRes_present]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (m ≫ ·) ?_
    exact ((labelledN_augmentation c gaussianEquations Gaussian.algebra gaussianBaseEquiv _).trans
      (taylorQEval_aug_congr _ (gaussianBlockCone_postcompose_π c hl x))).symm
  constructor
  · intro h
    apply (cancel_mono (labelledN c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom).mp
    have h' := congrArg (· ≫ smallRes (QBase.period c) Gaussian.algebra PG) h
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (y ≫ ·) (taylorQ_restrict_gaussian c)).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact h'.trans ((Category.assoc _ _ _).trans hR)
  · intro h
    apply (cancel_mono (smallRes (QBase.period c) Gaussian.algebra PG)).mp
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (y ≫ ·) (taylorQ_restrict_gaussian c)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (labelledN c gaussianEquations Gaussian.algebra
      gaussianBaseEquiv).hom) h).trans ?_
    exact hR.symm.trans (Category.assoc _ _ _).symm

end Substitution

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
