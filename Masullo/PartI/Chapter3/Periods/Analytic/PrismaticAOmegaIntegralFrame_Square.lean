module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLabelledChange_Marked
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedCompletion_Labelled
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedPasting_JacksonIso

/-!
# The integral square between the two towers

Paper: Complete I.3.5.3.1, pp. 102–103. Both sides of the completed Taylor comparison land in the décalage of the labelled Koszul complex. Only the small Jackson map is asserted to be an equivalence.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory DerivedCategory Masullo.ADI.Scholze
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit GlobalComparison IntegralLift
attribute [local instance] HasDerivedCategory.standard

open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open JacksonLog PeriodChart ToricPresentation PeriodChange
open IntegralSource FixedAssembly FixedCech IntegralQPeriod
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid
  nComplete nerve_nonunit perfectoid_nerve frameNerve_nonunit framePower_perfectoid labelledBase
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable (D : Stabilized F)
local notation "φ" => JacksonLog.fibre E
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => WittVector p.val (PreTilt 𝒪[c.C] p.val)
local notation "μ" => (WittVector.teichmuller p.val (Cyclo.ε c) - (1 : W₀))
local notation "η" => largeModuleLEta W₀ μ
local notation "Lat" => liftComplex W₀
local notation "e" => ComplexShape.embeddingUpNat
local notation "K" => towerKoszul c b V
local notation "leg" => towerCochainMap c b U
local notation "leg'" => towerCochainMap c b V
local notation "LE" => (Lat) ⋙ (η)

/-- Taylor sections to the small Koszul complex, integrally divided. -/
@[expose] def smallEta :=
  (taylorJacksonIso c F).hom ≫ raised μ (dividedJackson c F)

theorem smallEta_isIso : IsIso (smallEta c F) :=
  IsIso.comp_isIso' (taylorJacksonIso c F).isIso_hom
    (raised_isIso μ _ (dividedJackson_quasiIso c F))

theorem labelled_square :
    (taylorJacksonIso c F).hom ≫ raised μ (dividedLeft c F) =
      (labelledComparison c D.q E φ).hom ≫ raised μ (dividedRight c F D) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ (raisePair μ ((K).extend e)).hom) (divided_labelled c F D)

theorem left_factors :
    (taylorJacksonIso c F).hom ≫ raised μ (dividedLeft c F) =
      smallEta c F ≫ (LE).map (liftKoszul c F) :=
  (congrArg ((taylorJacksonIso c F).hom ≫ ·)
    (raised_post μ (dividedJackson c F) (liftKoszul c F))).trans
    (Category.assoc _ _ _).symm

theorem right_factors :
    (labelledComparison c D.q E φ).hom ≫ raised μ (dividedRight c F D) =
      labelledEta c F D ≫ (LE).map (leg') :=
  (congrArg ((labelledComparison c D.q E φ).hom ≫ ·)
    (raised_post μ (dividedBlocks c F D) (leg'))).trans
    (Category.assoc _ _ _).symm

theorem integral_square :
    smallEta c F ≫ (LE).map (liftKoszul c F) =
      labelledEta c F D ≫ (LE).map (leg') :=
  (left_factors c F).symm.trans ((labelled_square c F D).trans (right_factors c F D))
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
