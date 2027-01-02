module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Inflation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Formal

/-!
# From the completed units to the canonical Čech comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluate the integral arrow on any finite enlargement. Refinement recovers the canonical arrow of the fixed tower without localizing the derived category.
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

variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [d₀ : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
local notation "M" => smoothModel c E
local notation "g₀" => canonicalFixedFrameCechArrow c E F
local notation "a₀" => NatTrans.app (Iso.hom (taylorQ c)) E

theorem fixed_continuous :
    (a₀) ≫ toContinuousEta c F s =
      (fixedEta c F).hom ≫ (LE).map (frameInflate c F s) := by
  let Z₀ := stabilize F
  refine (marked_continuous c F s Z₀).trans ?_
  erw [labelledEta_inflation, Category.assoc]
  exact congrArg ((fixedEta c F).hom ≫ ·)
    (((LE).map_comp (inflate c F) (toEnlargement c F s)).symm.trans
      (congrArg (LE).map (inflate_comp c F s)))

theorem fixed_augmentation :
    (a₀) ≫ toContinuousEta c F s ≫ (η).map (periodCechToModel c F s) =
      (fixedEta c F).hom ≫ (η).map (g₀) := by
  erw [← Category.assoc, fixed_continuous, Category.assoc]
  exact congrArg ((fixedEta c F).hom ≫ ·)
    (((η).map_comp ((Lat).map (frameInflate c F s)) (periodCechToModel c F s)).symm.trans
      (congrArg (η).map (Refinement.refinement c F s)))

theorem fixed_formal :
    (a₀) ≫ toFormal c F s =
      (fixedEta c F).hom ≫ (η).map (g₀) ≫ proEtaleToFormalSections c M := by
  unfold toFormal
  erw [← Category.assoc (toContinuousEta c F s), ← Category.assoc, fixed_augmentation,
    Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
