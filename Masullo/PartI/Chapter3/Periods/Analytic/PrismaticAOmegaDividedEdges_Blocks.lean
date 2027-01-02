module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedEdges_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodMap
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedPasting_Lift

/-!
# The divided labelled Čech edge

Paper: Complete I.3.5.3.1, pp. 102–103. On the normalized small envelope we divide the labelled evaluation. Precomposing by the specified isomorphism of the period blocks gives the divided map with exactly the printed source.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison IntegralSource FixedCech
open scoped NormedField Valued Simplicial TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid wNerve rNerve labelledBase
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => Ainf c
local notation "Qb" => QBase.period c
local notation "CC" => continuousCochains c b V
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve
open Masullo.ADI.Scholze Hab.PeriodNormalization Hab.TaylorBaseChange
attribute [local instance] blockValuationNonunit blockValuationComplete
attribute [local instance] periodEnvelopes
variable (D : Stabilized F)
local notation "φ" => JacksonLog.fibre E
local notation "P₀" => present c D.q E φ
local notation "SM" => smallNerve Qb E P₀
local notation "iso₀" => periodBlockNerveIso c D.q E φ
local notation "M" => levelModules (smallNerve Qb E P₀)
local notation "e" => ComplexShape.embeddingUpNat
local notation "μ" => (WittVector.teichmuller p.val (Cyclo.ε c) - (1 : WittVector p.val (PreTilt 𝒪[c.C] p.val)))
local notation "PCT" => Functor.obj (periodCochains p c.C c.ε c.roots) (ToricNerve.cech (Stabilized.q D))

theorem ordinary_data :
    IntegralLift.Data μ (HomologicalComplex.extendMap (ordinary c F D) e) :=
  IntegralLift.of_nonnegative _ (fun n => (towerTerms_regular c b V n).2)
    (ordinary_factors c F D)

/-- The labelled small-envelope comparison in the pair model. -/
def dividedOrdinary :
    (normComplex M).extend e ⟶ etaObj μ ((CC).extend e) :=
  (ordinary_data c F D).lift

theorem dividedOrdinary_realizes :
    IntegralLift.Realizes μ (dividedOrdinary c F D)
      (HomologicalComplex.extendMap (ordinary c F D) e) :=
  (ordinary_data c F D).realizes

/-- Evaluate the actual period blocks in the pair model of continuous cochains. -/
def dividedBlocks : (PCT).extend e ⟶ etaObj μ ((CC).extend e) :=
  HomologicalComplex.extendMap (normMap (nerveModulesMap (iso₀).hom)) e ≫ dividedOrdinary c F D

theorem dividedBlocks_realizes :
    IntegralLift.Realizes μ (dividedBlocks c F D)
      (HomologicalComplex.extendMap (blockMap c F D) e) :=
  (dividedOrdinary_realizes c F D).preNat (normMap (nerveModulesMap (iso₀).hom))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
