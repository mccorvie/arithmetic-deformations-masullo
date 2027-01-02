module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Extension
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodTotal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Positive

/-!
# Lifting the starred total through décalage

Paper: Complete I.3.5.3.1, pp. 102–103. The μ-powers on each summand give an integral factorization on the entire completed period complex. This is a strict cochain lift.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open JacksonLog Masullo.ADI.Primewise PeriodChart ToricPresentation PeriodChange
open IntegralSource
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid

local notation "S" => Polynomial ℤ
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "b" => coeff c F
local notation "U" => presentation F
local notation "V" => units c F
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "W₀" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "a₀" => towerBase c b V
local notation "K" => towerKoszul c b V
local notation "D₀" => Frame.point c F
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "H" => Functor.mapHomologicalComplex hCompletion (ComplexShape.up ℕ)
local notation "L" => Functor.mapHomologicalComplex (ModuleCat.extendScalars PB) (ComplexShape.up ℕ)

local notation "μ" => WittVector.teichmuller p.val (Cyclo.ε c) - (1 : WittVector p.val (PreTilt 𝒪[c.C] p.val))
local notation "ext₀" => ComplexShape.embeddingUpNat

theorem periodTotal_factors (n : ℕ) :
    IntegralLift.Factors ((μ)^n) ((periodTotal c F).f n) := by
  apply factors_of_elements PB ((U).termwise_h_complete _ (Or.inr (Or.inl rfl)) n).surjective
  intro x
  obtain ⟨y,hy⟩ := (D₀).towerTotal_power n x
  exact ⟨y, (periodTotal_element c F n x).trans hy⟩

theorem periodTotal_data :
    IntegralLift.Data (μ) (HomologicalComplex.extendMap (periodTotal c F) ext₀) :=
  IntegralLift.of_nonnegative _ (fun i => (towerTerms_regular c b V i).1)
    (periodTotal_factors c F)

/-- Integral map from the starred comparison complex into the raw décalage. -/
def dividedTotal : (((L).obj ((H).obj (U).affineTotal)).extend ext₀) ⟶
    Masullo.ADI.Scholze.etaObj (μ) ((K).extend ext₀) :=
  (periodTotal_data c F).lift

theorem dividedTotal_realizes :
    IntegralLift.Realizes (μ) (dividedTotal c F)
      (HomologicalComplex.extendMap (periodTotal c F) ext₀) :=
  (periodTotal_data c F).realizes

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
