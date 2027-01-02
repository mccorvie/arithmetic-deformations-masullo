module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameMap

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Jackson
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodTotal

/-!
# Jackson edge of the integral comparison

Paper: Complete, I.3.5.3.1, p. 102. On the logarithmic edge the scalar
extension of the total map is the canonical map given by Teichmüller
coordinates and the logarithmic factors, followed by inflation.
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

local notation "L₀" => EtaleFrame.L (JacksonLog.frame F)
local notation "cmp" => FramedPresentation.comparison (framed F)
local notation "j₀" => jacksonToTower c F

/-- Evaluation along the logarithmic edge after ordinary scalar extension. -/
theorem periodTotal_jackson :
    (L).map ((H).map (cmp ≫ (U).eta)) ≫ periodTotal c F =
      jacksonFromFlat c F ≫ (j₀) ≫ liftKoszul c F := by
  apply HomologicalComplex.hom_ext
  intro n
  apply element_ext PB ((framed F).etale_terms_complete n).surjective
  intro x
  refine (congrArg ((periodTotal c F).f n).hom
    (element_natural PB ((cmp ≫ (U).eta).f n) x)).trans ?_
  refine (periodTotal_element c F n _).trans ?_
  refine ((D₀).towerTotal_f n _).trans ?_
  refine (Frame.jackson_square c F n x).trans ?_
  exact (congrArg (((j₀) ≫ liftKoszul c F).f n).hom (jacksonFromFlat_element c F n x)).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
