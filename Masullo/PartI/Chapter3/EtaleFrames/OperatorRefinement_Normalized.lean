module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_TwoLegs
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# The Kummer criterion with actual tilted acyclicity

Paper: Complete I.3.5.3.1, pp. 102–103. The same tilted input on the actual affine generic fibre handles both the fixed frame and all additional units.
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

open Masullo.Complete.EInfinity.BEDecalage.Residue


attribute [local instance] frameModelNonunit

local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E

theorem kummer_iff_witt
    [Nontrivial ((qTarget (.period c)).obj E)]
    (h₀ : AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E)) :
    QuasiIso (kummer c F s) ↔ IsIso ((η).map (PeriodCech.wittCechToModel c F s)) :=
  (kummer_iff_enlargement c F s (first_leg c E F h₀)).trans
    (PeriodCech.enlargement_iff c F s h₀)


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
