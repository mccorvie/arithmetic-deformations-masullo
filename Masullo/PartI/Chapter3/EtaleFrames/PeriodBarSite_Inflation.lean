module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Criterion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Refinement

/-!
# Testing on the fixed-frame inflation

Paper: Complete I.3.5.3.1, pp. 102–103. At standard period coefficients, testing the integral right leg reduces to the actual inflation from the prescribed frame after décalage.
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

private theorem compare_test {C : Type*} [Category* C] {X A B T : C}
    (i : X ≅ A) (j : X ≅ B) (u : A ⟶ T) (v : B ⟶ T)
    (h : i.hom ≫ u = j.hom ≫ v) : IsIso u ↔ IsIso v := by
  rw [← isIso_comp_left_iff i.hom u, h, isIso_comp_left_iff]

/-- No assertion of descent is included in this equivalence. -/
theorem powerLift_iff_inflation :
    QuasiIso (powerLift c F s).map ↔ IsIso ((LE).map (frameInflate c F s)) := by
  refine (powerLift_iff_continuous c F s).trans ?_
  exact compare_test ((taylorQ c).app E) (fixedEta c F) _ _ (fixed_continuous c F s)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
