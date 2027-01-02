module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Consequences_Imports

/-!
# Acyclicity and décalage on the fixed-frame Čech nerve

Paper: Complete I.3.5.3.1, p. 102. Apply the perfectoid covering proof
and the resulting formal-open descent to the maps defined in
`FixedFrameCechMap`.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance 2000] frameSheafify frameGrothendieck

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Z" k:max => frameFibrePowers c F k

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

attribute [local instance] frameNerve_nonunit evaluationPowerLimits weakEvaluation ringEvaluation

section Evaluation

/-- Paper: BMS Lemma 5.6, p. 47. Evaluation identifies continuous Witt
cochains with ordinary sheaf sections at each vertex degree. -/
theorem frameEvaluation_bijective (k : ℕ) : Function.Bijective (frameEvaluation c E F k) :=
  frameEvaluation_bijective_of_acyclicity c E F
    (bms_5_5_tilted_acyclicity c hn (affineGenericBase c E)) k

/-- Paper: BMS Lemma 5.6, p. 47. All nonunits of the tilted valuation ring
annihilate the higher object cohomology of the tilted sheaf on each power. -/
theorem frameFibrePowers_higher (k i : ℕ) (hi : 0 < i)
    (r : PreTilt 𝒪[c.C] q) (hr : ¬IsUnit r) :
    (objectCohomology (ProEtale.analyticTopology X hn) (Z k).Z i).map
      (scalarAction (F := analyticTilted hn q)
        (analyticTiltScalars c (geometricScalars c (affineGenericBase c E)) hn) r) = 0 :=
  (bms_5_5_tilted_acyclicity c hn (affineGenericBase c E)).higher (Z k).Z
    (frameFibrePowers_admissible c E F k) i hi r hr

end Evaluation

section Comparison

open DerivedCategory HomologicalComplex ComplexShape Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

local notation "D" => smoothModel c E
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

/-- Paper: BMS Proposition 9.14. Under the scalar identification, Leg 1 is
equivalent to the comparison for the ordinary Witt Čech complex. -/
theorem frameToProEtale_isIso_iff (h : PreservesConstants c E F) :
    IsIso (frameToProEtale c E F (fixedFrameCechArrowOfConstants c E F h)) ↔
      IsIso ((η).map (frameWittCechToModel c E F)) :=
  (isIso_comp_left_iff (GlobalComparison.frameDecalageIso c E F).hom _).trans
    (legOne_iff_of_acyclicity c E F h (bms_5_5_tilted_acyclicity c hn (affineGenericBase c E)))

/-- Paper: BMS Theorem 9.4(iii). The formal-open comparison reduces the
integral composite to the ordinary Witt Čech arrow after décalage. -/
theorem fixedFrameToFormalOfConstants_isIso_iff (h : PreservesConstants c E F) :
    IsIso (fixedFrameToFormalOfConstants c E F h) ↔
      IsIso ((η).map (frameWittCechToModel c E F)) := by
  have := bms_9_4_iii_proEtale_to_formalSections c E F
  rw [fixedFrameToFormalOfConstants_eq]
  exact (isIso_comp_right_iff (frameToProEtale c E F (fixedFrameCechArrowOfConstants c E F h))
    (proEtaleToFormalSections c D)).trans (frameToProEtale_isIso_iff c E F h)

end Comparison

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
