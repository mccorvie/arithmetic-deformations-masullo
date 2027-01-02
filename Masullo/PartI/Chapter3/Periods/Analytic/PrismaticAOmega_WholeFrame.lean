module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulDetected
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeComparison
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Frame

/-!
# The fixed-frame comparison on its named maps

Paper: Complete I.3.5.3.1, pp. 102–103, via BS Theorem 17.2 and BMS
Proposition 9.14. Apply the covering theorem to the geometric base
map of the affine generic fibre. The integral chart map includes the
empty case. The fixed tower retains its stated nonunit instance.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.WholeFrame

open CategoryTheory TauCeti AnalyticSite EnlargedKummer GlobalComparison
open Masullo.ADI.Scholze FixedCech DirectComparison AlmostCech IntegralQPeriod
open InvertMu IntegralSource Masullo.Foundations.ChartSite.NormalizedLimit
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "D" => smoothModel c E
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

section

include F

/-- Paper: BMS Proposition 9.14. Principal formal opens of a framed affine
satisfy Mayer–Vietoris. -/
theorem principalMayerVietoris : FormalLeg.PrincipalMayerVietoris c D :=
  PrincipalCech.principalMayerVietoris_of_perfectoidCech c F (perfectoidCechObligation c _ _)

/-- Paper: BMS Theorem 9.4(iii) and Proposition 9.14. The specified map
from décalage of pro-étale sections to formal sections is invertible. -/
theorem formalSections : IsIso (proEtaleToFormalSections c D) :=
  PrincipalCech.formalSections_isIso_of_perfectoidCech c F (perfectoidCechObligation c _ _)

end

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The integral chart map
is an isomorphism, including when the completed chart is empty. -/
theorem chartMap : IsIso (IntegralLift.chartMap c F) :=
  Starred.Frame.Labelled.chartMap_of_acyclicity c F (bms_5_6_tilted_acyclicity c _ _)
    (formalSections c F)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: BMS Lemma 5.6, p. 47. The actual Witt evaluation in every degree. -/
theorem evaluation (k : ℕ) : Function.Bijective (frameEvaluation c E F k) :=
  frameEvaluation_bijective_of_acyclicity c E F (bms_5_6_tilted_acyclicity c _ _) k

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Invertibility of the canonical
Čech morphism after applying décalage. -/
theorem cech : IsIso ((η).map (canonicalFixedFrameCechArrow c E F)) :=
  first_leg c E F (bms_5_6_tilted_acyclicity c _ _)

/-- The Čech morphism from the ordinary Witt complex after décalage. -/
theorem witt : IsIso ((η).map (frameWittCechToModel c E F)) :=
  (leg_one_iff (cechUnfolded c E F) (bms_5_6_tilted_acyclicity c _ _)).mp (cech c F)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Both legs of the canonical
fixed-frame map to the formal model are invertible. -/
theorem toFormal : IsIso (canonicalFixedFrameToFormal c E F) :=
  two_legs c E F (bms_5_6_tilted_acyclicity c _ _) (formalSections c F)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The specified framed map
from q-crystalline sections to the formal model is an isomorphism. -/
theorem frameMap : IsIso (FrameMap.map c F) :=
  PrincipalCech.frameMap_isIso_of_perfectoidCech c F (perfectoidCechObligation c _ _)

/-- The fixed-frame isomorphism with the prescribed forward map. -/
@[expose] def comparison : (qSections (.period c)).obj E ≅ Masullo.Foundations.PrismaticSite.AOmega.formalSections c D := by
  have := frameMap c F
  exact asIso (FrameMap.map c F)

theorem comparison_hom : (comparison c F).hom = FrameMap.map c F := rfl

/-- Paper: BS Theorem 17.2, pp. 117–120. After inverting μ the fixed-frame
isomorphism is normalized by direct continuous restriction for every
allowed enlargement of the units. -/
theorem normalized (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (invertMu (periodMu c)).map (comparison c F).hom ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu (periodMu c)).map (directContinuous c F s ≫ periodCechToModel c F s) := by
  rw [comparison_hom]
  exact FrameMap.normalized c F s

end Masullo.Foundations.PrismaticSite.AOmega.WholeFrame
