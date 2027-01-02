module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Cancellation
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Powers
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementComparison

/-!
# Almost comparison on the enlarged Čech nerve

Paper: Complete I.3.5.3.1, pp. 102–103. The same tilted hypothesis gives an almost augmentation for the two nerves. The actual map of nerves commutes with these augmentations, so the map between the nerves is an almost comparison as well.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued Simplicial
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticPlus X
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance limitsAlmostRefinement : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

open AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow ConstantsAssembly FixedCech
open Masullo.Foundations.ChartSite.NormalizedLimit
open DerivedCategory HomologicalComplex ComplexShape

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "a" => affineGenericScalars c E
local notation "M" => analyticPeriodModule c a hn
local notation "L" => largeMod (Ainf c)
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "I" => integralPresheaf S Γ


local notation "J" => ProEtale.analyticTopology X hn
local notation "u" => onNerves c F s
local notation "r" k:max => onPowers (restrictTower c F s) (Z k) (Z' k)
local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)
local notation "t" => NatTrans.app (refineCech J R u) M

open ModMuBypass ModMuBypass.Coefficient
local notation "T" => PreTilt 𝒪[Cyclo.C c] q
local notation "α" => fun n => largeUp (Ainf c)
  (fractionalCharacter c n - (1 : WittVector q T))
local notation "ha₀" => AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E)


theorem almost_period_sections (ha : ha₀) :
    Almost q α (PeriodCech.cechToSections c F s R M) := by
  rw [PeriodCech.cechToSections_eq_fixed]
  refine RefinementTest.almost_powers q α _ _ _ _ _ _ (large_fraction_rec c) _ ?_
  intro n
  rw [affineGenericScalars_eq]
  exact almostAt_period c hn (FixedCech.affineGenericBase c E) ha _
    (TiltedCech.periodFibrePowers_admissible c F s n)

theorem almost_refinement (ha : ha₀) :
    Almost q α (Q.map (extendMap t embeddingUpNat)) := by
  refine almost_cancel q α _ (PeriodCech.cechToSections c F s R M)
    (large_fraction_rec c) (almost_period_sections c F s ha) ?_
  erw [after_refine c F s]
  exact frameCechToSections_almost_of_acyclicity c E F ha


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
