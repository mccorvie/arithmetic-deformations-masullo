module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeFrame
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Global
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Bridge
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Scalars
import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Decalage
import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeComparison
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Frame

/-!
# Enlarged Kummer comparisons on the actual maps

Paper: Complete I.3.5.3.1, pp. 102–103. Inflation followed by the
enlarged Čech comparison gives the fixed-frame arrow. After décalage
both inflation and the composite are invertible. Inverting μ then
identifies the two factors of the affine normalization separately.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.WholeFrame

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open IntegralQPeriod EnlargedKummer AnalyticSite GlobalComparison FixedCech DirectComparison
open Masullo.ADI.Scholze InvertMu AlmostCech Masullo.Foundations.ChartSite.NormalizedLimit
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "L" => invertMu (periodMu c)

/-- Paper: BMS Lemma 5.6, p. 47. Almost vanishing on every power of
the fixed tower, including the case of empty generic fibre. -/
theorem higher (k i : ℕ) (hi : 0 < i) (r : PreTilt 𝒪[c.C] p.val) (hr : ¬ IsUnit r) :
    (objectCohomology (ProEtale.analyticTopology (affineGeneric c E) hn)
      (frameFibrePowers c F k).Z i).map
        (scalarAction (F := analyticTilted hn p.val)
          (analyticTiltScalars c (geometricScalars c (affineGenericBase c E)) hn) r) = 0 :=
  frame_higher c E F (perfectoidCechObligation c _ _) k i hi r hr

section Fixed
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- The cochain identification before passage to the derived category. -/
theorem toWitt (h : FixedCech.PreservesConstants c E F) :
    IsIso (toFrameWittCech c E F h) :=
  toFrameWittCech_isIso_of_acyclicity c E F h (bms_5_6_tilted_acyclicity c _ _)

/-- All parts of the fixed-frame criterion, with the canonical source
and the refinement along the given inclusion of units. -/
@[expose] def obligations : FixedFrameObligations c E F :=
  FrameMap.obligations c F (bms_5_6_tilted_acyclicity c _ _) (principalMayerVietoris c F)

end Fixed

variable (s : Set.Ici (F.completedUnits (.period c)))
  [h : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

section Tilted
open TiltedCech

local notation "u" => TiltedCech.affineGenericBase c E
local notation "A" => analyticTilted hn p.val
local notation "W" => WittVector p.val (PreTilt 𝒪[Cyclo.C c] p.val)

/-- Paper: BMS Lemma 9.12(i), p. 75. Almost comparison of the derived
reductions for the geometric scalar action and its transfer to small models. -/
theorem geometricComparison (I : InjectiveResolution (additiveSheaf A)) :
    AdditiveComparison c F s (geometricScalars c u) I ∧
    ∀ {C D : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ D),
      ReducedConeModel c F s I g → AlmostModPrime c g := by
  have ha := bms_5_6_tilted_acyclicity c hn u
  exact ⟨comparison_of_admissible c F s ha I, fun g ↦ almostModPrime_of_model c F s I g ha⟩

end Tilted

/-- The enlarged tower identifies continuous cochains with sections
of the Witt vector sheaf in every degree. -/
theorem enlargedEvaluation (k : ℕ) : Function.Bijective (cochainEvaluation c F s k) :=
  PeriodCech.enlarged_evaluation c F s (bms_5_6_tilted_acyclicity c _ _) k

theorem enlargedToWitt (h₀ : PeriodCech.PreservesConstants c F s) :
    IsIso (PeriodCech.toWittCech c F s h₀) :=
  PeriodCech.enlarged_iso c F s (bms_5_6_tilted_acyclicity c _ _) h₀

include h in
private theorem frameNonunitOfPeriod :
    Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F)) := by
  let f := EnlargedKummer.reindex c (coeff c F) (frameUnits c F) (periodUnits c F s)
    _ (periodUnits_frame c F s)
  exact ⟨fun hu ↦ h.out (by simpa only [map_natCast] using hu.map f.completed)⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The enlarged Čech map
is an isomorphism after décalage. The nonunit condition is needed
only on the given enlarged tower. -/
theorem enlargedCech : IsIso ((η).map (periodCechToModel c F s)) := by
  have := frameNonunitOfPeriod c F s
  have hu := Refinement.inflation_eta c F s (bms_5_6_tilted_acyclicity c _ _)
  have he := congrArg (η).map (Refinement.refinement c F s)
  erw [Functor.map_comp] at he
  have hi := cech c F
  erw [← he] at hi
  exact (@isIso_comp_left_iff _ _ _ _ _ _ _ hu).mp hi

/-- The ordinary Witt Čech map on the enlarged tower after décalage. -/
theorem enlargedWitt : IsIso ((η).map (PeriodCech.wittCechToModel c F s)) :=
  (PeriodCech.enlargement_iff c F s (bms_5_6_tilted_acyclicity c _ _)).mp (enlargedCech c F s)

/-- The enlarged Čech map after μ-inversion. -/
theorem localizedCech : IsIso ((L).map (periodCechToModel c F s)) := by
  have := enlargedCech c F s
  exact (NatIso.isIso_map_iff (removeEta (periodMu c)) (periodCechToModel c F s)).mp
    ((L).map_isIso ((η).map (periodCechToModel c F s)))

/-- Paper: BS Theorem 17.2, pp. 117–120. The direct continuous map
of the prescribed normalization is itself invertible after μ-inversion. -/
theorem localizedContinuous : IsIso ((L).map (directContinuous c F s)) := by
  have := frameNonunitOfPeriod c F s
  have := localizedCech c F s
  apply (isIso_comp_right_iff _ ((L).map (periodCechToModel c F s))).mp
  erw [← (L).map_comp, ← normalized c F s]
  exact IsIso.comp_isIso' ((L).mapIso (comparison c F)).isIso_hom
    (formalToProEtaleLocalized c E).isIso_hom

end Masullo.Foundations.PrismaticSite.AOmega.WholeFrame
