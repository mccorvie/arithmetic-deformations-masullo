module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Framed
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Tilt
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Perfection
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Constants
import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Almost

/-!
# Canonical fixed-frame comparison from tilted acyclicity

The scalar action on the first Witt coordinate is the action specified by
the tilted base. This permits direct application of the cohomological
input on the same admissible fibre powers as in the evaluation statement.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open Masullo.ADIV.PrimeComparison.FiniteFixed
open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open DerivedCategory HomologicalComplex ComplexShape Masullo.ADI.Scholze
open ModMuBypass TauCeti TauCeti.AdicSpace KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 2000] frameSheafify frameGrothendieck

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "q" => (p : ℕ)
local notation "R" => LargeRing (Ainf c)
local notation "T" => PreTilt 𝒪[Cyclo.C c] q
local notation "α" => fun n => largeUp (Ainf c)
  (fractionalCharacter c n - (1 : WittVector q T))

section

/-- The tilted cohomology hypothesis suffices for almost comparison on
derived evaluation of the full Witt sheaf at a single admissible object. -/
theorem almostAt_period {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space)
    (ha : AdmissibleTiltedAcyclicity c hX u)
    (Y : AnalyticProEtale X hX) (hY : AdmissibleAffinoidPerfectoid hX q Y) :
    AlmostAt q α (ProEtale.analyticTopology X hX)
      (analyticPeriodModule c (geometricScalars c u) hX) (op Y) := by
  let b := geometricScalars c u
  let := AnalyticEtale.finiteLimits hX
  have := periodFlatInt c
  let S := ProEtale.analyticData X hX
  let l := fun n => WittVector.coeff (fractionalCharacter c n - (1 : WittVector q T)) 0
  let w := wittBase S (analyticPlus X) c (analyticScalars c b hX)
  refine almostAt_witt q (analyticTilted hX q) w (analyticTiltScalars c b hX)
    Y α l (large_fraction_rec c) (TiltedCech.analyticTilted_perfect c b hX)
    (TiltedCech.analyticTilted_cast_zero c b hX) ?_ ?_
  · intro n V
    exact wittBase_coeff S (analyticPlus X) c (analyticScalars c b hX) V
      (fractionalCharacter c n - (1 : WittVector q T)) 0
  · exact fun i hi n => ha.higher Y hY i hi (l n) (fraction_nonunit c n)

end

variable (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local notation "D" => smoothModel c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "M" => analyticPeriodModule c (affineGenericScalars c E) hn
local notation "J" => ProEtale.analyticTopology (affineGeneric c E) hn

/-- The canonical base map gives exactly the geometric scalar action
on each fibre power of the fixed frame. -/
theorem almostAt_frame (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (n : ℕ) : AlmostAt q α J M (op (frameFibrePowers c F n).Z) := by
  rw [affineGenericScalars_eq]
  exact almostAt_period c hn (affineGenericBase c E) ha _
    (frameFibrePowers_admissible c E F n)

/-- Paper: Complete I.3.5.3.1, p. 102. Reduction of the actual ordinary
Witt Čech augmentation is an almost comparison given tilted acyclicity. -/
theorem frameCechToSections_almost_of_acyclicity
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E)) :
    Coefficient.Almost q α (frameCechToSections c E F R M) :=
  frameCechToSections_almost q α c E F (large_fraction_rec c) M (almostAt_frame c E F ha)

/-- Paper: Complete I.3.5.3.1, p. 102. Only tilted acyclicity and rigid
transport modulo p are needed for the first leg of the canonical map. -/
theorem canonicalFrameToProEtale_of_acyclicity
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (hr : IsIso ((derivedReduction q).map (rigidPeriodTransport c E))) :
    IsIso (frameToProEtale c E F (canonicalFixedFrameCechArrow c E F)) :=
  canonicalFrameToProEtale_of_evaluation c E F ha hr (almostAt_frame c E F ha)

/-- The two legs together given the same hypotheses and specialization. -/
theorem canonicalFixedFrameToFormal_of_acyclicity
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (hr : IsIso ((derivedReduction q).map (rigidPeriodTransport c E)))
    (hs : IsIso (proEtaleToFormalSections c D)) :
    IsIso (canonicalFixedFrameToFormal c E F) :=
  canonicalFixedFrameToFormal_of_evaluation c E F ha hr (almostAt_frame c E F ha) hs
