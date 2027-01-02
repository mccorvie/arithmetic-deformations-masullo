module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRegularChange_Naturality

/-!
# Normalization in any frame

Paper: Complete I.3.5.3.1–2, pp. 102–104. After localization the integral map realizes the prescribed continuous comparison on every enlargement in every frame over the same nonzero model.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped Classical

open CategoryTheory Masullo.Complete.EInfinity.BEPeriods
open TauCeti EnlargedKummer IntegralQPeriod
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
local notation "B" => QBase.period c

open DirectComparison GlobalComparison PullbackClosure FormalLeg.PushComposition
attribute [local instance] IntegralQPeriod.modelNonunit
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "basePull" => formalSections_pullback c (D') (D)
  (smoothModelMap c f) (smoothModelMap_over c f)

open InvertMu
attribute [local instance] frameModelNonunit
local notation "loc" => invertMu (periodMu c)

theorem regularToFormal_normalized [Nontrivial ((qTarget (.period c)).obj E)]
    (L : FrameLiftData F) (H : VerySmallFrame E.obj) (s : Set.Ici (H.completedUnits (.period c))) :
    (loc).map (regularToFormal c F L) ≫ (formalToProEtaleLocalized c E).hom =
      (loc).map (directContinuous c H s ≫ periodCechToModel c H s) := by
  letI := regularEnvelopes c F L
  rw [regularToFormal_eq c F L ⊥, agrees_after_localization c F ⊥,
    FrameMap.localized_independent c F H, FrameMap.normalized c H s]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
