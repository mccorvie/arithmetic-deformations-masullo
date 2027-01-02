module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameChange_Normalized
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Common

/-!
# Localized independence of both frames

Paper: Complete I.3.5.3.1, p. 102. There is no compatibility assumption on either frame or the smooth algebra map. Enlarge the target list by all images in order to apply the restriction formula.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap

open CategoryTheory Limits IntegralSource IntegralQPeriod InvertMu
open EnlargedKummer GlobalComparison Masullo.Foundations.ChartSite.NormalizedLimit
open PullbackClosure FormalLeg.PushComposition
open scoped NormedField Valued Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "μ" => periodMu c
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "basePull" => formalSections_pullback c (D') (D)
  (smoothModelMap c f) (smoothModelMap_over c f)

variable (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
  [Nontrivial ((qTarget (.period c)).obj E)] [Nontrivial ((qTarget (.period c)).obj E')]

attribute [local instance] frameModelNonunit IntegralQPeriod.modelNonunit

theorem localized_natural :
    (invertMu μ).map ((qSections (.period c)).map f ≫ map c G) =
      (invertMu μ).map (map c F ≫ basePull) := by
  let s : Set.Ici (F.completedUnits (.period c)) := ⊥
  let t : Set.Ici (G.completedUnits (.period c)) := ⊥
  exact normalized_change c f F G s (common c f F G s t) (carries_common c f F G s t)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap
