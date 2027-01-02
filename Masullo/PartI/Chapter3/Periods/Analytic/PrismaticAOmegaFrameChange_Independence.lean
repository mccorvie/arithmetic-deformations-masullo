module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameChange_Frame

/-!
# Independence of the localized comparison

Paper: Complete I.3.5.3.1, p. 102. Specialize the square to the identity map of a nonzero chart with two arbitrary choices of frame.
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

attribute [local instance] frameModelNonunit

theorem localized_independent (F G : VerySmallFrame E.obj)
    [Nontrivial ((qTarget (.period c)).obj E)] :
    (invertMu μ).map (map c F) = (invertMu μ).map (map c G) := by
  have h := localized_natural c (𝟙 E) F G
  erw [(qSections (.period c)).map_id, Category.id_comp, FormalLeg.smooth_pullback_id_unconditional,
    Category.comp_id] at h
  exact h.symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap
