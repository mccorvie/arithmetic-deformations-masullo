module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalNaturality_Natural
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_PeriodChange
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# The formal comparison on smooth algebras

Paper: Complete I.3.5.3.1, p. 102. Apply the section square to the chosen map of models and calculate the composite after removing décalage.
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

theorem formal_change :
    (η).map (proEtaleChange c f) ≫ proEtaleToFormalSections c (D') =
      proEtaleToFormalSections c (D) ≫ basePull :=
  proEtaleToFormalSections_change c (D') (D) (smoothModelMap c f) (smoothModelMap_over c f)

theorem formal_defect_removed (B : smoothZ.FullSubcategory) :
    (invertMu μ).map (proEtaleToFormalSections c (smoothModel c B)) ≫
        (formalToProEtaleLocalized c B).hom =
      (removeEta μ).hom.app (formalProEtaleSections c (smoothModel c B)) := by
  rw [← legTwoDefect_fac, FormalLeg.legTwoDefect_eq_one, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap
