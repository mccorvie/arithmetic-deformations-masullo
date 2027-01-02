module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Restriction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameChange_Localized

/-!
# Naturality of the normalized framed comparison

Paper: Complete I.3.5.3.1, p. 102. Use the Kummer cochains and the geometric pullback of pro-étale sections to identify the two composites.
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
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (frameUnits c G))]
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]
local notation "I" => invertMu μ

theorem direct_change (h : Carries c f F G s t) :
    (qSections (.period c)).map f ≫ directContinuous c G t ≫ periodCechToModel c G t =
      (directContinuous c F s ≫ periodCechToModel c F s) ≫ proEtaleChange c f := by
  erw [← Category.assoc, ← directContinuous_change c f F G s t h, Category.assoc,
    periodCechToModel_change c f F G s t h]
  exact (Category.assoc _ _ _).symm

theorem normalized_change (h : Carries c f F G s t) :
    (I).map ((qSections (.period c)).map f ≫ map c G) = (I).map (map c F ≫ basePull) := by
  apply (cancel_mono (formalToProEtaleLocalized c E').hom).mp
  erw [(I).map_comp ((qSections (.period c)).map f) (map c G),
    (I).map_comp (map c F) (basePull),
    Category.assoc ((I).map ((qSections (.period c)).map f)), Category.assoc ((I).map (map c F)),
    normalized c G t, localized_formal_change c f, ← Category.assoc ((I).map (map c F)),
    normalized c F s]
  exact (((I).map_comp _ _).symm.trans ((congrArg (I).map (direct_change c f F G s t h)).trans
    ((I).map_comp _ _)))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap
