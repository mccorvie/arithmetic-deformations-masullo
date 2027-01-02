module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison

/-!
# Tilted acyclicity on the fibre powers of the fixed frame tower

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS, Lemma 5.5, Lemma 5.6 and
Proposition 9.14. The consequences on the Kummer tower of a fixed frame, from the
almost exactness modulo p of coverings by affinoid perfectoid objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open EnlargedKummer AnalyticSite FixedCech DirectComparison GlobalComparison
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)

local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E

/-- Paper: BMS, Lemma 5.5(ii), p. 46. Nonunits of the tilted integers kill the higher
cohomology of the tilted sheaf on the fibre powers of the frame tower. -/
theorem frame_higher (h : PerfectoidCechObligation c hn (affineGenericBase c E))
    (k i : ℕ) (hi : 0 < i) (r : PreTilt 𝒪[c.C] p.val) (hr : ¬ IsUnit r) :
    (objectCohomology (ProEtale.analyticTopology (affineGeneric c E) hn)
      (frameFibrePowers c F k).Z i).map
        (scalarAction (F := analyticTilted hn p.val)
          (analyticTiltScalars c (geometricScalars c (affineGenericBase c E)) hn) r) = 0 :=
  higher_of_obligation h _ (frameFibrePowers_admissible c E F k) i hi r hr

variable [hnp : Fact (¬ IsUnit (p.val : Completed c (coeff c F) (frameUnits c F)))]

/-- Paper: BMS, Lemma 5.5(i), p. 46. Continuous Witt cochains are the sections of the
Witt sheaf on the fibre powers of the frame tower. -/
theorem frame_evaluation (h : PerfectoidCechObligation c hn (affineGenericBase c E))
    (hs : ∀ Y, SpecialMapUnfolded (p := p) hn Y) (k : ℕ) :
    Function.Bijective (frameEvaluation c E F k) :=
  frameEvaluation_bijective_of_acyclicity c E F (admissible_of_obligation h hs) k

/-- Paper: BMS, Proposition 9.14, pp. 77–78. The first leg on the frame tower is an
isomorphism if and only if the comparison for the ordinary Witt Čech complex is one. -/
theorem frame_leg_one_iff (h : PerfectoidCechObligation c hn (affineGenericBase c E))
    (hs : ∀ Y, SpecialMapUnfolded (p := p) hn Y) (hc : CechUnfolded c E F) :
    IsIso ((largeModuleLEta (Ainf c) (ULift.down (periodMu c))).map
        (canonicalFixedFrameCechArrow c E F)) ↔
      IsIso ((largeModuleLEta (Ainf c) (ULift.down (periodMu c))).map
        (frameWittCechToModel c E F)) :=
  leg_one_iff hc (admissible_of_obligation h hs)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
