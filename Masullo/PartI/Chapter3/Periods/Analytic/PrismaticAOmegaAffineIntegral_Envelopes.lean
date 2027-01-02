module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaAffineIntegral_Normalization

/-!
# Independence from envelope presentations

Paper: Complete I.3.5.3.1–2, pp. 102–104. The constructed arrow agrees with the integral comparison obtained from any other family of small envelopes on the given polynomial presentation.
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


open SplitEnvelope HomologicalComplex
section
variable [Nontrivial ((qTarget (.period c)).obj E)]

theorem chartMap_envelopes [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
    (s : Set.Ici (F.completedUnits (.period c))) :
    chartMap c F = toFormal c F s := by
  refine (chartMap_eq c F ⊥).trans ?_
  exact @toFormal_same_base p _ c _ E _ F F (frameEnvelopes c F) d ⊥ s
    (preservesGenerators_id c F)

local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

theorem chartMap_isIso [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
    (s : Set.Ici (F.completedUnits (.period c)))
    (h : QuasiIso (kummer c F s))
    (hc : IsIso ((η).map (periodCechToModel c F s)))
    (hf : IsIso (proEtaleToFormalSections c D)) :
    IsIso (chartMap c F) := by
  rw [chartMap_envelopes c F s]
  exact toFormal_isIso c F s h hc hf

end

theorem chartMap_zero [Subsingleton ((qTarget (.period c)).obj E)] :
    IsIso (chartMap c F) := by
  have e : chartMap c F = (FixedAssembly.zeroComparison c E (D)).hom :=
    (zeroModel_qSections (.period c) E).eq_of_src _ _
  rw [e]
  exact (FixedAssembly.zeroComparison c E (D)).isIso_hom

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
