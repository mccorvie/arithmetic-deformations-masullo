module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaAffineIntegral_Map

/-!
# The integral comparison under arbitrary changes of very small frames

Paper: Complete I.3.5.3.1–2, pp. 102–104. Both the underlying formal model and the chosen torus may change. Charts with zero completion are included.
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

theorem chartMap_natural :
    (qSections B).map f ≫ chartMap c G = chartMap c F ≫ basePull := by
  rcases subsingleton_or_nontrivial ((qTarget B).obj E) with h|h
  · exact (zeroModel_qSections B E).eq_of_src _ _
  rcases subsingleton_or_nontrivial ((qTarget B).obj E') with h'|h'
  · exact (FixedAssembly.zeroFormalSections c E' (D')).eq_of_tgt _ _
  exact chartMap_change c f F G

/-- All choices of torus and generators give the same morphism. -/
theorem chartMap_independent (H : VerySmallFrame E.obj) :
    chartMap c F = chartMap c H := by
  have e := chartMap_natural c (𝟙 E) F H
  erw [(qSections B).map_id, Category.id_comp, FormalLeg.smooth_pullback_id_unconditional,
    Category.comp_id] at e
  exact e.symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
