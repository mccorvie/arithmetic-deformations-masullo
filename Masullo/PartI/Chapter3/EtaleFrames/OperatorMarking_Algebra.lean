module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Equivalence
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Equivalence
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Descent

/-!
# The algebra comparison with both marked endpoints

Paper: Complete I.3.5.3.1, pp. 102–103. On nonempty marked charts the two geometric conditions used to identify the additive comparison suffice. Both identifications are natural for changes of marked charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "Qb" => QBase.period c

namespace Marked

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory AlgebraRoof.Family
open scoped Simplicial

attribute [local instance] good modelNonunit SplitEnvelope.frameEnvelopes
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "μ" => BEPeriods.parameter c
local notation "ok" => allowed («R» := RW) μ

open AlgebraRoof OperatorSingleton
open Masullo.ADI.Scholze BEDecalage.Residue
open CategoryTheory.MonoidalClosed
open NormalizedLimit

local notation "Rf" => OperatorSingleton.realize (CommRingCat.of (Ainf c))
local notation "Ug" => AlgebraRoof.forget (CommRingCat.of (Ainf c))
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Base" => (forgetLists c ⋙ Unmarked.baseFunctor c)
local notation "Q₀" => DerivedCategory.Q

open DirectComparison.Starred.Frame.Labelled GlobalComparison AlmostCech

/-- The remaining analytic input at the formal endpoint. -/
@[expose] def formalCriterion (X : Marked c) : Prop :=
  FormalLeg.PrincipalMayerVietoris c (smoothModel c X.base)

theorem chart_isIso (h : ∀ X, CoverCriterion c X) (g : ∀ X, formalCriterion c X) :
    IsIso (chartComparison c) := by
  have : ∀ X, IsIso ((chartComparison c).app X) :=
    fun X => chartMap_of_descent c X.frame (h X) (g X)
  exact NatIso.isIso_of_isIso_app _

theorem target_isIso (h : ∀ X, CoverCriterion c X) (g : ∀ X, formalCriterion c X) :
    IsIso (targetComparison c) :=
  (target_isIso_iff c (integral_of_covers c h)).mpr (chart_isIso c h g)

/-- On forgetting the coherent algebra equivalence, the natural identifications
on the two sides recover the specified integral comparison. -/
theorem marked_algebra_comparison (h : ∀ X, CoverCriterion c X)
    (g : ∀ X, formalCriterion c X) :
    (integral c).IsEquivalence ∧ IsIso (targetComparison c) ∧
      (sourceComparison c).hom ≫ integralModules c ≫ targetComparison c = chartComparison c :=
  ⟨integral_of_covers c h, target_isIso c h g, chartComparison_eq c⟩

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
