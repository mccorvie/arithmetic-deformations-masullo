module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Refinements

/-!
# Comparison from the geometric tests

Paper: Complete I.3.5.3.1, pp. 102–103. The two tests concern the perfectoid
Čech computation on marked charts and refinement of the explicit envelope
complexes. The assertion concerns the comparison of totalizations. Identifying
the global endpoints is a separate geometric step.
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


open Masullo.Complete.EInfinity

namespace Principal.Tuple

open Masullo.ADII.Higher SSet AlgebraRoof.Family
open scoped Simplicial

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
open CechLimit OperatorDescent

/-- The remaining test on changes of the framed principal cover. -/
@[expose] def RefinementTest : Prop := Stable (envelopes c) Atlas.projection

theorem compare_totalizations (h : ∀ X, Marked.CoverCriterion c X)
    (hr : RefinementTest c) :
    ∃ (T : Total (envelopes c)) (L : Extension (compareFamilies (integral c)) T)
      (A B : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (z : Edge pt(A) pt(B)),
      Equivalent _ (Strings.arrows L.result) (nerveMap Atlas.projection ≫ Strings.arrows z) ∧
      z.IsEquivalence := by
  obtain ⟨T⟩ := exists_total (envelopes c)
  obtain ⟨L⟩ := on_total c h T
  exact ⟨T, L, descend_total c T (T.stable hr) L⟩

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
