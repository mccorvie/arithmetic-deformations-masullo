module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Application

/-!
# The integral Čech comparison as a natural equivalence

Paper: Complete I.3.5.3.1, pp. 102–103. All principal intersections, all degrees and all changes of framed principal covers are treated at once. The geometric Čech obligation is still explicit.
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
local notation "μ" => BEPeriods.parameter c
local notation "U" => Factor.evaluations c
local notation "Ind" => Atlas × SimplexCategory

/-- Product in each degree of the algebras of envelopes. -/
@[expose] def envelopes : Ind ⥤ ChainAlgebra RW :=
  terms (Factor.charts c ⋙ Marked.Boundary.source c)

/-- Product in each degree of the divided Witt complexes. -/
@[expose] def dividedWitt : Ind ⥤ ChainAlgebra RW :=
  terms (Factor.charts c ⋙ Marked.Boundary.target c)

/-- The integral comparison before Čech totalization. -/
@[expose] def integral :
    Edge (point (envelopes c)) (point (dividedWitt c)) :=
  ProductComparison.arrow RW μ (U)

theorem integral_equivalence (h : ∀ X, Marked.CoverCriterion c X) :
    (integral c).IsEquivalence := by
  have hw := (OperatorEmpty.edge_iff RW μ (Marked.Boundary.inputs c)).mp
    ((Marked.Boundary.integral_iff c).mpr (Marked.integral_of_covers c h))
  exact ProductComparison.equivalence RW μ (U) (fun X => hw ((Factor.charts c).obj X))

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
