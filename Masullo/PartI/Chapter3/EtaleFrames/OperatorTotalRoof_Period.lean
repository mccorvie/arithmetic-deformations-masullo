module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Products

/-!
# The strict integral diagram and its derived comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Start with the specific evaluation on the Kummer covers and the preimage of the divided Witt complex. The arrows below retain the interleaving of all Čech terms.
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



local notation "μ" => BEPeriods.parameter c
local notation "U" => Factor.evaluations c
local notation "Ind" => Atlas × SimplexCategory
local notation "δ" => Rows.derived RW Atlas SimplexCategory

/-- All inverse images of the divided Witt objects on Čech terms. -/
@[expose] def common : Ind ⥤ ChainAlgebra RW :=
  ProductComparison.middle RW μ U

/-- Inclusion into the Čech diagram of envelopes. -/
@[expose] def toEnvelope : common c ⟶ envelopes c :=
  ProductComparison.toSource RW μ U

/-- Evaluation into the Čech diagram of divided Witt objects. -/
@[expose] def toWitt : common c ⟶ dividedWitt c :=
  ProductComparison.toTarget RW μ U

theorem good_envelope : Rows.Good (toEnvelope c) :=
  ProductComparison.source_good RW μ U

theorem good_witt (h : ∀ X, Marked.CoverCriterion c X) : Rows.Good (toWitt c) := by
  have hw := (OperatorEmpty.edge_iff RW μ (Marked.Boundary.inputs c)).mp
    ((Marked.Boundary.integral_iff c).mpr (Marked.integral_of_covers c h))
  exact ProductComparison.target_good RW μ U (fun X => hw ((Factor.charts c).obj X))

/-- The resulting strict fraction on total complexes, over all covers. -/
@[expose] def totalComparison : (δ).obj (envelopes c) ⟶ (δ).obj (dividedWitt c) :=
  Rows.ratio (toEnvelope c) (toWitt c) (good_envelope c)

/-- A simultaneous descent of the Čech span to an equivalence of derived algebras. -/
theorem period_realization (h : ∀ X, Marked.CoverCriterion c X) :
    Nonempty (Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)) := by
  have := small_changes
  exact Rows.realize_span Atlas.projection _ _ Atlas.contractions Atlas.hits
    (independent_of_cover c) (good_envelope c) (good_witt c h)

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
