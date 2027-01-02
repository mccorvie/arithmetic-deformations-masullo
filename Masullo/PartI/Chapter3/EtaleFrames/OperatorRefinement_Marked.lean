module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Normalized

/-!
# The marked comparison tested on Witt Čech maps

Paper: Complete I.3.5.3.1, pp. 102–103. With the geometric covering criterion, the whole algebra comparison is an equivalence precisely when the enlarged Witt Čech maps are isomorphisms after décalage.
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

open AlgebraRoof
open Masullo.ADI.Scholze BEDecalage.Residue
open CategoryTheory.MonoidalClosed

open OperatorDescent
local notation "pr" => forgetLists c
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "Al" => OperatorRealization.algebras RW

local notation "pointOf(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)


open DirectComparison.Starred.Frame.Labelled
open GlobalComparison AlmostCech

local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))


/-- This is the same covering criterion as for the fixed-frame theorem. -/
@[expose] def CoverCriterion (X : Marked c) : Prop :=
  PerfectoidCechObligation c (affineGeneric_isLocallyNoetherianAnalytic c X.base)
    (FixedCech.affineGenericBase c X.base)

/-- The additive test, on the enlarged Witt Čech complex of the given chart. -/
@[expose] def WittTest (X : Marked c) : Prop :=
  IsIso ((η).map (PeriodCech.wittCechToModel c X.frame X.units))

theorem kummer_iff_test (X : Marked c) (h : CoverCriterion c X) :
    QuasiIso (IntegralLift.kummer c X.frame X.units) ↔ WittTest c X := by
  have := DirectComparison.Starred.Frame.integralNonunit c X.frame X.units
  exact kummer_iff_witt c X.frame X.units (DirectComparison.FrameMap.tilted c h)

theorem integral_iff_test (h : ∀ X, CoverCriterion c X) :
    (integral c).IsEquivalence ↔ ∀ X, WittTest c X :=
  (integral_iff_kummer c).trans (forall_congr' fun X => kummer_iff_test c X (h X))


end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
