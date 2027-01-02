module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Criterion

/-!
# The marked period comparison descends as an arrow

Paper: Complete I.3.5.3.1, pp. 102–103. Only the local comparison on the actual power nerves enters the descent criterion. The descended arrow is determined up to equivalence as a diagram of arrows.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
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

theorem target_inverts (h : (integral c).IsEquivalence) :
    Strings.Inverts (pr) (markedTarget c) := by
  have := (D₀).property
  intro X Y f hf
  exact invert_transfer (F := markedSource c) (H := markedTarget c) (d := integral c) h
    (nerve.edgeMk f) (source_inverts c f hf)

theorem descend_period
    (h : ∀ X : Marked c, QuasiIso (powerLift c X.frame X.units).map) :
    ∃ (A B : nerve (Unmarked c) ⟶ (D₀).obj) (z : Edge pointOf(A) pointOf(B)),
      Equivalent _ (Strings.arrows (F := markedSource c) (G := markedTarget c) (integral c))
        (nerveMap (pr) ≫ Strings.arrows z) := by
  have := (D₀).property
  exact descend c (F := markedSource c) (G := markedTarget c) (integral c)
    (source_inverts c) (target_inverts c ((integral_iff c).mpr h))

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
