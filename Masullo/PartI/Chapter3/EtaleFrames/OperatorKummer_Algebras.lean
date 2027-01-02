module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Inversion

/-!
# Local additive input for the equivalence of algebras

Paper: Complete I.3.5.3.1, pp. 102–103. On nonempty very small charts the quasi-isomorphism of every prescribed integral Kummer comparison suffices to descend the actual algebra comparison as an equivalence. No multiplicative or coherence hypothesis is needed.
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

theorem integral_iff_kummer :
    (integral c).IsEquivalence ↔
      ∀ X : Marked c, QuasiIso (IntegralLift.kummer c X.frame X.units) :=
  (integral_iff c).trans (forall_congr' fun X => powerLift_iff c X.frame X.units)

/-- A single equivalence of unmarked diagrams of commutative derived algebras,
compared as an entire arrow with the marked integral comparison. -/
theorem descend_kummer
    (h : ∀ X : Marked c, QuasiIso (IntegralLift.kummer c X.frame X.units)) :
    ∃ (A B : nerve (Unmarked c) ⟶ (D₀).obj) (z : Edge pointOf(A) pointOf(B)),
      z.IsEquivalence ∧
      Equivalent _ (Strings.arrows (F := markedSource c) (G := markedTarget c) (integral c))
        (nerveMap (pr) ≫ Strings.arrows z) := by
  have := (D₀).property
  have he := (integral_iff_kummer c).mpr h
  obtain ⟨A,B,z,hz⟩ := descend_period c ((integral_iff c).mp he)
  exact ⟨A,B,z, Strings.reflect_arrow (pr) (forgetLists_obj c) he hz, hz⟩

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
