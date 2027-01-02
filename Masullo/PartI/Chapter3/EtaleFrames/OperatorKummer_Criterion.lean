module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Source

/-!
# Source descent and the pointwise criterion

Paper: Complete I.3.5.3.1, pp. 102–103. Changing either marking over the identity induces an equivalence on the realized envelopes. The whole comparison is an equivalence precisely when the actual comparison on each chart is a quasi-isomorphism.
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

/-- The source, retaining the commutative algebra structure. -/
@[expose] def markedSource : nerve (Marked c) ⟶ (D₀).obj :=
  nerveMap (envelopes c) ≫ (Al)

/-- The divided chart cochains, retaining the commutative algebra structure. -/
@[expose] def markedTarget : nerve (Marked c) ⟶ (D₀).obj :=
  nerveMap (dividedPowers c) ≫ (Al)

theorem source_inverts : Strings.Inverts (pr) (markedSource c) := by
  intro X Y f hf
  have h := OperatorSingleton.inverts (RW) ((envelopes c).map f) (envelopes_weak c f hf)
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := _) ?_).mpr h
  exact congrArg (fun u => (Al).app (op ⦋1⦌) u)
    (nerveMap_app_mk₁ (envelopes c) f)

theorem integral_iff :
    (integral c).IsEquivalence ↔
      ∀ X : Marked c, QuasiIso (powerLift c X.frame X.units).map := by
  refine (divide_equiv (R := RW) μ (unitEvaluation c) (positive_inputs c)
    (ready_powers c) (resolves c)).trans ?_
  exact forall_congr' fun X => Levels.toDivided_iff c X.frame X.units

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
