module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Family

/-!
# A coherent multiplicative period comparison on marked charts

Paper: Complete I.3.5.3.1, pp. 102–103. This comparison is a single arrow in the functor quasicategory of commutative derived algebras. Its evaluation is the actual period arrow.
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

/-- The period comparison, coherent over the whole marked category. -/
@[expose] def integral :
    Edge (point (envelopes c)) (point (dividedPowers c)) :=
  divide (R := RW) μ (unitEvaluation c) (positive_inputs c) (ready_powers c) (resolves c)

theorem integral_at (X : Marked c) :
    homMk ((integral c).map (evalAt (K := nerve (Marked c))
      (nerveEquiv.symm X) (TotalLoc.derivedAlgebras RW).obj)) =
    eqToHom (at_point (envelopes c) X) ≫ homMk (Levels.periodEdge c X.frame X.units) ≫
      eqToHom (at_point (dividedPowers c) X).symm := by
  erw [Levels.periodEdge_class]
  exact at_comparison (left (R := RW) μ (unitEvaluation c) (positive_inputs c))
    (right (R := RW) μ (unitEvaluation c) (positive_inputs c) (ready_powers c)) (resolves c) X

theorem integral_recovers :
    homMk (integral c) ≫ homMk (leg (back (R := RW) (B := powers c) μ (ready_powers c))) =
      homMk (leg (unitEvaluation c)) :=
  recover (R := RW) μ (unitEvaluation c) (positive_inputs c) (ready_powers c) (resolves c)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
