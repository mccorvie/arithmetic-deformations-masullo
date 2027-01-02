module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Evaluation

/-!
# The comparison of the two marked diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. The source diagram consists of the positive chain algebras on the exact polynomial envelopes. The target uses the divided Witt cochains of the enlarged chart.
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

/-- The diagram of actual envelope algebras. -/
@[expose] def envelopes : Marked c ⥤ ChainAlgebra RW :=
  evaluations c ⋙ sources (R := RW) μ

/-- The diagram of actual Witt algebras before décalage. -/
@[expose] def powers : Marked c ⥤ ChainAlgebra RW :=
  evaluations c ⋙ targets (R := RW) μ

/-- The natural transformation on integral chain algebras. -/
@[expose] def unitEvaluation : envelopes c ⟶ powers c :=
  Functor.whiskerLeft (evaluations c) (universal (R := RW) μ)

theorem positive_inputs (X : Marked c) :
    (Levels.source (R := RW) μ ((unitEvaluation c).app X)).Positive :=
  AlgebraRoof.Family.positive (R := RW) μ ((evaluations c).obj X)

theorem ready_powers (X : Marked c) :
    Levels.Ready (R := RW) μ ((powers c).obj X) :=
  AlgebraRoof.Family.ready (R := RW) μ ((evaluations c).obj X)

theorem resolves (X : Marked c) :
    QuasiIso ((ChainAlgebra.evaluation RW).map (Levels.forget (R := RW) μ
      ((unitEvaluation c).app X) (positive_inputs c X))) :=
  AlgebraRoof.Family.weak (R := RW) μ ((evaluations c).obj X)

/-- The diagram of divided Witt algebras. -/
@[expose] def dividedPowers : Marked c ⥤ ChainAlgebra RW :=
  divided (R := RW) (B := powers c) μ (ready_powers c)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
