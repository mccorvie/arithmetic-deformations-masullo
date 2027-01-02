module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Naturality

/-!
# Restriction to the actual labelled intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Use the labelled intersections with
their very small frames and the actual transitions. The comparison now has the
arity-one complex entering each Čech product as its target.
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


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

universe v u

namespace Tuple.Factor

/-- Every labelled intersection, with its original frame even if the completion is empty. -/
@[expose] def allFrames : Frames Factor := ⟨rings, frames, images⟩

/-- Comparison to the arity-one complexes of the factors of the Čech product. -/
@[expose] def toFactors : allFrames.complexes c ⟶
    charts c ⋙ Marked.Boundary.source c ⋙ (Ev) :=
  allFrames.collapseComparison c

theorem toFactors_quasiIso (X : Factor) :
    QuasiIso ((toFactors c).app X) :=
  allFrames.atNode_quasiIso c X

end Tuple.Factor


end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
