module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Unpadded
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Nonunit

/-!
# The genuine integral Kummer evaluations form a diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Every nonempty marked chart has the required exact polynomial envelope and nonunit condition. No family of auxiliary choices or comparison premise is an argument.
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

/-- Functor from marked charts to the allowed integral comparison inputs. -/
@[expose] def evaluations : Marked c ⥤ (ok).FullSubcategory where
  obj X := Levels.periodInput c X.frame X.units
  map {X Y} a := slotInputMap c a.ring X.frame Y.frame X.units Y.units a.integral a.completed
  map_id X := slotInputMap_id c X.frame X.units
  map_comp {X Y Z} a b :=
    (slotInputMap_comp c a.ring b.ring X.frame Y.frame Z.frame X.units Y.units Z.units
      a.integral b.integral a.completed b.completed).symm

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
