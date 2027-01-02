module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Read

/-!
# Independence of markings for entire comparisons

Paper: Complete I.3.5.3.1, pp. 102–103. An edge whose endpoints invert changes over the identity descends as a whole. It is determined up to equivalence of diagrams of arrows.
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

open Masullo.Complete.EInfinity OperatorDescent
open OperatorDescent.Union


namespace Marked

open SSet MonoidalClosed
open scoped Simplicial
local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "pr" => forgetLists c
variable {Q : SSet.{1}} [Quasicategory Q] {F G : nerve (Marked c) ⟶ Q}

theorem descend (e : Edge point(F) point(G)) (hF : Strings.Inverts (pr) F)
    (hG : Strings.Inverts (pr) G) :
    ∃ (A B : nerve (Unmarked c) ⟶ Q) (z : Edge point(A) point(B)),
      Equivalent _ (Strings.arrows e) (nerveMap (pr) ≫ Strings.arrows z) :=
  Strings.descend_comparison (pr) (contractions c) e hF hG

theorem unique {A B A' B' : nerve (Unmarked c) ⟶ Q}
    (z : Edge point(A) point(B)) (z' : Edge point(A') point(B'))
    (h : Equivalent _ (nerveMap (pr) ≫ Strings.arrows z)
      (nerveMap (pr) ≫ Strings.arrows z')) :
    Equivalent _ (Strings.arrows z) (Strings.arrows z') :=
  Strings.detect_equivalence (pr) (contractions c) h

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
