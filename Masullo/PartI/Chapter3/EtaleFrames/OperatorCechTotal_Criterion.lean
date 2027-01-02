module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Criterion

/-!
# The comparison of the two Čech totalizations

Paper: Complete I.3.5.3.1, pp. 102–103. For the actual period edge, the
equivalence on the individual charts gives an equivalence of Čech totalizations,
coherent over all marked covers. To descend the whole arrow to smooth rings we
need cover independence only for the envelope side.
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

theorem on_total (h : ∀ X, Marked.CoverCriterion c X) (T : Total (envelopes c)) :
    Nonempty (Extension (compareFamilies (integral c)) T) :=
  exists_extension _ (compareFamilies_equiv _ (integral_equivalence c h)) T

theorem descend_total (T : Total (envelopes c))
    (hT : Strings.Inverts Atlas.projection T.functor)
    (L : Extension (compareFamilies (integral c)) T) :
    ∃ (A B : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (z : Edge pt(A) pt(B)),
      Equivalent _ (Strings.arrows L.result) (nerveMap Atlas.projection ≫ Strings.arrows z) ∧
      z.IsEquivalence := by
  have := (D₀).property
  exact Atlas.descend_equivalence L.result hT (L.target_inverts _ hT) L.result_equiv

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
