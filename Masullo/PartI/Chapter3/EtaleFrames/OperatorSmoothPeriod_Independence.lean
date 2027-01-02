module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.CoverTaylorQData

/-!
# Removing the choice of a framed principal cover

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the canonical q-crystalline comparison on finite affine covers to the actual totalizations.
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


theorem independent_of_cover : RefinementTest c :=
  independent c (coverTaylorQData c)

theorem smooth_totalizations (h : ∀ X, Marked.CoverCriterion c X) :
    ∃ (T : Total (envelopes c)) (L : Extension (compareFamilies (integral c)) T)
      (A B : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (z : Edge pt(A) pt(B)),
      Equivalent _ (Strings.arrows L.result) (nerveMap Atlas.projection ≫ Strings.arrows z) ∧
      z.IsEquivalence :=
  compare_totalizations c h (independent_of_cover c)

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
