module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Decalage

/-!
# The coherent algebra equivalence from the shared geometric input

Paper: Complete I.3.5.3.1, pp. 102–103. At the canonical period coefficients, tilted acyclicity on each original chart is enough. The comparison is natural on all marked charts, with no separate enlargement or frame-change hypothesis.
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


open DirectComparison.Starred.Frame.Labelled
open GlobalComparison AlmostCech

local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))


attribute [local instance] frameModelNonunit

/-- The specific Kummer comparison on every marked chart, including
arbitrarily many additional units. -/
theorem kummer_of_tilted (X : Marked c)
    (h : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c X.base)
      (FixedCech.affineGenericBase c X.base)) :
    QuasiIso (IntegralLift.kummer c X.frame X.units) := by
  have := DirectComparison.Starred.Frame.integralNonunit c X.frame X.units
  apply (powerLift_iff c X.frame X.units).mp
  apply (powerLift_iff_inflation c X.frame X.units).mpr
  exact DirectComparison.Refinement.inflation_eta c X.frame X.units h

theorem kummer_of_covers (X : Marked c) (h : CoverCriterion c X) :
    QuasiIso (IntegralLift.kummer c X.frame X.units) :=
  kummer_of_tilted c X (DirectComparison.FrameMap.tilted c h)

theorem witt_of_covers (X : Marked c) (h : CoverCriterion c X) :
    WittTest c X :=
  (kummer_iff_test c X h).mp (kummer_of_covers c X h)

theorem integral_of_covers (h : ∀ X, CoverCriterion c X) :
    (integral c).IsEquivalence :=
  (integral_iff_kummer c).mpr (fun X => kummer_of_covers c X (h X))

/-- A single equivalence of diagrams of commutative derived algebras on
nonempty very small charts. Its restriction is equivalent as an entire
arrow to the prescribed marked comparison. -/
theorem descend_of_covers (h : ∀ X, CoverCriterion c X) :
    ∃ (A B : nerve (Unmarked c) ⟶ (D₀).obj) (z : Edge pointOf(A) pointOf(B)),
      z.IsEquivalence ∧
      Equivalent _ (Strings.arrows (F := markedSource c) (G := markedTarget c) (integral c))
        (nerveMap (pr) ≫ Strings.arrows z) :=
  descend_kummer c (fun X => kummer_of_covers c X (h X))


end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
