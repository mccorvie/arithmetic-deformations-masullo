module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Base
import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover

/-!
# The integral comparison on the Čech diagrams of principal covers

Paper: Complete I.3.5.3.1, pp. 102–103. The integral edge on tuples
is an equivalence. The actual map of total complexes is an isomorphism,
and the equivalence of derived algebras descends along atlas refinement.
Identifying the target diagram with the formal diagram is a separate step.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory CategoryTheory.MonoidalClosed OperatorDescent
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

namespace Principal.Tuple

open Masullo.ADII.Higher AlgebraRoof.Family CechLimit

local notation "D₀" => TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

/-- The specified integral edge before Čech totalization. -/
theorem integralEquivalence : (integral c).IsEquivalence :=
  integral_equivalence c (Marked.coverCriterion c)

/-- The comparison extends to each chosen totalization of envelopes. -/
theorem onTotal (T : Total (envelopes c)) :
    Nonempty (Extension (compareFamilies (integral c)) T) :=
  on_total c (Marked.coverCriterion c) T

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The totalized integral edge
descends to an equivalence on smooth rings. -/
theorem smoothTotalizations :
    ∃ (T : Total (envelopes c)) (L : Extension (compareFamilies (integral c)) T)
      (A B : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (z : Edge pt(A) pt(B)),
      Equivalent _ (Strings.arrows L.result) (nerveMap Atlas.projection ≫ Strings.arrows z) ∧
      z.IsEquivalence :=
  smooth_totalizations c (Marked.coverCriterion c)

/-- The map to the divided Witt complex has the required rowwise property. -/
theorem goodWitt : Rows.Good (toWitt c) :=
  good_witt c (Marked.coverCriterion c)

/-- The specified fraction on the small total complexes is invertible. -/
theorem totalComparison_isIso : IsIso (totalComparison c) := by
  have := (good_envelope c).isIso
  have := (goodWitt c).isIso
  rw [totalComparison, Rows.ratio]
  infer_instance

/-- The actual comparison after changing universes. -/
theorem strictComparison_isIso : IsIso (strictComparison c) :=
  strictComparison_iso c (Marked.coverCriterion c)

/-- The simultaneous realization of the Čech span on all principal covers. -/
theorem periodRealization :
    Nonempty (Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)) :=
  period_realization c (Marked.coverCriterion c)

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
