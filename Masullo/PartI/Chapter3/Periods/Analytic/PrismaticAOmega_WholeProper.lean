module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedComparison
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Beta
import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeComparison

/-!
# Analytification on framed affines and smooth proper models

Paper: Complete I.3.5.3.2–3, pp. 103–104. Apply the chart criterion
and ordered descent to the specified finite maps, then compare the
inverse limits in their finite analytic coordinates.
-/

public section

namespace Masullo.Complete.BettiLattices.FormalGluing.WholeProper

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega AOmega.AlmostCech AOmega.GlobalComparison AOmega.IntegralQPeriod
open ProperBeta IntegralEtale AnalyticFramedDescent AnalyticFramedComparison

attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime]

section Charts

variable (c : Cyclo p)

/-- Paper: Complete I.3.5.3.2, p. 103. The comparison modulo p at the
Kummer limit of a nonempty framed fibre is invertible in all degrees. -/
theorem alpha [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    [Nontrivial (fibreTest c E).R] (n : ℕ) :
    let : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (frameAlpha c F p.val n) :=
  frameAlpha_isIso_all c F (perfectoidCechObligation c _ _) n

/-- Paper: Complete I.3.5.3.2, p. 103. Every framed fibre, including an
empty one, has the prime-power comparison in all degrees. -/
theorem fibre (A : smoothZ.FullSubcategory) (G : VerySmallFrame A.obj) (k n : ℕ) :
    IsIso ((fibreComparison c A n).app (coefficients p k)) :=
  fibreComparison_isIso_of_covers c (Marked.coverCriterion c) A G k n

end Charts

open AOmega.InvertMu ProperBetaBMS57 AnalyticModel

variable {N : ℕ+} {Z : Scheme.{0}}
  (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))) (d : PeriodData N p)
  [IsProper g]

local notation "c" => cyclo d

/-- Paper: Complete I.3.5.3.2, p. 103. The comparison on a marked open
is an isomorphism compatible with restriction from the proper model. -/
theorem completedSquare (s : Smooth g) (X : Marked c) (j : Spec X.base.obj ⟶ Z) (k n : ℕ) :
    IsIso ((fibreComparison c X.base n).app (coefficients p k)) ∧
    (finiteEtaleMap (genericChart g d j) n).app (coefficients p k) ≫
      (finiteEtaleMap (sp (fibrePoint c X.base)) n).app (coefficients p k) ≫
      (fibreComparison c X.base n).app (coefficients p k) =
    (algToAn (model d g s).genericCover n).app (coefficients p k) ≫
      (analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c X.base)
        (completedChart g d j s ≫ (realization (model d g s)).hom) n).app (coefficients p k) :=
  completed_square_of_cover g d s X j (Marked.coverCriterion c X) k n

include d

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. Ordered descent gives
the finite comparison for every presentation of the generic fibre. -/
theorem finite (s : Smooth g) (E : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N))) (n : ℕ) :
    ProperBetaMaster.FiniteComparison p g E n :=
  OrderedProperModel.finiteComparison_of_covers g d s E n (Marked.coverCriterion c)

/-- Paper: Complete I.3.5.3.2, p. 103. The map of the model itself is
an isomorphism for every exponent and cohomological degree. -/
theorem modelMap (s : Smooth g) (k n : ℕ) : IsIso (finiteMap d g s k n) :=
  let E := ProperBeta.schemeCover (pullback.snd g (EtaleComparison.padicSpec p N))
  (finiteMap_iff g d s E k n).mpr (finite g d s E n k)

/-- Paper: Complete I.3.5.3.2, p. 103. Analytification of the generic
cover used by the integral model is invertible at each level. -/
theorem genericCover (s : Smooth g) (k n : ℕ) :
    IsIso (algToAnEtale (model d g s).genericCover k n) :=
  OrderedProperBeta.genericCover_iso d g s inferInstance (Marked.coverCriterion c) k n

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The map into compatible
families of analytic classes is bijective. -/
theorem integral (s : Smooth g) (E : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N))) (n : ℕ) :
    Function.Bijective (ProperBetaMaster.toAnalytic p g E n) :=
  ProperBetaMaster.toAnalytic_bijective p g E n (finite g d s E n)

end Masullo.Complete.BettiLattices.FormalGluing.WholeProper
