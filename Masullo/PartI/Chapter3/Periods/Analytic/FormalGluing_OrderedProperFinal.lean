module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Marked
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Etale
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization_Final
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedFiniteMap
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedGeometry
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedOpenMap
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedProperModel
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_PuncturedProducts

/-!
# Finite comparison from the marked covering criterion

Paper: Complete I.3.5.3.2–3, pp. 103–104. The ordered intersections give
both the product decomposition of each integral level and the completed
opens on which to test the comparison. The same cycle normalization works
on these opens and at the terminal object of the proper generic fibre.
-/

public section

namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedProperModel

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega.InvertMu
open AOmega.IntegralQPeriod (Marked)
open ProperAnalytic OrderedCochains ShiftedResolution

attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section Descent

private theorem tupleFormula {X : Scheme.{0}} (U : Scheme.OpenCover.{0} X)
    [Finite U.I₀] [∀ i, IsAffine (U.X i)] :
    TupleFormula U :=
  fun n t => ProperPunctured.tupleRingMap_lift U (n := n) t

private theorem sourceIdentities (m : ℕ) [NeZero m] (X : Scheme.{0}) :
    OrderedOpenMap.SourceIdentities m X where
  cycles n := (representative_eq m X n).symm
  classes n z := sectionClass_carry m X n z

open TauCeti TauCeti.Huber in
private theorem affinoid_iso (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R]
    {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) (i : ℕ) (A : AddCommGrpCat.{1})
    (h : Function.Bijective (affinoidMap D hp i A)) :
    IsIso ((affinoidComparison D hp i).app A) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (congrArg Function.Bijective (funext (affinoidComparison_apply D hp i A))).mpr h

private theorem global_quasi_of_covers {N : ℕ+} {Z : Scheme.{0}}
    {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
    {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : ProperAnalytic.Atlas g d)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (k : ℕ) :
    QuasiIso (globalMap M k (resolution M k)) := by
  have ht := tupleFormula (AnalyticModel.modelCover g d M.smooth M.W)
  have products : TupleProducts M := tupleRingMap_limit _ ht
  refine global_quasi_of_charts M k (resolution M k) (compatible M ht)
    (disjointUnion_of_tupleRingMap M products) ?_
  intro n x
  refine OrderedOpenMap.chartMap_quasi M k (resolution M k) n x (sourceIdentities _ _)
    (shiftClass_spliced _) (shiftClass_spliced _) ?_
  exact fun i => affinoid_iso _ _ i _ (affinoidMap_bijective M n x covers k i)

end Descent

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. For a smooth proper scheme,
the marked covering criterion implies that the specified algebraic-to-analytic
map on constant prime-power coefficients is invertible in every degree,
for any presentation of the generic fibre and including exponent zero. -/
theorem finiteComparison_of_covers {N : ℕ+} {Z : Scheme.{0}}
    (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))) [IsProper g]
    {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p) (s : Smooth g)
    (E : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N))) (n : ℕ)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) :
    ProperBetaMaster.FiniteComparison p g E n := by
  let M := ProperAnalytic.atlas g d s
  refine finiteComparison_of_global_quasi M E n (resolution M)
    (fun _ => shiftClass_spliced _) (fun _ => shiftClass_spliced _)
    (fun _ => (representative_eq _ _ n).symm) ?_ (global_quasi_of_covers M covers)
  intro k z
  exact (shiftedEquiv_cycles _ p k n z).trans (sectionClass_carry _ _ n z)

end Masullo.Complete.BettiLattices.FormalGluing.OrderedProperModel
