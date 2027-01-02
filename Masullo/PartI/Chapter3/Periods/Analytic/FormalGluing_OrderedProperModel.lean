module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Comparison

/-!
# Finite comparison on the ordered proper model

Paper: Complete I.3.5.3.2–3, pp. 103–104. Choose the finite framed cover before
completing, then use one resolution of the analytic constant at each precision.
The ordered comparison separates the product calculation on the integral model
from its preservation on puncturing and the two identifications on cohomology.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedProperModel

open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.IntegralQPeriod (Marked)
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale
open ProperPunctured ProperAnalytic AnalyticModel OrderedCochains
open scoped NormedField Valued TensorProduct

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic Atlas.chart_open HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p}

section Atlas
variable (M : Atlas g d)

local notation "c" => cyclo d
local notation "D" => ModelCover.genericCover (model d g M.smooth)
local notation "Y" => SchemeCover.space D
local notation "U" => modelCover g d M.smooth M.W
local notation "A(" x ")" => integralRing g M.smooth (M.W.affine_meet (M.labels x))
local notation "L(" x ")" => fibreTest c A(x)
local notation "C(" k ")" => IntegralEtale.coefficients p k

/-- The integral product assertion concerns the specified maps from the ring
of the whole simplex, before completion or localization. -/
@[expose] def TupleProducts : Prop :=
  ∀ n : SimplexCategory, Nonempty (IsLimit
    (Fan.mk ((chartRings U).obj n) (tupleRingMap U (n := n))))

section Chart
variable (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι)

/-- Paper: Complete I.3.5.3.2, p. 103. Extend the frame of the first vertex
to the integral meet. The tuple has a vertex even when the meet is empty. -/
@[expose] def frame : VerySmallFrame (A(x)).obj :=
  tupleFrame M.W M.framed (n := n) x

/-- The map to the spectrum used for the ordered chart is the structure
map of the affinoid comparison at its terminal étale object. -/
theorem chartPoint_eq :
    chartPoint M n x =
      ((functionSpace L(x)).obj (AnalyticEtale.base (test_noetherian L(x)))).hom := by
  open Masullo.Foundations.PrismaticSite.ProEtale in
    change Spec.map (testFunctions L(x)).inv =
      Spec.map ((testFunctions L(x)).inv ≫ globalFunctions.map (𝟙 (op (Test.space L(x)))))
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Paper: Complete I.3.5.3.2, p. 103. The covering criteria give bijectivity
on the test ring of this very chart. The empty fibre case is included in
the framed comparison, so no marking of a zero ring is required. -/
theorem affinoidMap_bijective (covers : ∀ X, Marked.CoverCriterion c X) (k i : ℕ) :
    Function.Bijective (affinoidMap L(x) (fibreTest_uniformizer c A(x)) i
      (AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k))))) := by
  have h := AnalyticFramedComparison.fibreComparison_isIso_of_covers c covers A(x)
    (frame M n x) k i
  rw [← AnalyticFramedDescent.fibreComparison_apply]
  exact (ConcreteCategory.isIso_iff_bijective _).mp h

end Chart

/-- A single injective resolution at this precision serves both the terminal
object and every open. The coefficient at exponent zero is also allowed. -/
@[expose] def resolution (k : ℕ) :
    InjectiveResolution (ShiftedResolution.analyticConstant Y (p.val ^ k)) :=
  ProperAnalytic.Cover.resolution Y C(k)

variable (k : ℕ) (J : InjectiveResolution (ShiftedResolution.analyticConstant
  (SchemeCover.space (ModelCover.genericCover (model d g (Atlas.smooth M)))) (p.val ^ k)))

/-- The open comparison needed for descent, at the exact test ring and
coefficient of each ordered chart. -/
@[expose] def OpenComparison : Prop :=
  ∀ (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι),
    (∀ i, Function.Bijective (affinoidMap L(x) (fibreTest_uniformizer c A(x)) i C(k))) →
      QuasiIso (OrderedCochains.chartMap M k J n x)

section Evaluation
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
attribute [local instance] atlasCocontinuous
local notation "V(" x ")" => ProperAnalytic.obj (locallyNoetherian D)
  (M.chart (M.W.affine_meet (M.labels x)))
local notation "P" => Support.sect (Support.shifted J.cocomplex)
local notation "R(" x ")" => Spec (CommRingCat.of (Test.R L(x)))

/-- Identify the open endpoint from a formula on classes in the chosen
coordinates of the open. At degree zero both shifted groups vanish.
In positive degrees use the terminal map of the affinoid itself. -/
theorem openComparison_of_formula
    (h : ∀ (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι) (i : ℕ),
      ∃ e : ((P).obj (op V(x))).homology (i+1) ≃+
        Sheaf.H.{2} (ShiftedResolution.analyticConstant (Test.space L(x)) (p.val ^ k)) i,
      ∀ z, e (homologyMap (localMap (m := p.val ^ k) J V(x)
        ((functionSpace L(x)).obj (AnalyticEtale.base (test_noetherian L(x)))).hom) (i+1) z) =
        affinoidMap L(x) (fibreTest_uniformizer c A(x)) i C(k)
          (shiftedEquiv p k R(x) i z)) :
    OpenComparison M k J := by
  intro n x hb
  rw [OrderedCochains.chartMap, chartPoint_eq]
  refine (quasiIso_iff _).mpr fun j => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  cases j with
  | zero =>
    have hz : IsZero (((P).obj (op V(x))).homology 0) :=
      ShortComplex.isZero_homology_of_isZero_X₂ (((P).obj (op V(x))).sc 0)
        ((evaluate V(x)).map_isZero (isZero_zero _))
    exact (bigTorsion_zero (p.val ^ k) Generic.integers R(x)).isIso hz _
  | succ i =>
    obtain ⟨e, he⟩ := h n x i
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have hbHom := e.symm.bijective.comp ((hb i).comp (shiftedEquiv p k R(x) i).bijective)
    exact (congrArg Function.Bijective (funext fun z => e.symm_apply_eq.mpr (he z).symm)).mp hbHom

end Evaluation

/-- The terminal comparison needed in one cohomological degree. -/
@[expose] def TerminalComparison (i : ℕ) : Prop :=
  QuasiIso (globalMap M k J) → IsIso (finiteMap d g M.smooth k i)

/-- Use the terminal classes of the shifted resolution with no change of
sign. A formula on classes suffices for the terminal comparison. -/
theorem terminalComparison_of_formula (i : ℕ)
    (h : ∀ z, ShiftedResolution.terminalClasses (AnalyticEtale.topology Y) J
      (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) i
      (homologyMap (globalMap M k J) (i+1) z) =
        finiteMap d g M.smooth k i (shiftedEquiv p k (padicFiber p g) i z)) :
    TerminalComparison M k J i := by
  intro hq
  let e := ShiftedResolution.terminalClasses (AnalyticEtale.topology Y) J
    (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) i
  have he := e.bijective.comp
    (ConcreteCategory.bijective_of_isIso (homologyMap (globalMap M k J) (i+1)))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff _ (shiftedEquiv p k (padicFiber p g) i).bijective).mp
  exact (congrArg Function.Bijective (funext h)).mp he

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Apply ordered Čech descent to
the actual chart comparisons, followed by evaluation at the terminal object. -/
theorem finiteMap_isIso (covers : ∀ X, Marked.CoverCriterion c X)
    (ht : Compatible M ∧ TupleProducts M)
    (hd : TupleProducts M → DisjointUnion M)
    (ha : OpenComparison M k J) (i : ℕ) (he : TerminalComparison M k J i) :
    IsIso (finiteMap d g M.smooth k i) :=
  he (global_quasi_of_charts M k J ht.1 (hd ht.2)
    (fun n x => ha n x (affinoidMap_bijective M n x covers k)))

end Atlas

section Proper
variable (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))) [IsProper g]
  (d : PeriodData N p)

local notation "chosen(" s ")" => ProperAnalytic.atlas g d s

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. Choose the framed atlas of
the given smooth proper scheme and one resolution for each prime power.
The result applies to any presentation of its geometric generic fibre. -/
theorem finiteComparison (s : Smooth g)
    (E : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N))) (i : ℕ)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X)
    (ht : Compatible chosen(s) ∧ TupleProducts chosen(s))
    (hd : TupleProducts chosen(s) → DisjointUnion chosen(s))
    (he : ∀ k, TerminalComparison chosen(s) k (resolution chosen(s) k) i)
    (ha : ∀ k, OpenComparison chosen(s) k (resolution chosen(s) k)) :
    ProperBetaMaster.FiniteComparison p g E i :=
  fun k => (finiteMap_iff g d s E k i).mp
    (finiteMap_isIso chosen(s) k (resolution chosen(s) k) covers ht hd (ha k) i (he k))

end Proper
end Masullo.Complete.BettiLattices.FormalGluing.OrderedProperModel
