module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Factor
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Away
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Object
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Constants

/-!
# Surjectivity of the comparison map in degree one from the perfectoid Čech inputs

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5; Sch1 Theorem 9.3. The
surjectivity of `α∞` in degree one is deduced from `PerfectoidCechData` for a collection of
pro-étale objects which contains the perfectoid circle `U∞ = circleCover c`.

* `circleUnitH_eq_zero`: the map `H¹(U∞, ℤ/p) ⟶ H¹(U∞, 𝒪̂^♭)` is zero. It factors through
  `H¹(U∞, 𝒪̂^+♭)`, which is killed by `p♭` by `PerfectoidCechData.higher`, and `p♭` is invertible on
  `𝒪̂^♭`. The vanishing of `H¹(U∞, 𝒪̂^♭)` is not used.
* `tiltEval_surjective`: the tilt of `B∞` maps onto the sections of `𝒪̂^♭` over `U∞`. This uses
  `PerfectoidCechData.evaluation` and the quasi-compactness of `U∞`.
* `circleAlpha_one_surjective_of_cechData`, `circleAlpha_one_surjective_of_obligation`: surjectivity of
  `α∞ : H¹(Spec B∞, ℤ/p) ⟶ H¹(U∞, ℤ/p)`.

The maps `plusEval` and `tiltEval` are given by the same formulas as `circleSectionPlus` and
`circleSection`, whose definitions are not visible in this file. The statements for the latter two maps
which follow from their public properties are `circleSection_surjective_of_plus` and
`circleAlpha_one_surjective_of_plus`.

Scope: `PerfectoidCechData` and `PerfectoidCechObligation` are hypotheses and are not proved here. The
quasi-compactness of `U∞`, the regularity of `p♭` and the membership of `U∞` among the affinoid
perfectoid objects are proved.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison (affineGenericScalars
  affineGenericScalars_coordinate)
open KummerCircle TorsorDescent ArtinSchreier AnalyticCover AnalyticASRoot AnalyticCoker
open Masullo.Complete.BettiLattices.ProperBeta
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open scoped NormedField Valued nonZeroDivisors
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

section Parameter

/-- The element `p♭` is not a unit of the tilt of the integers of `C`, since its sharp is `p`. -/
theorem primeFlat_nonunit : ¬ IsUnit (primeFlat c) := fun h ↦ by
  have h' := h.map (PreTilt.untilt (O := 𝒪[c.C]) (p := p.val))
  rw [untilt_primeFlat] at h'
  exact (Cyclo.nonunit c).out h'

/-- The element `p♭` of the tilt of the integers of `C` is not zero. -/
theorem primeFlat_ne_zero : primeFlat c ≠ 0 := fun h ↦ by
  have h' := (congrArg (PreTilt.untilt (O := 𝒪[c.C]) (p := p.val)) h).symm.trans (untilt_primeFlat c)
  exact prime_ne c (h'.symm.trans PreTilt.untilt_zero)

end Parameter

variable [PeriodPair c]

local notation "T" => TorusRing c 1
local notation "Dc" => fibreTest c circleRing
local notation "hn" => test_noetherian (fibreTest c circleRing)
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)
local notation "Sc" => analyticData (Test.space Dc) (test_noetherian Dc)
local notation "Γc" => analyticPlus (Test.space Dc)

/-- The global section `p♭` of `𝒪̂^+♭` on the pro-étale site of the circle. -/
@[expose] def circleFlat : GlobalSection (circleTilted c).obj :=
  tiltParameter Sc Γc c (circleScalars c) (primeFlat c)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. The section `p♭` of `𝒪̂^+♭` is a
nonzerodivisor on every pro-étale object of the circle. -/
theorem circleFlat_regular : ∀ X, (circleFlat c).val X ∈ ((circleTilted c).obj.obj X)⁰ :=
  tilted_regular Sc c Γc (circleScalars c) (circle_stageGeometry c).regular (primeFlat c)
    (primeFlat_ne_zero c)

/-- The section `p♭` is invertible in `𝒪̂^♭`. -/
theorem circleFlat_unit (X) :
    IsUnit (((circleToRational c).hom.app X).hom ((circleFlat c).val X)) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ((circleFlat c).val X))
    ((circleFlat c).val X)).map ((awayToSheaf (circleTilted c) (circleFlat c)).app X).hom

/-- The prime `p` is zero in `𝒪̂^+♭`. -/
theorem circleTilted_prime (X) : (p.val : (circleTilted c).obj.obj X) = 0 := by
  refine coefficient_ext Sc Γc p.val fun n ↦ ?_
  have h : classHom Sc Γc p X.unop (p.val : (integralPresheaf Sc Γc).obj X) = 0 :=
    (circle_stageGeometry c).classHom_zero.mpr dvd_rfl
  have h1 := (map_natCast (classHom Sc Γc p X.unop) p.val).symm.trans h
  exact (map_natCast (coefficient Sc Γc p.val n X) p.val).trans (h1.trans (map_zero _).symm)

section First

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(ii). **Classes of degree one become
zero in the rational tilted sheaf**, if multiplication by `p♭` is zero on the first cohomology of
`𝒪̂^+♭` over `U∞`. -/
theorem circleUnitH_of_killed
    (h : (objectCohomology Pro (circleCover c) 1).map (multiply (circleTilted c) (circleFlat c)) = 0)
    (y : circleCohomology c p.val 1) : circleUnitH c y = 0 :=
  unit_class_eq_zero Pro p.val (circleCover c) (circleToRational c) (circleTilted_prime c)
    (circleRational_prime c) (circleFlat c) (circleFlat_unit c) h y

variable {c}

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(ii). Multiplication by `p♭` is zero on
the first cohomology of `𝒪̂^+♭` over `U∞`: this is `PerfectoidCechData.higher` at `U∞` for the
element `p♭`. The hypothesis `hu` says that the structure map `u` induces the integral scalars which
define `p♭`. -/
theorem circleFlat_kills {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) :
    (objectCohomology Pro (circleCover c) 1).map
      (multiply (circleTilted c) (circleFlat c)) = 0 := by
  have h := H.higher hB 1 one_pos (primeFlat c) (primeFlat_nonunit c)
  rw [hu] at h
  exact h

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(ii). **The map
`H¹(U∞, ℤ/p) ⟶ H¹(U∞, 𝒪̂^♭)` is zero.** -/
theorem circleUnitH_eq_zero {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) (y : circleCohomology c p.val 1) :
    circleUnitH c y = 0 := circleUnitH_of_killed c (circleFlat_kills hu H hB) y

end First

section Zero

/-- The prime `p` is not a unit in the completed integral functions on `U∞`. -/
theorem circleCover_nonunit :
    ¬ IsUnit (p.val : analyticPlusRing (test_noetherian Dc) p.val (circleCover c)) := fun h ↦ by
  have h1 := h.map (circleBridge c).toRingHom
  have h2 := (map_natCast (circleBridge c).toRingHom p.val) ▸ h1
  exact (Pair.fact_not_isUnit_natCast (p := p.val) (circlePair c)).out h2

/-- The element `p♭` of the integral tilt of `B∞`. -/
@[expose] def torusFlat : ((circlePair c).tilt (p := p.val)).plus :=
  parameter c (structureScalars c (circleStages c) (circleScalars c))

theorem torusFlat_uniformizer : IsPseudoUniformizer (torusFlat c).val :=
  parameter_uniformizer c _ (isPseudoUniformizer_iff.mpr
    ⟨(circleLimitRing c).isUnit_natCast, Fact.out⟩)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. The evaluation of the integral tilt of `B∞`
in the sections of `𝒪̂^+♭` over `U∞`, given by the integral functions on the Kummer tower. -/
@[expose] def plusEval : ((circlePair c).tilt (p := p.val)).plus →+*
    (circleTilted c).obj.obj (op (circleCover c)) := integralEval (circleStages c)

theorem plusEval_flat : plusEval c (torusFlat c) = (circleFlat c).val (op (circleCover c)) :=
  integralEval_prime c (circleStages c) (circleScalars c)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5; Sch1 Theorem 9.3. The evaluation of the tilt
of `B∞` in the sections of `𝒪̂^♭` over `U∞`. -/
@[expose] def tiltEval : uniformTilt p.val T →+* (circleRational c).obj.obj (op (circleCover c)) :=
  tiltSection (circleStages c) (torusFlat_uniformizer c) (plusEval_flat c)

theorem tiltEval_integral (x : ((circlePair c).tilt (p := p.val)).plus) :
    tiltEval c x.val = ((circleToRational c).hom.app (op (circleCover c))).hom (plusEval c x) :=
  tiltSection_integral (circleStages c) (torusFlat_uniformizer c) (plusEval_flat c) x

/-- Clearing denominators on the quasi-compact object `U∞`. -/
private theorem surjective_of_plus {δ : ((circlePair c).tilt (p := p.val)).plus}
    (hδ : IsPseudoUniformizer δ.val)
    (f : ((circlePair c).tilt (p := p.val)).plus →+* (circleTilted c).obj.obj (op (circleCover c)))
    (g : uniformTilt p.val T →+* (circleRational c).obj.obj (op (circleCover c)))
    (hf : f δ = (circleFlat c).val (op (circleCover c)))
    (hg : ∀ x, g x.val = ((circleToRational c).hom.app (op (circleCover c))).hom (f x))
    (h : Function.Surjective f) : Function.Surjective g := fun z ↦ by
  obtain ⟨N, x, hx⟩ := away_exists_denominator (circleTilted c) (circleFlat c)
    (circleFlat_regular c) (circleCover_quasiCompact c) z
  obtain ⟨a, rfl⟩ := h x
  have hx : g a.val = z * g δ.val ^ N := by
    rw [hg, hg, hf]
    exact hx
  have hu := hδ.isUnit.pow N
  refine ⟨a.val * hu.unit⁻¹.val, (hu.map g).mul_left_injective ?_⟩
  change g (a.val * hu.unit⁻¹.val) * g (δ.val ^ N) = z * g (δ.val ^ N)
  rw [← map_mul, mul_assoc, hu.val_inv_mul, mul_one, map_pow]
  exact hx

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. **Sections of `𝒪̂^♭` from sections of
`𝒪̂^+♭`.** If the integral tilt of `B∞` maps onto the sections of `𝒪̂^+♭` over `U∞`, the tilt of `B∞`
maps onto the sections of `𝒪̂^♭` over `U∞`. -/
theorem tiltEval_surjective_of_plus (h : Function.Surjective (plusEval c)) :
    Function.Surjective (tiltEval c) :=
  surjective_of_plus c (torusFlat_uniformizer c) _ _ (plusEval_flat c) (tiltEval_integral c) h

/-- The statement of `tiltEval_surjective_of_plus` for the maps `circleSectionPlus` and
`circleSection`. -/
theorem circleSection_surjective_of_plus (h : Function.Surjective (circleSectionPlus c)) :
    Function.Surjective (circleSection c) :=
  surjective_of_plus c (circleParameter_uniformizer c) _ _ (circleSectionPlus_parameter c)
    (circleSection_integral c) h

variable {c}

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(i). **The sections of `𝒪̂^+♭` over the
perfectoid circle are the integral tilt of `B∞`.** This is `PerfectoidCechData.evaluation` at `U∞`. -/
theorem plusEval_bijective {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) :
    Function.Bijective (plusEval c) := by
  have hN : Fact (¬ IsUnit (p.val : analyticPlusRing hn p.val (circleCover c))) :=
    ⟨circleCover_nonunit c⟩
  have h := H.evaluation hB (specialMap_unfolded hn (circleCover c) hN.out)
  exact @integralEval_bijective _ _ _ Sc (circleCover c) _ Γc p hp _ _ _ _ _ _ _ _ _ _ _ _ _
    (circleStages c) _ hN h

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5. **The tilt of `B∞` maps onto the
sections of `𝒪̂^♭` over the perfectoid circle.** -/
theorem tiltEval_surjective {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) :
    Function.Surjective (tiltEval c) :=
  tiltEval_surjective_of_plus c (plusEval_bijective H hB).2

end Zero

section Main

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The restriction to the explicit
cover of the section given by an element `a` of the tilt of `B∞` is of the form `s ^ p - s`. -/
theorem tiltEval_root {P : Pair T} {a : uniformTilt p.val T} {n : ℕ}
    {B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj n)} (e : UntiltModel c P a B₀) :
    ∃ s : (circleRational c).obj.obj (op (circleTorsorCover c B₀)), s ^ p.val - s =
      ((circleRational c).obj.map (circleTorsorMap c B₀).op).hom (tiltEval c a) :=
  ⟨_, artinSchreier_rational (circleStages c) (torsorStages c e) (torsorHom c P a)
    (circleTorsorMap c B₀) _ (torsorMap_represents c) (torsorStages_base c e)
    (torusFlat_uniformizer c) (plusEval_flat c) a _ (untilt_root_equation P (circlePair c) a)⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. If the symbol `i(m)` is the section
given by an element `a` of the tilt of `B∞`, the boundary of `m` is in the image of `α∞`. The boundary
vanishes on the explicit cover of `U∞` on which the Artin–Schreier root of `a` is a section. -/
theorem circleAlpha_of_tiltEval (m : CircleQuotient c) (a : uniformTilt p.val T)
    (h : circleSymbol c m = tiltEval c a) :
    circleBoundary c m ∈ Set.range (circleAlpha c p.val 1) := by
  obtain ⟨n, B₀, e, -, -, -, hi, -, -⟩ := circle_analytic_root c (circlePair c) a
  refine hi _ ((circle_restrict_iff c m (circleTorsorMap c B₀)).mpr ?_)
  obtain ⟨s, hs⟩ := tiltEval_root c e
  exact ⟨s, hs.trans (congrArg ((circleRational c).obj.map (circleTorsorMap c B₀).op).hom h.symm)⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Surjectivity of `α∞` in degree one
from the two evaluations.** The first hypothesis is that `H¹(j)` is zero on `H¹(U∞, ℤ/p)`. The second
is that the tilt of `B∞` maps onto the sections of `𝒪̂^♭` over `U∞`. -/
theorem circleAlpha_one_surjective_of_eval
    (h₁ : ∀ y : circleCohomology c p.val 1, circleUnitH c y = 0)
    (h₂ : Function.Surjective (tiltEval c)) : Function.Surjective (circleAlpha c p.val 1) :=
  fun y ↦ by
    obtain ⟨m, rfl⟩ := circle_exists_lift c y (h₁ y)
    obtain ⟨a, ha⟩ := h₂ (circleSymbol c m)
    exact circleAlpha_of_tiltEval c m a ha.symm

/-- The statement of `circleAlpha_one_surjective_of_eval` for the map `circleSectionPlus`, deduced from
`AnalyticCoker.circleAlpha_one_surjective`. -/
theorem circleAlpha_one_surjective_of_plus
    (h₁ : ∀ y : circleCohomology c p.val 1, circleUnitH c y = 0)
    (h₂ : Function.Surjective (circleSectionPlus c)) :
    Function.Surjective (circleAlpha c p.val 1) :=
  circleAlpha_one_surjective c h₁ fun z ↦ by
    obtain ⟨a, ha⟩ := circleSection_surjective_of_plus c h₂ z
    exact ⟨a, 0, by rw [zero_pow hp.out.ne_zero, sub_zero, add_zero, ha]⟩

variable {c}

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5; Sch1 Theorem 9.3. **Surjectivity of
`α∞` in degree one from the perfectoid Čech data.** Let `B` be a collection of pro-étale objects as in
`PerfectoidCechData` which contains `U∞`. The map `α∞ : H¹(Spec B∞, ℤ/p) ⟶ H¹(U∞, ℤ/p)` is
surjective. -/
theorem circleAlpha_one_surjective_of_cechData
    {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) :
    Function.Surjective (circleAlpha c p.val 1) :=
  circleAlpha_one_surjective_of_eval c (circleUnitH_eq_zero hu H hB) (tiltEval_surjective H hB)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
**Surjectivity of `α∞` in degree one from the perfectoid Čech obligation.** The perfectoid circle
belongs to the collection of `PerfectoidCechObligation` because it is affinoid perfectoid
(`circleCover_admissible`). The equation `hu` is about the structure map only. It is proved for the
two structure maps used in the project in the next two theorems. -/
theorem circleAlpha_one_surjective_of_obligation
    {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c hn u) : Function.Surjective (circleAlpha c p.val 1) := by
  obtain ⟨B, hB, H⟩ := h
  exact circleAlpha_one_surjective_of_cechData hu H (hB _ (circleCover_admissible c))

variable (c)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleAlpha_one_surjective_of_obligation` for the structure map of the tilted Čech comparison. The
only hypothesis is `PerfectoidCechObligation`. -/
theorem circleAlpha_one_surjective_of_tiltedCech
    (h : PerfectoidCechObligation c hn (TiltedCech.affineGenericBase c circleRing)) :
    Function.Surjective (circleAlpha c p.val 1) :=
  circleAlpha_one_surjective_of_obligation (affineGenericScalars_coordinate c circleRing).symm h

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleAlpha_one_surjective_of_obligation` for the structure map of the fixed frame Čech comparison. The
only hypothesis is `PerfectoidCechObligation`. -/
theorem circleAlpha_one_surjective_of_fixedCech
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c circleRing)) :
    Function.Surjective (circleAlpha c p.val 1) :=
  circleAlpha_one_surjective_of_obligation (affineGenericScalars_eq c circleRing).symm h

end Main
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
