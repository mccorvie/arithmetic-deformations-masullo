module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticHigherVanishing_Away
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticHigherVanishing_Basis
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticHigherVanishing_Object
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticHigherVanishing_Roots
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Constants

/-!
# Higher cohomology of the perfectoid circle

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemma 5.5; Sch1 Theorem 9.3. Let `U∞ = circleCover c` be
the perfectoid circle and `𝒪̂^♭ = 𝒪̂^+♭[1/p♭]` the rational tilted sheaf.

* `rational_isZero`: on the pro-étale site of an analytic adic space over `C`, the sheaf `𝒪̂^+♭[1/a]` has no
  higher cohomology on the objects of a collection as in `PerfectoidCechData` which are presented by affinoid
  charts. Here `a` is a nonunit of the tilt of the integers of `C`.
* `circleRational_isZero`, `circleSlice_subsingleton`: `H^n(U∞, 𝒪̂^♭)` vanishes for all `n ≥ 1`.
* `CircleLocalRoots`: Artin–Schreier equations over `𝒪̂^♭` have local solutions on all objects over `U∞`.
* `circleCohomology_isZero`, `circleAlpha_isIso`: under `PerfectoidCechData` and `CircleLocalRoots` the groups
  `H^n(U∞, ℤ/p)` vanish for `n ≥ 2`, and `α∞ : H^n(Spec B∞, ℤ/p) ⟶ H^n(U∞, ℤ/p)` is an isomorphism for `n ≥ 2`.
* `circleAlpha_isIso_of_obligation` and its two special cases: the same with `PerfectoidCechObligation`.

Scope: there are two separate hypotheses, and neither is proved here. The first is `PerfectoidCechData` or
`PerfectoidCechObligation`. It is about the integral functions modulo `p`, and it is the only hypothesis for the
vanishing of the cohomology of `𝒪̂^♭`. The second is `CircleLocalRoots`. It is used only to pass from `𝒪̂^♭` to
`ℤ/p`. It does not follow from `circle_kernel`, and not from `circle_analytic_root` either, which gives a root
of one section on one covering of `U∞`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison (affineGenericScalars
  affineGenericScalars_coordinate)
open KummerCircle AnalyticASRoot AnalyticCoker
open Masullo.Complete.BettiLattices.ProperBeta
open scoped NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

section General
variable {X : AdicSpace.{0}}

/-- The global section of the integral tilted sheaf given by an element of the tilt of the integers of `C`. -/
@[expose] def scalarSection (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (a : PreTilt 𝒪[c.C] p.val) :
    GlobalSection (analyticTilted hX p.val).obj where
  val U := ((analyticTiltScalars c (geometricScalars c u) hX).app U).hom (ULift.up a)
  map_val f := (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((analyticTiltScalars c (geometricScalars c u) hX).naturality f)) (ULift.up a)).symm

theorem powerMap_scalarSection (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (a : PreTilt 𝒪[c.C] p.val) :
    powerMap (analyticTilted hX p.val) (scalarSection c hX u a) 1 =
      scalarAction (F := analyticTilted hX p.val)
        (analyticTiltScalars c (geometricScalars c u) hX) a := by
  apply Sheaf.hom_ext
  ext U x
  change (analyticTilted hX p.val).obj.obj U at x
  exact congrArg (· * x) (pow_one ((scalarSection c hX u a).val U))

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(ii); Sch1 Theorem 9.3. **Vanishing of the
higher cohomology of the rational tilted sheaf.** Let `B` be a collection as in `PerfectoidCechData` and let
`Y` in `B` be presented by affinoid charts. For a nonunit `a` of the tilt of the integers of `C`, the sheaf
`𝒪̂^+♭[1/a]` has no cohomology over `Y` in positive degrees. Every class comes from a term of the colimit
`𝒪̂^+♭ ⟶ 𝒪̂^+♭ ⟶ ⋯` along multiplication by `a`, and dies in the next term. -/
theorem rational_isZero {hX : X.IsLocallyNoetherianAnalytic}
    {u : X ⟶ (Analytification.ground c.C).space} {B : Set (AnalyticProEtale X hX)}
    (H : PerfectoidCechData c hX u B) {Y : AnalyticProEtale X hX} (hY : Y ∈ B)
    (hc : Y ∈ charts (analyticData X hX) (affinoids X)) (a : PreTilt 𝒪[c.C] p.val) (ha : ¬ IsUnit a)
    (n : ℕ) (hn : 0 < n) :
    IsZero ((objectCohomology (ProEtale.analyticTopology X hX) Y n).obj
      (additiveSheaf (awaySheaf (analyticTilted hX p.val) (scalarSection c hX u a)))) :=
  away_derived_zero _ _ _ (charts_preservesColimit hX Y hc n _)
    ((congrArg (fun k ↦ (objectCohomology (ProEtale.analyticTopology X hX) Y n).map k)
      (powerMap_scalarSection c hX u a)).trans (H.higher hY n hn a ha))

end General

/-- The element `p♭` of the tilt of the integers of `C` is not a unit, since its sharp is `p`. -/
theorem primeFlat_not_isUnit : ¬ IsUnit (primeFlat c) := fun h ↦ by
  have h' := h.map (PreTilt.untilt (O := 𝒪[c.C]) (p := p.val))
  rw [untilt_primeFlat] at h'
  exact (Cyclo.nonunit c).out h'

section Circle
variable [PeriodPair c]

local notation "Dc" => fibreTest c circleRing
local notation "hn" => test_noetherian (fibreTest c circleRing)
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)

variable {c}

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(ii); Sch1 Theorem 9.3. **The cohomology of
`𝒪̂^♭` over the perfectoid circle vanishes in all positive degrees**, as derived functors of the sections over
`U∞`. The hypothesis `hu` says that the structure map `u` induces the integral scalars which define `p♭`. -/
theorem circleRational_isZero {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) (n : ℕ) (hi : 0 < n) :
    IsZero ((objectCohomology Pro (circleCover c) n).obj (circleAdditive c)) := by
  have h := rational_isZero c H hB (circleCover_charts c) (primeFlat c) (primeFlat_not_isUnit c) n hi
  unfold scalarSection at h
  simp only [hu] at h
  exact h

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(ii); Sch1 Theorem 9.3. **The groups
`H^n(U∞, 𝒪̂^♭)` vanish for `n ≥ 1`**, as the cohomology of the slice over `U∞`. -/
theorem circleSlice_subsingleton {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) (n : ℕ) (hi : 0 < n) :
    Subsingleton (Sheaf.H.{2} (circleSlice c) n) :=
  slice_subsingleton Pro (circleCover c) n hi (circleAdditive c) (circleRational_isZero hu H hB)

variable (c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The local Artin–Schreier hypothesis.**
For every pro-étale object `U` over `U∞` and every section `a` of `𝒪̂^♭` over `U`, the equation `y ^ p - y = a`
has a solution on a covering of `U`. This is a hypothesis of the theorems below. -/
@[expose] def CircleLocalRoots : Prop := LocalRoots (circleRational c) p.val (circleCover c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The local Artin–Schreier hypothesis is
equivalent to the statement that `φ(x) = x ^ p - x` is an epimorphism of `𝒪̂^♭` on the slice over `U∞`. -/
theorem circleLocalRoots_iff_epi : CircleLocalRoots c ↔
    Epi (slicePhi (circleRational c) p.val (circleRational_prime c) (circleCover c)) :=
  localRoots_iff_epi _ _ _ _

/-- If `φ` is an epimorphism on the whole pro-étale site of the circle, the local hypothesis holds. -/
theorem circleLocalRoots_of_epi (h : Epi (circlePhi c)) : CircleLocalRoots c :=
  localRoots_of_epi p.val (circleRational_prime c) (circleCover c) h

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Vanishing of `H^n(U∞, ℤ/p)` from the
vanishing for `𝒪̂^♭`.** The first hypothesis is the vanishing of `H^n(U∞, 𝒪̂^♭)` for `n ≥ 1`, and the second
is the local Artin–Schreier hypothesis. -/
theorem circleCohomology_isZero_of_vanishing
    (hv : ∀ n, 0 < n → Subsingleton (Sheaf.H.{2} (circleSlice c) n)) (hr : CircleLocalRoots c)
    (n : ℕ) (hi : 2 ≤ n) : IsZero (circleCohomology c p.val n) :=
  have h := constant_subsingleton p.val (circleRational_prime c) (circleCover c) (circleRational_nontrivial c)
    (circleRational_idempotents c) hr hv n hi
  @AddCommGrpCat.isZero_of_subsingleton _ h

variable {c}

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS Lemma 5.5; Sch1 Theorem 9.3. **The groups
`H^n(U∞, ℤ/p)` vanish for `n ≥ 2`**, under the perfectoid Čech hypothesis and the local Artin–Schreier
hypothesis. -/
theorem circleCohomology_isZero {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) (hr : CircleLocalRoots c)
    (n : ℕ) (hi : 2 ≤ n) : IsZero (circleCohomology c p.val n) :=
  circleCohomology_isZero_of_vanishing c (circleSlice_subsingleton hu H hB) hr n hi

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS Lemma 5.5; Sch1 Theorem 9.3. **The comparison map in
degrees at least two.** Under the perfectoid Čech hypothesis and the local Artin–Schreier hypothesis,
`α∞ : H^n(Spec B∞, ℤ/p) ⟶ H^n(U∞, ℤ/p)` is an isomorphism for `n ≥ 2`. Both groups are zero. -/
theorem circleAlpha_isIso {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    {B : Set (AnalyticProEtale (Test.space Dc) (test_noetherian Dc))}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (H : PerfectoidCechData c hn u B) (hB : circleCover c ∈ B) (hr : CircleLocalRoots c)
    (n : ℕ) (hi : 2 ≤ n) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) :=
  (circleAlpha_isIso_iff c n hi).mpr (circleCohomology_isZero hu H hB hr n hi)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleAlpha_isIso` with `PerfectoidCechObligation`. The perfectoid circle belongs to the collection of the
obligation because it is affinoid perfectoid (`circleCover_admissible`). -/
theorem circleAlpha_isIso_of_obligation {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c hn u) (hr : CircleLocalRoots c) (n : ℕ) (hi : 2 ≤ n) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) := by
  obtain ⟨B, hB, H⟩ := h
  exact circleAlpha_isIso hu H (hB _ (circleCover_admissible c)) hr n hi

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleSlice_subsingleton` with `PerfectoidCechObligation`. The local Artin–Schreier hypothesis is not used. -/
theorem circleSlice_subsingleton_of_obligation
    {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c hn u) (n : ℕ) (hi : 0 < n) :
    Subsingleton (Sheaf.H.{2} (circleSlice c) n) := by
  obtain ⟨B, hB, H⟩ := h
  exact circleSlice_subsingleton hu H (hB _ (circleCover_admissible c)) n hi

variable (c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleAlpha_isIso_of_obligation` for the structure map of the tilted Čech comparison. -/
theorem circleAlpha_isIso_of_tiltedCech
    (h : PerfectoidCechObligation c hn (TiltedCech.affineGenericBase c circleRing))
    (hr : CircleLocalRoots c) (n : ℕ) (hi : 2 ≤ n) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) :=
  circleAlpha_isIso_of_obligation (affineGenericScalars_coordinate c circleRing).symm h hr n hi

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleAlpha_isIso_of_obligation` for the structure map of the fixed frame Čech comparison. -/
theorem circleAlpha_isIso_of_fixedCech
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c circleRing))
    (hr : CircleLocalRoots c) (n : ℕ) (hi : 2 ≤ n) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) :=
  circleAlpha_isIso_of_obligation (affineGenericScalars_eq c circleRing).symm h hr n hi

end Circle
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
