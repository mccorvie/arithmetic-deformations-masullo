module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticHigherVanishing
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsError
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift

/-!
# The comparison map of the perfectoid circle in all degrees

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 §3 and Theorem 9.3. Let `U∞` be the perfectoid
Kummer cover of the analytic circle, and let `α∞ : H^n(Spec B∞, ℤ/p) ⟶ H^n(U∞, ℤ/p)` be the comparison map.

* `circleLocalRoots`: Artin–Schreier equations over `𝒪̂^♭` have local solutions on all objects over `U∞`. There
  is no hypothesis.
* `circlePhi_slice_epi`: the map `x ↦ x ^ p - x` is an epimorphism of `𝒪̂^♭` on the slice over `U∞`.
* `circleAlpha_isIso_all`: `α∞` is an isomorphism in every degree, under `PerfectoidCechObligation`.
* `circleAlpha_isIso_all_of_tiltedCech`, `circleAlpha_isIso_all_of_fixedCech`: the two structure maps which are
  in use.
* `circleAlpha_iso_square`: the isomorphism in the square with the comparison map of the circle itself.

Scope: the only hypothesis of the isomorphism is `PerfectoidCechObligation` on the circle. The statement is about
`U∞`. By itself it does not give the comparison for the circle. The descent to the levels of the Kummer tower and to
the circle is proved in `FormalGluing_AnalyticCircleIso_Descent`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison (affineGenericScalars
  affineGenericScalars_coordinate)
open KummerCircle AnalyticASRoot AnalyticCoker AnalyticHigherVanishing AnalyticSurjection
open Masullo.Complete.BettiLattices.ProperBeta
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open scoped NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "Dc" => fibreTest c circleRing
local notation "hn" => test_noetherian (fibreTest c circleRing)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Local Artin–Schreier roots over the
perfectoid circle.** For every pro-étale object `U` over `U∞` and every section `a` of `𝒪̂^♭` over `U`, the
equation `y ^ p - y = a` has a solution on a covering of `U`. The equation is solved at one coefficient of the
tilt by a finite étale covering and a tower of `p`-power roots, and the error is removed by a convergent series. -/
theorem circleLocalRoots : CircleLocalRoots c := by
  intro U f a
  exact AnalyticLocalRootsError.circleLocalRoots_of_coefficientRoots c
    (fun _ _ b d ↦ AnalyticLocalRoots.circle_numerator_root c b d) f a

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map `x ↦ x ^ p - x` is an epimorphism of
`𝒪̂^♭` on the slice over `U∞`. -/
theorem circlePhi_slice_epi :
    Epi (slicePhi (circleRational c) p.val (circleRational_prime c) (circleCover c)) :=
  (circleLocalRoots_iff_epi c).mp (circleLocalRoots c)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The square `circleAlpha_square`, solved for the
algebraic restriction map: if `α∞` is an isomorphism, the restriction from the circle to `Spec B∞` is the comparison map
of the circle, followed by the pullback to `U∞` and the inverse of `α∞`. -/
theorem circleAlpha_iso_square (r : ℕ) [NeZero r] (n : ℕ) [IsIso (circleAlpha c r n)] :
    (affineEtale r n).map (circleToLimit c) =
      (fibreComparison c circleRing n).app (Zm r) ≫ circleToCover c r n ≫ inv (circleAlpha c r n) :=
  ((IsIso.eq_comp_inv _).mpr (circleAlpha_square c r n)).trans (Category.assoc _ _ _)

variable {c}

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3. **The groups
`H^n(U∞, ℤ/p)` vanish for `n ≥ 2`** under `PerfectoidCechObligation`. -/
theorem circleCohomology_isZero_of_obligation {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c hn u) (n : ℕ) (hi : 2 ≤ n) :
    IsZero (circleCohomology c p.val n) :=
  circleCohomology_isZero_of_vanishing c (circleSlice_subsingleton_of_obligation hu h) (circleLocalRoots c) n hi

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3. **The comparison map
of the perfectoid circle is an isomorphism in every degree**:
`α∞ : H^n(Spec B∞, ℤ/p) ⟶ H^n(U∞, ℤ/p)`. The hypothesis is `PerfectoidCechObligation` on the circle, for a structure
map `u` which induces the integral scalars that define `p♭`. In degree zero it is not used. In degree one it
gives the surjectivity, and in degrees at least two both groups are zero. -/
theorem circleAlpha_isIso_all {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c hn u) (n : ℕ) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) := by
  let : NeZero p.val := ⟨hp.out.ne_zero⟩
  match n with
  | 0 => exact circleAlpha_zero_isIso c p.val
  | 1 =>
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(AddCommGrpCat.mono_iff_injective _).mp (circleAlpha_one_mono c p.val),
        circleAlpha_one_surjective_of_obligation hu h⟩
  | n + 2 => exact circleAlpha_isIso_of_obligation hu h (circleLocalRoots c) (n + 2) (Nat.le_add_left 2 n)

variable (c)

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleAlpha_isIso_all` for the structure map of the tilted Čech comparison. -/
theorem circleAlpha_isIso_all_of_tiltedCech
    (h : PerfectoidCechObligation c hn (TiltedCech.affineGenericBase c circleRing)) (n : ℕ) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) :=
  circleAlpha_isIso_all (affineGenericScalars_coordinate c circleRing).symm h n

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 Theorem 9.3.
`circleAlpha_isIso_all` for the structure map of the fixed frame Čech comparison. -/
theorem circleAlpha_isIso_all_of_fixedCech
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c circleRing)) (n : ℕ) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) :=
  circleAlpha_isIso_all (affineGenericScalars_eq c circleRing).symm h n

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
