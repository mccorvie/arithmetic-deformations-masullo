module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeProper
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticPrimePowers
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedHigh
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeComparison

/-!
# Comparison at the Kummer levels and reduction of coefficients

Paper: Complete I.3.5.3.2, pp. 103–104. Specialize the covering
theorem at the geometric base maps of a framed fibre and of the
affinoid circle. Descent along each tower uses the given limit map.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.WholeProper

open CategoryTheory Limits TauCeti
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega AOmega.AlmostCech AOmega.GlobalComparison
open ProperBeta IntegralEtale AnalyticFramedDescent AnalyticFramedComparison
open AnalyticCircleIso KummerCircle AnalyticPrimePowers
open AlgebraicGeometry (Spec)
open scoped NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "Zp" => (AddCommGrpCat.of (ULift (ZMod (Subtype.val p))) : (AddCommGrpCat : Type 2))

section Frame
variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

/-- Constant mod p cohomology vanishes from degree two at the limit. -/
theorem high (n : ℕ) (hi : 2 ≤ n) :
    IsZero ((frameSpaces c F).limitCohomology p.val n) :=
  AnalyticFramedHigh.frameCohomology_isZero_of_obligation F (affineGenericScalars_eq c E)
    (perfectoidCechObligation c _ _) n hi

/-- The actual finite level maps on a nonempty framed fibre. -/
theorem level [Nontrivial (fibreTest c E).R] (m n : ℕ) :
    Function.Bijective (levelMap (fibreTest c E) ((frameAlgebras c F).model m)
      (fibreTest_uniformizer c E) n Zp) := by
  have : NeZero p.val := ⟨hp.out.ne_zero⟩
  exact frameLevel_bijective c F p.val (alpha c F) m n

include F in
/-- The comparison modulo p includes empty generic fibres. -/
theorem modPrime (n : ℕ) : IsIso ((fibreComparison c E n).app Zp) :=
  frameFibre_isIso_modP c F (perfectoidCechObligation c _ _) n

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The prime-power isomorphisms
realize the prescribed maps on the inverse system. -/
@[expose] def primePowerIso (k n : ℕ) :
    (etaleFunctor (Spec (CommRingCat.of (fibreTest c E).R)) n).obj (coefficients p k) ≅
      (siteH (AnalyticEtale.topology (affineGeneric c E)) n).obj (coefficients p k) :=
  fibrePrimePowerIso c E (modPrime c F) k n

theorem primePowerIso_hom (k n : ℕ) :
    (primePowerIso c F k n).hom = (fibreComparison c E n).app (coefficients p k) :=
  fibrePrimePowerIso_hom c E (modPrime c F) k n

theorem primePowerIso_reduce (k n : ℕ) :
    (etaleFunctor (Spec (CommRingCat.of (fibreTest c E).R)) n).map (reduce p k) ≫
      (primePowerIso c F k n).hom =
    (primePowerIso c F (k+1) n).hom ≫
      (siteH (AnalyticEtale.topology (affineGeneric c E)) n).map (reduce p k) :=
  fibrePrimePowerIso_reduce c E (modPrime c F) k n

end Frame

section Circle
local notation "Dc" => fibreTest c circleRing

theorem circleHigh (n : ℕ) (hi : 2 ≤ n) :
    IsZero (circleCohomology c p.val n) :=
  circleCohomology_isZero_of_obligation (affineGenericScalars_eq c circleRing).symm
    (perfectoidCechObligation c _ _) n hi

/-- The comparison at the limit of the circle tower in every degree. -/
theorem circleLimit (n : ℕ) :
    let : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (circleAlpha c p.val n) :=
  circleAlpha_isIso_all_of_fixedCech c (perfectoidCechObligation c _ _) n

theorem circleLevel (m n : ℕ) :
    Function.Bijective
      (levelMap Dc ((circleTower c).model m) (fibreTest_uniformizer c circleRing) n Zp) :=
  circleLevel_bijective_of_obligation (affineGenericScalars_eq c circleRing).symm
    (perfectoidCechObligation c _ _) m n

/-- The prime-power comparison for the affinoid circle itself. -/
theorem circleFibre (k n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (coefficients p k)) :=
  circleFibre_isIso_primePowers_of_tiltedCech c (perfectoidCechObligation c _ _) k n

end Circle
end Masullo.Complete.BettiLattices.FormalGluing.WholeProper
