module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralUnit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalNearby
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicCocontinuous

/-!
# Analytic realization and direct image of the fixed unit

Complete II.3.8.4.1, pp. 211–212. The unit is an isomorphism on the
analytic site. Its direct image therefore gives the comparison before
inverting the restriction of the target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

open NearbyCoverage NearbyCriterion DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)

include o in
/-- The specified analytic unit is invertible on the full adic basis. -/
theorem analyticUnit_isIso (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    IsIso (analyticUnit P X r) :=
  AdicConstants.analyticUnit_isIso_of_arc_fixedUnit X r (fixedUnit_arc X o hp r)

include o in
/-- The direct image of the analytic unit, including the empty generic fibre. -/
theorem direct_isIso (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    IsIso ((RmuStar X).map (analyticUnit P X r)) := by
  have := analyticUnit_isIso X o hp r
  infer_instance

/-- Coefficient reduction for the direct image comparison prior to descent. -/
theorem direct_step (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    (RmuStar X).map (analyticUnit P X (r + 1)) ≫
        (RmuStar X).map ((analyticRealization X).map (Q.map (fixedPresheafStep P X r))) =
      RpsiStep P hp X hs r ≫ (RmuStar X).map (analyticUnit P X r) :=
  ((RmuStar X).map_comp _ _).symm.trans
    ((congrArg (RmuStar X).map (analyticUnit_step P X r)).trans ((RmuStar X).map_comp _ _))

local notation "𝒥" => Functor.inducedTopology (etaleCharts X o) (JEt X)

/-- Both local tests for the direct image hold at each formal chart. -/
theorem chartDirect_local (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X)
    (r : ℕ+) (n : ℤ) :
    LocallyBijectiveOn (𝒥) (fun _ => True) (chartDirect X o r n) :=
  (chartDirect_iff X o hs r).mp
    ((directImage_iff X (AdicConstants.generic_isCocontinuous X) r).mp
      (direct_isIso X o hp r)) n

/-- Paper: Complete II.3.8.4.1, p. 211. The remaining necessary and
sufficient condition on the induced formal charts is descent of the target. -/
theorem nearby_iff_chartDescent (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    (∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r)) ↔
      ∀ n : ℤ, LocallyBijectiveOn (𝒥) (fun _ => True) (chartDescent X o hp r n) := by
  rw [nearby_iff X o hp hR hs r (AdicConstants.generic_isCocontinuous X)]
  exact and_iff_left (chartDirect_local X o hp hs r)

/-- The actual descended comparison is automatically an isomorphism
once the given restriction of the target is invertible. -/
theorem nearby_iff_descent (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    (∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r)) ↔
      IsIso (fixedDescent P X hs r o) := by
  refine ⟨fun h => h.choose, fun h => ⟨h, ?_⟩⟩
  exact (bsNearbyMap_isIso_iff P hp hR o X hs r).mpr (direct_isIso X o hp r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
