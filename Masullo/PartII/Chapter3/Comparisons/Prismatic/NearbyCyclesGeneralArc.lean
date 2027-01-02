module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPerfectArc
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicAffine
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicCocontinuous

/-!
# Arc descent on smooth affine formal models

The two fixed-point inputs to the generic comparison hold without
any crystalline-base hypothesis. In particular the actual formal
nearby-cycles assertion is equivalent to the formal restriction of
the analytic comparison on finite constants.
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


open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology AdicConstants
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)
local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation "F" => Functor.mapDerivedCategory (formalSheaf X)

/-- Paper: Complete II.3.8.4.1, p. 211. The actual normalized map to
punctured constants is an isomorphism at every smooth affine over X. -/
theorem fixedToConstants_affine (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+)
    {R : CommAlgCat.{u} (A ⧸ J)} (x : target P R ⟶ X) (h : Algebra.Smooth (A ⧸ J) R) :
    IsIso ((evalAt P X (affineModel x)).mapDerivedCategory.map (fixedToConstants X o hp r)) := by
  obtain ⟨D, _, _⟩ := NearbyAffine.exists_laurentChart o h x
  exact PerfectChart.arc_with_cech x o D hp r

/-- On a smooth formal target the normalized arc unit is an equivalence
after restriction and sheafification on the formal étale site. -/
theorem fixedToConstants_formal (hp : DeltaRing.IsPerfect p.val A)
    (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso ((F).map (fixedToConstants X o hp r)) :=
  formalSheaf_isIso_of_affine X o hs _ fun _ x h _ => fixedToConstants_affine X o hp r x h

private theorem remove_inv {B C : Type*} [Category* B] [Category* C] (L : B ⥤ C)
    {U W Y : B} (g : U ⟶ W) (h : Y ⟶ W) [IsIso h] (q : IsIso (L.map (g ≫ inv h))) :
    IsIso (L.map g) := by
  rw [Functor.map_comp, isIso_comp_right_iff] at q
  exact q

private theorem remove_left {B C : Type*} [Category* B] [Category* C] (L : B ⥤ C)
    {U W Y : B} (g : U ⟶ W) (h : W ⟶ Y) (q : IsIso (L.map g)) :
    IsIso (L.map (g ≫ h)) ↔ IsIso (L.map h) := by
  rw [Functor.map_comp, isIso_comp_left_iff]

include o in
/-- The specified arc unit of the fixed presheaf, before identifying
its target with the arc reflection of finite constants. -/
theorem fixedArcUnit_formal (hp : DeltaRing.IsPerfect p.val A)
    (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso ((F).map ((arcUnit X).app (K r))) := by
  have h := fixedToConstants_formal X o hp hs r
  have := fixedUnit_sections X o hp r
  exact remove_inv (F) ((arcUnit X).app (K r)) ((arcSections X).map (fixedUnit P X r)) h

/-- Paper: Complete II.3.8.4.1, p. 211. The sole remaining comparison
is the analytic comparison on the finite constants, sheafified on
the small formal étale site. The equivalence concerns the given maps. -/
theorem nearby_iff_constants (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    (∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r)) ↔
      IsIso ((F).map (genericComparison X (p.val ^ r.val))) := by
  rw [nearby_iff_descent, fixedDescent, nearbyRestriction_eq, descentPremap]
  have h := fixedArcUnit_formal X o hp hs r
  exact (remove_left _ _ _ h).trans
    (genericUnit_iff_genericComparison X r (fixedUnit_arc X o hp r))


end Masullo.Foundations.PrismaticSite.NearbyAssembly
