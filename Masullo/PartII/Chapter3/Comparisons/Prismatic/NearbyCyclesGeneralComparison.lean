module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGeneric
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralArc
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSection

/-!
# General nearby cycles and the normalized canonical comparison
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

open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology

attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)

/-- Paper: Complete Theorem II.3.8.4.1, pp. 211–212. Descent of the specified
fixed points and invertibility of the canonical nearby cycles map over an
arbitrary perfect base prism with integral perfectoid residue. -/
theorem nearby_general (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) :=
  (nearby_iff_constants X o hp hR hs r).mpr (Analytic.constants_formal o hs _)

/-- The actual descent map needed to form the nearby cycles comparison. -/
theorem fixedDescent_general (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso (fixedDescent P X hs r o) :=
  (nearby_general X o hp hR hs r).choose

/-- Paper: Complete Theorem II.3.8.4.1, pp. 211–212. The comparison
isomorphism with the direction and underlying morphism of BS Theorem 9.1. -/
@[expose] def nearbyIso (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    Rpsi P hp X hs r ≅ fixedAt P X hs r o := by
  letI := fixedDescent_general X o hp hR hs r
  letI : IsIso (bsNearbyMap P hp hR o X hs r) := (nearby_general X o hp hR hs r).choose_spec
  exact asIso (bsNearbyMap P hp hR o X hs r)

/-- The comparison uses the named map for every choice of the descent instance. -/
theorem nearbyIso_hom (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+)
    [IsIso (fixedDescent P X hs r o)] :
    (nearbyIso X o hp hR hs r).hom = bsNearbyMap P hp hR o X hs r := rfl

theorem nearbyIso_descend (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    (nearbyIso X o hp hR hs r).hom ≫ fixedDescent P X hs r o =
      (RmuStar X).map (analyticUnit P X r) := by
  have := fixedDescent_general X o hp hR hs r
  exact bsNearbyMap_descend P hp hR o X hs r

/-- Change of generator acts by the specified transition. -/
theorem nearbyIso_transition (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+)
    (v : P.obj.prism.Orientation) :
    (nearbyIso X o hp hR hs r).hom ≫ (fixedTransition P X hs r o v).hom =
      (nearbyIso X v hp hR hs r).hom := by
  have := fixedDescent_general X o hp hR hs r
  have := fixedDescent_general X v hp hR hs r
  exact bsNearbyMap_transition P hp hR o v X hs r

/-- Reduction along the coefficient tower on the two sides of the comparison. -/
theorem nearbyIso_step (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    (nearbyIso X o hp hR hs (r + 1)).hom ≫ fixedStep P X hs r o =
      RpsiStep P hp X hs r ≫ (nearbyIso X o hp hR hs r).hom := by
  have := fixedDescent_general X o hp hR hs r
  have := fixedDescent_general X o hp hR hs (r + 1)
  exact bsNearbyMap_step P hp hR o X hs r

local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation "H" => DerivedCategory.homologyFunctor

/-- The scalar maps to the normalized affine étale section in clause c3. -/
theorem nearbyIso_affine (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+)
    (n : ℤ) :
    (H _ n).map (nearbyOne X hp hs r) ≫ (H _ n).map (nearbyIso X o hp hR hs r).hom ≫
        (fixedEtaleSheafIso X o hp r n hs).hom =
      (chartSheafIso X o hs n).inv.app (C₀ r) ≫
        (chartSheaf X o hs).map (chartEtaleUnit X o hp r n) := by
  have := fixedDescent_general X o hp hR hs r
  exact bsNearbyMap_one_affine X o hp hR hs r n

end Masullo.Foundations.PrismaticSite.NearbyAssembly
