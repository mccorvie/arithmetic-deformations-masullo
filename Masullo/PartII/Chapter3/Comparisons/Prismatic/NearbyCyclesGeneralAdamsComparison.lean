module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAdams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralComparison

/-!
# Base changed completed Adams pullbacks and finite coefficient comparison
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

open AlgebraicGeometry Masullo.ADIV Masullo.ADIV.PrimeComparison.Prismatic
open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology

attribute [local instance] HasDerivedCategory.standard

variable {S : Type u} [CommRing S] {G : GlobalPrism S} (N : Normalization G)
  {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of (S ⧸ G.I))) [Smooth f]
  (a : completedBP p N ⟶ P) (o : P.obj.prism.Orientation)

local notation "X" => bc a (adamsOver p N f)
local notation "sm" => adamsBaseChange_smooth N f a

/-- Paper: Complete II.3.8.4.1, p. 211. Descent and the named comparison
on the completed Adams pullback after the given perfect base change. -/
theorem adamsNearby (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (r : ℕ+) :
    ∃ _ : IsIso (fixedDescent P X sm r o), IsIso (bsNearbyMap P hp hR o X sm r) :=
  nearby_general X o hp hR sm r

/-- Paper: Complete II.3.8.4.1, p. 211. The canonical comparison on the
small formal étale site of the base changed Adams pullback. -/
@[expose] def adamsNearbyIso (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (r : ℕ+) :
    Rpsi P hp X sm r ≅ fixedAt P X sm r o :=
  nearbyIso X o hp hR sm r

theorem adamsNearbyIso_descend (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (r : ℕ+) :
    (adamsNearbyIso N f a o hp hR r).hom ≫ fixedDescent P X sm r o =
      (RmuStar X).map (analyticUnit P X r) :=
  nearbyIso_descend X o hp hR sm r

theorem adamsNearbyIso_transition (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (r : ℕ+)
    (v : P.obj.prism.Orientation) :
    (adamsNearbyIso N f a o hp hR r).hom ≫ (fixedTransition P X sm r o v).hom =
      (adamsNearbyIso N f a v hp hR r).hom :=
  nearbyIso_transition X o hp hR sm r v

theorem adamsNearbyIso_step (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (r : ℕ+) :
    (adamsNearbyIso N f a o hp hR (r + 1)).hom ≫ fixedStep P X sm r o =
      RpsiStep P hp X sm r ≫ (adamsNearbyIso N f a o hp hR r).hom :=
  nearbyIso_step X o hp hR sm r

local notation:max "C₀" r:arg => modelCoefficients (X) ((Subtype.val p) ^ (PNat.val r))
local notation "H" => DerivedCategory.homologyFunctor

/-- The comparison on the completed Adams pullback respects the normalized
section in the affine computation. -/
theorem adamsNearbyIso_affine (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (r : ℕ+) (n : ℤ) :
    (H _ n).map (nearbyOne X hp sm r) ≫
        (H _ n).map (adamsNearbyIso N f a o hp hR r).hom ≫
        (fixedEtaleSheafIso X o hp r n sm).hom =
      (chartSheafIso X o sm n).inv.app (C₀ r) ≫
        (chartSheaf X o sm).map (chartEtaleUnit X o hp r n) :=
  nearbyIso_affine X o hp hR sm r n

end Masullo.Foundations.PrismaticSite.NearbyAssembly
