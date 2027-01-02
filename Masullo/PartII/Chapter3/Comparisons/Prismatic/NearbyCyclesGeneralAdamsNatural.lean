module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeCompletion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAdamsComparison

/-!
# Naturality of the completed Adams comparison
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

open Change

variable {Q : BP.{u} p.val} (b : P ⟶ Q) (v : Q.obj.prism.Orientation)

local notation "B" => Q.obj.carrier
local notation "I" => Q.obj.prism.ideal

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Change the chosen perfect
base by any further map of perfect prisms. The projection uses the composite
base map at every level of the formal tower. -/
theorem adamsNearbyIso_baseChange (hp : DeltaRing.IsPerfect p.val A)
    (hq : DeltaRing.IsPerfect p.val B)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J))
    (hS : Perfectoid.IsIntegralPerfectoid p.val (B ⧸ I)) (r : ℕ+) :
    (adamsNearbyIso N f a o hp hR r).hom ≫
        fixedChange b (tower a b (adamsOver p N f)) o v hp hq sm
          (adamsBaseChange_smooth N f (a ≫ b)) r =
      genericChange b (tower a b (adamsOver p N f)) o v hp hq sm
          (adamsBaseChange_smooth N f (a ≫ b)) r ≫
        (push b (tower a b (adamsOver p N f))).map
          (adamsNearbyIso N f (a ≫ b) v hq hS r).hom :=
  nearbyIso_natural _ _ _ _ hp hq hR hS sm (adamsBaseChange_smooth N f (a ≫ b)) r

variable {Z : Scheme.{u}} (d : Z ⟶ Spec (CommRingCat.of (S ⧸ G.I))) [Smooth d]
  (i : Z ⟶ Y)

/-- The completed Adams pullback of a morphism over the original base. -/
@[expose] def adamsMap (w : i ≫ f = d) : adamsOver p N d ⟶ adamsOver p N f :=
  completedMap (P := completedBP p N) (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    i w

/-- The map on the completed Adams targets induced by a morphism of
schemes and a further perfect base change, simultaneously. -/
@[expose] def adamsProjection (w : i ≫ f = d) :
    (forgetBase b).obj (bc (a ≫ b) (adamsOver p N d)) ⟶ X :=
  towerMap a b _ (adamsMap (p := p) N f d i w)

theorem adamsNearbyIso_natural (w : i ≫ f = d) (hp : DeltaRing.IsPerfect p.val A)
    (hq : DeltaRing.IsPerfect p.val B)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J))
    (hS : Perfectoid.IsIntegralPerfectoid p.val (B ⧸ I)) (r : ℕ+) :
    (adamsNearbyIso N f a o hp hR r).hom ≫
        fixedChange b (adamsProjection N f a b d i w) o v hp hq sm
          (adamsBaseChange_smooth N d (a ≫ b)) r =
      genericChange b (adamsProjection N f a b d i w) o v hp hq sm
          (adamsBaseChange_smooth N d (a ≫ b)) r ≫
        (push b (adamsProjection N f a b d i w)).map
          (adamsNearbyIso N d (a ≫ b) v hq hS r).hom :=
  nearbyIso_natural _ _ _ _ hp hq hR hS sm (adamsBaseChange_smooth N d (a ≫ b)) r

end Masullo.Foundations.PrismaticSite.NearbyAssembly
