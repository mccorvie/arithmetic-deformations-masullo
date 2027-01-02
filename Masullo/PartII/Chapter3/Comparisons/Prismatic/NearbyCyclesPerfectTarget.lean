module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesPerfectTarget_Adams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAdamsNatural

/-!
# The comparison over a perfect target of the completed Adams base

A map of prisms and bijective target Frobenius suffice. The generator is
the image of the fixed Adams equation. Compatibility with every other
generator, finite coefficient reduction, maps of smooth schemes and
further perfect base change follows for the same isomorphism.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open AlgebraicGeometry Masullo.ADIV Masullo.ADIV.PrimeComparison.Prismatic

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
variable {S : Type u} [CommRing S] {G : GlobalPrism S} (N : Normalization G)

open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology Change

attribute [local instance] HasDerivedCategory.standard

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of (S ⧸ G.I))) [Smooth f]
  (a : completedBP p N ⟶ P)

local notation "X" => bc a (adamsOver p N f)
local notation "sm" => adamsBaseChange_smooth N f a
local notation "o" => orientation N a

/-- Paper: Complete II.3.8.4.1, p. 211. At each positive coefficient
level, nearby cycles are the Laurent Frobenius fixed fibre over the
given perfect target. -/
@[expose] def comparison (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) :
    Rpsi P hp X sm r ≅ fixedAt P X sm r o :=
  adamsNearbyIso N f a o hp (adams_integral N a hp) r

/-- The comparison descends the analytic unit. -/
theorem comparison_descend (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) :
    (comparison N f a hp r).hom ≫ fixedDescent P X sm r o =
      (RmuStar X).map (analyticUnit P X r) :=
  adamsNearbyIso_descend N f a o hp (adams_integral N a hp) r

/-- The comparison agrees with the construction using any other generator. -/
theorem comparison_orientation (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (v : P.obj.prism.Orientation) :
    (comparison N f a hp r).hom ≫ (fixedTransition P X sm r o v).hom =
      (adamsNearbyIso N f a v hp (adams_integral N a hp) r).hom :=
  adamsNearbyIso_transition N f a o hp (adams_integral N a hp) r v

/-- Coefficient reduction commutes with the comparison. -/
theorem comparison_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) :
    (comparison N f a hp (r + 1)).hom ≫ fixedStep P X sm r o =
      RpsiStep P hp X sm r ≫ (comparison N f a hp r).hom :=
  adamsNearbyIso_step N f a o hp (adams_integral N a hp) r

variable {Q : BP.{u} p.val} (b : P ⟶ Q)

local notation "v'" => orientation N (a ≫ b)

/-- Paper: Complete II.3.8.4.1, p. 211. Compatibility with further
perfect base change. -/
theorem comparison_baseChange
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hq : DeltaRing.IsPerfect p.val Q.obj.carrier) (r : ℕ+) :
    (comparison N f a hp r).hom ≫
        fixedChange b (tower a b (adamsOver p N f)) o v' hp hq sm
          (adamsBaseChange_smooth N f (a ≫ b)) r =
      genericChange b (tower a b (adamsOver p N f)) o v' hp hq sm
          (adamsBaseChange_smooth N f (a ≫ b)) r ≫
        (push b (tower a b (adamsOver p N f))).map
          (comparison N f (a ≫ b) hq r).hom :=
  adamsNearbyIso_baseChange N f a o b v' hp hq (adams_integral N a hp) (adams_integral N (a ≫ b) hq) r

variable {Z : Scheme.{u}} (d : Z ⟶ Spec (CommRingCat.of (S ⧸ G.I))) [Smooth d]
  (i : Z ⟶ Y)

/-- Paper: Complete II.3.8.4.1, p. 211. The naturality square for a
morphism of smooth schemes and a simultaneous change of perfect base. -/
theorem comparison_natural (w : i ≫ f = d)
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hq : DeltaRing.IsPerfect p.val Q.obj.carrier) (r : ℕ+) :
    (comparison N f a hp r).hom ≫
        fixedChange b (adamsProjection N f a b d i w) o v' hp hq sm
          (adamsBaseChange_smooth N d (a ≫ b)) r =
      genericChange b (adamsProjection N f a b d i w) o v' hp hq sm
          (adamsBaseChange_smooth N d (a ≫ b)) r ≫
        (push b (adamsProjection N f a b d i w)).map
          (comparison N d (a ≫ b) hq r).hom :=
  adamsNearbyIso_natural N f a o b v' d i w hp hq (adams_integral N a hp) (adams_integral N (a ≫ b) hq) r

local notation:max "C₀" r:arg => modelCoefficients (X) ((Subtype.val p) ^ (PNat.val r))
local notation "H" => DerivedCategory.homologyFunctor

/-- In every degree the affine restriction sends the distinguished section
to the étale unit in the normalization of the affine comparison. -/
theorem comparison_affine (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (n : ℤ) :
    (H _ n).map (nearbyOne X hp sm r) ≫
        (H _ n).map (comparison N f a hp r).hom ≫
        (fixedEtaleSheafIso X o hp r n sm).hom =
      (chartSheafIso X o sm n).inv.app (C₀ r) ≫
        (chartSheaf X o sm).map (chartEtaleUnit X o hp r n) :=
  adamsNearbyIso_affine N f a o hp (adams_integral N a hp) r n

section Unbundled

variable {B' : Type u} [CommRing B'] [DeltaRing p.val B'] {T : Prism p.val B'}
  (g : Prism.Hom (completedBP p N).obj.prism T)

/-- Paper: Complete II.3.8.4.1, p. 211. The sheaf comparison takes a
morphism of prisms into any prism with bijective Frobenius. Boundedness,
a generator and the perfectoid quotient are all consequences. -/
@[expose] def ofPerfect (h : DeltaRing.IsPerfect p.val B') (r : ℕ+) :
    let Y' := bc (arrow N g h) (adamsOver p N f)
    let hs := adamsBaseChange_smooth N f (arrow N g h)
    Rpsi (bundle N g h) h Y' hs r ≅
      fixedAt (bundle N g h) Y' hs r (orientation N (arrow N g h)) :=
  comparison N f (arrow N g h) h r

end Unbundled

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget
