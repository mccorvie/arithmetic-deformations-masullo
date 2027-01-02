module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_SiteComparison

/-!
# Underlying small complexes and units of the site comparison

Paper: Complete II.3.7.1.2, pp. 202–204. Identify the actual
equivalence over B in the small derived category, then over Â.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback Masullo.ADIV.SmallModel
open Masullo.Foundations.PrismaticSite
open UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  [Smooth f]

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "TC" => total B
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "U" => raise Â
local notation "FS" => siteAlgebra f N k p J
local notation "FT" => Functor.obj TC FS
local notation "M₀" => markedCochains f N k p J
local notation "KS" => KpModel f N k p J
local notation "KA" => KpDerivedAlgebra f N k p J
local notation "under" => algebraToDerived Bc


local notation "SM" => siteModel f N k p J
local notation "SA" => KpSiteAlgebra f N k p J
local notation "PM" => prismaticModel f N p J
local notation "PA" => prismaticAlgebra f N p J
local notation "α₀" => alphaAlgebra f N k p J
local notation "αM" => alphaDerived f N k p J
local notation "αS" => siteEquivalence f N k p J



local notation "FA" => flatSiteDerivedAlgebra f N p J
local notation "pr" => flatSiteToPrismaticDerived f N p J
local notation "cmp" => flatSiteAlphaDerived f N k p J
local notation "aS" => alphaOnSite f N k p J
local notation "Fm" => HomotopyCategory.mk FA
local notation "Sm" => HomotopyCategory.mk SA
local notation "Pm" => HomotopyCategory.mk PA

/-- Underlying small complex of the completed factorial product over B. -/
def siteSmall : (under).obj Sm ≅ KpSmall f N k p J := by
  have := (TotalLoc.derivedAlgebras Bc).property
  have := (siteEquivalence_isEquivalence f N k p J).isIso_homotopyCategoryHomMk
  exact (under).mapIso (asIso (homMk αS)) ≪≫ KpAlgebraSmall f N k p J

theorem siteSmall_hom :
    (siteSmall f N k p J).hom = (under).map (homMk αS) ≫ (KpAlgebraSmall f N k p J).hom := by rfl

theorem siteAlpha_small :
    (under).map (homMk (siteAlpha f N k p J)) ≫ (siteSmall f N k p J).hom =
      (flatSiteAlgebraSmall f N p J).hom ≫ (alphaSmall f N k p J).hom := by
  rw [siteSmall_hom, ← Category.assoc, ← (under).map_comp, siteAlpha_marked]
  exact flatSiteAlphaDerived_small f N k p J

theorem siteAlpha_completed :
    (restrictSmall N p J).map ((under).map (homMk (siteAlpha f N k p J))) ≫
        (restrictSmall N p J).map (siteSmall f N k p J).hom ≫ (KpSmallUnderlying f N k p J).hom =
      (restrictSmall N p J).map (flatSiteAlgebraSmall f N p J).hom ≫
        (adamsAlphaSmall f N k p J).hom := by
  rw [siteSmall_hom, Functor.map_comp, Category.assoc, ← Category.assoc,
    ← (restrictSmall N p J).map_comp, ← (under).map_comp, siteAlpha_marked]
  exact flatSiteAlphaDerived_restrictSmall f N k p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical α from
the flat prismatic site to the completed factorial site is an equivalence
in derived commutative B-algebras. Its underlying maps are the specified
ones, including the unit from the original site. -/
theorem site_algebra_comparison :
    (siteAlpha f N k p J).IsEquivalence ∧
    (under).map (homMk (siteAlpha f N k p J)) ≫ (siteSmall f N k p J).hom =
      (flatSiteAlgebraSmall f N p J).hom ≫ (alphaSmall f N k p J).hom ∧
    (restrictSmall N p J).map ((under).map (homMk (siteAlpha f N k p J))) ≫
        (restrictSmall N p J).map (siteSmall f N k p J).hom ≫ (KpSmallUnderlying f N k p J).hom =
      (restrictSmall N p J).map (flatSiteAlgebraSmall f N p J).hom ≫
        (adamsAlphaSmall f N k p J).hom ∧
    prismaticUnitSmall f N p J ≫ (adamsAlphaSmall f N k p J).hom = KpUnit f N k p ∧
    (Rs).map ((raise B).map ((under).map (homMk (siteAlpha f N k p J)))) ≫
      (siteUnderlying f N k p J).hom =
    (Rs).map (flatSiteAlgebraUnderlying f N p J).hom ≫ (canonicalAlpha f N k p J).hom :=
  ⟨siteAlpha_isEquivalence f N k p J, siteAlpha_small f N k p J, siteAlpha_completed f N k p J,
    adamsAlphaSmall_unit f N k p J, siteAlpha_underlying f N k p J⟩

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
