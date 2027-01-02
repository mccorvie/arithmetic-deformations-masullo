module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_SiteUnderlying

/-!
# Restriction on the two actual products

Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The equivalence of
the two sites commutes with étale restriction. Its two vertical arrows
recover the specified restrictions over B.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback Masullo.ADIV.SmallModel
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{0}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "P₀" => completedBP p (JointCompletion.normalization J)
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "TC" => total (CompletedBase (JointCompletion.prism J) p)
local notation "d" => deltaPullback P₀ (overMap π f N p J)


local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "M(" g ")" => markedCharts g N k p J

local notation "Bc" => CommRingCat.of (CompletedBase (JointCompletion.prism J) p)
local notation "Pr(" g ")" => prismaticModel g N p J
local notation "K(" g ")" => KpModel g N k p J
local notation "PM(" g ")" => HomotopyCategory.mk (prismaticAlgebra g N p J)
local notation "KM(" g ")" => HomotopyCategory.mk (KpDerivedAlgebra g N k p J)


local notation "SM(" g ")" => siteModel g N k p J
local notation "SA(" g ")" => HomotopyCategory.mk (KpSiteAlgebra g N k p J)
local notation "ma(" g ")" => homMk (siteEquivalence g N k p J)
local notation "α(" g ")" => homMk (alphaOnSite g N k p J)
local notation "mc(" g ")" => markedCochains g N k p J
local notation "under" => algebraToDerived Bc


variable [Smooth f]


local notation "αX(" g ")" => homMk (siteAlpha g N k p J)

/-- Naturality of the actual equivalences in the homotopy category
of commutative B-algebras. -/
theorem siteAlpha_etale :
    αX(f) ≫ siteRestriction π f N k p J =
      flatSiteAlgebraRestriction π f N p J ≫ αX(π ≫ f) := by
  rw [siteAlpha_eq, siteAlpha_eq, Category.assoc, alphaOnSite_etale,
    ← Category.assoc, flatSiteToPrismaticDerived_etale, Category.assoc]

theorem siteSmall_etale :
    (under).map (siteRestriction π f N k p J) ≫ (siteSmall (π ≫ f) N k p J).hom =
      (siteSmall f N k p J).hom ≫ kpRestrictionSmall π f N k p J := by
  rw [siteSmall_hom, siteSmall_hom, ← Category.assoc, ← (under).map_comp,
    siteRestriction_marked, (under).map_comp, Category.assoc,
    KpAlgebraRestriction_small, Category.assoc]

/-- Paper: Complete II.3.7.1.2, p. 202. The two restrictions used in
the naturality square are the geometric restrictions on the specified
complexes. -/
theorem site_algebra_restriction :
    αX(f) ≫ siteRestriction π f N k p J =
        flatSiteAlgebraRestriction π f N p J ≫ αX(π ≫ f) ∧
    (under).map (flatSiteAlgebraRestriction π f N p J) ≫
        (flatSiteAlgebraSmall (π ≫ f) N p J).hom =
      (flatSiteAlgebraSmall f N p J).hom ≫ deltaPullbackSmall π f N p J ∧
    (under).map (siteRestriction π f N k p J) ≫ (siteSmall (π ≫ f) N k p J).hom =
      (siteSmall f N k p J).hom ≫ kpRestrictionSmall π f N k p J ∧
    (Rs).map ((raise B).map ((under).map (siteRestriction π f N k p J))) ≫
        (siteUnderlying (π ≫ f) N k p J).hom =
      (siteUnderlying f N k p J).hom ≫ (raise Â).map (KpRestriction π f N k p) :=
  ⟨siteAlpha_etale π f N k p J, flatSiteAlgebraRestriction_small π f N p J,
    siteSmall_etale π f N k p J, siteRestriction_underlying π f N k p J⟩

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
