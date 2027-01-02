module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Alpha

/-!
# Étale compatibility for the completed factorial algebra

Paper: Complete II.3.7.1.2, p. 202. The restriction is defined using
the completed chart isomorphisms and restriction of the markings.
We identify it with the geometric étale map on the original Kₚ.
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

/-- Restrict completed factorial cochains by the strict comparison
on all marked chart strings. -/
@[expose] def restrictSiteCochains :
    siteAlgebra f N k p J ⟶ siteAlgebra (π ≫ f) N k p J :=
  mc(f).hom ≫ markedAlgebraRestriction π f N k p J ≫ mc(π ≫ f).inv

/-- Restriction between the two derived commutative algebras. -/
def siteRestriction : SA(f) ⟶ SA(π ≫ f) :=
  (Model.represents_exists SM(f) SM(π ≫ f) (restrictSiteCochains π f N k p J)
    (site_small (π ≫ f) N k p J)).choose

theorem siteRestriction_represents :
    Model.Represents SM(f) SM(π ≫ f) (restrictSiteCochains π f N k p J)
      (siteRestriction π f N k p J) :=
  (Model.represents_exists _ _ _ (site_small (π ≫ f) N k p J)).choose_spec

theorem siteRestriction_marked :
    siteRestriction π f N k p J ≫ ma(π ≫ f) =
      ma(f) ≫ KpAlgebraRestriction π f N k p J := by
  have hc := KpB_small (π ≫ f) N k p J
  have u := (siteRestriction_represents π f N k p J).comp
    (siteEquivalence_represents (π ≫ f) N k p J) hc
  have v := (siteEquivalence_represents f N k p J).comp
    (KpAlgebraRestriction_represents π f N k p J) hc
  rw [restrictSiteCochains, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at u
  exact u.unique v hc

/-- The canonical comparisons commute with restriction, in the
homotopy category of commutative algebras over B. -/
theorem alphaOnSite_etale :
    α(f) ≫ siteRestriction π f N k p J =
      prismaticAlgebraRestriction π f N p J ≫ α(π ≫ f) := by
  have := (TotalLoc.derivedAlgebras Bc).property
  have := (siteEquivalence_isEquivalence (π ≫ f) N k p J).isIso_homotopyCategoryHomMk
  apply (cancel_mono ma(π ≫ f)).mp
  rw [Category.assoc, siteRestriction_marked, ← Category.assoc, alphaOnSite_marked,
    Category.assoc, alphaOnSite_marked, alphaDerived_etale]

/-- The underlying map of the factorial algebra is étale pullback
on the completed complex of the original uncompleted site. -/
theorem siteRestriction_underlying :
    (Rs).map ((raise B).map ((under).map (siteRestriction π f N k p J))) ≫
      (siteUnderlying (π ≫ f) N k p J).hom =
    (siteUnderlying f N k p J).hom ≫ (raise Â).map (KpRestriction π f N k p) := by
  have h : (canonicalUnderlying f N k p J).hom ≫ (Rs).map (markedTotalRestriction π f N k p J) =
      (raise Â).map (KpRestriction π f N k p) ≫ (canonicalUnderlying (π ≫ f) N k p J).hom := by
    rw [markedTotalRestriction_map]
    exact canonicalUnderlying_restrict π f N k p J
  apply (cancel_mono (canonicalUnderlying (π ≫ f) N k p J).hom).mp
  erw [Category.assoc, ← siteEquivalence_underlying, ← Category.assoc, ← (Rs).map_comp,
    ← (raise B).map_comp, ← (under).map_comp, siteRestriction_marked, (under).map_comp,
    (raise B).map_comp, (Rs).map_comp, Category.assoc, ← (Rs).map_comp,
    KpAlgebraRestriction_underlying, (Rs).map_comp, ← Category.assoc,
    siteEquivalence_underlying, Category.assoc, h, Category.assoc]

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
