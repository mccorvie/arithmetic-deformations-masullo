module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.Adams
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestComparison

/-!
# Étale functoriality of the comparison on the Adams pullback

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204.
Use the canonical pullback on the flat prismatic site of the Adams
pullback, and the restriction on the original completed object Kₚ.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "P₀" => completedBP p (JointCompletion.normalization J)
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "d" => deltaPullback P₀ (overMap π f N p J)

/-- The restriction defined with test totalizations computes the
pullback between flat prismatic sites after the specified identifications. -/
theorem adamsToSections_restrict :
    (adamsToSections f N p J).hom ≫ prismaticRestriction π f N p J =
      d ≫ (adamsToSections (π ≫ f) N p J).hom := by
  erw [adamsToSections_hom, adamsToSections_hom, prismaticRestriction, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc, formerSections_natural, Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The named comparison
from prismatic cohomology of the Adams pullback to the actual Kₚ
commutes with geometric pullback along every étale morphism. -/
theorem adamsAlpha_restrict [Smooth f] :
    (adamsAlpha f N k p J).hom ≫ (raise Â).map (KpRestriction π f N k p) =
      (Rs).map d ≫ (adamsAlpha (π ≫ f) N k p J).hom := by
  erw [← adamsAlpha_factor, ← adamsAlpha_factor, Category.assoc, alpha_restrict,
    ← Category.assoc, ← Functor.map_comp, adamsToSections_restrict, Functor.map_comp,
    Category.assoc]

end Masullo.ADIV.PrimewiseComparisonUncompleted
