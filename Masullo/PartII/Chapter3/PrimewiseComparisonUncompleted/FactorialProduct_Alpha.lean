module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Algebra
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_RestrictionAlgebra

/-!
# The canonical primewise comparison with the factorial site's product

Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The map goes from the
algebra of tests to the algebra completed on factorial-site charts.
It is determined on the strict cochain models and induces the specified
unit-normalized α on underlying complexes.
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
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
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


/-- Evaluation on the tests followed by the inverse of the isomorphism
from the site's own completed cosimplicial algebra. -/
@[expose] def alphaCochains := α₀ ≫ (M₀).inv

theorem alphaCochains_total :
    IsIso ((TC).map (alphaCochains f N k p J)) := by
  have := alphaAlgebra_isIso f N k p J
  rw [alphaCochains, Functor.map_comp]
  infer_instance

theorem exists_alphaOnSite :
    ∃ e : Edge PA SA, e.IsEquivalence ∧
      Model.Represents PM SM (alphaCochains f N k p J) (homMk e) :=
  let h := exists_equivalence PM SM _ (alphaCochains_total f N k p J) (site_small f N k p J)
  h.imp fun _ a => ⟨a.1, a.2.1⟩

/-- The comparison with the factorial site's completed algebra. -/
def alphaOnSite : Edge PA SA := (exists_alphaOnSite f N k p J).choose

theorem alphaOnSite_isEquivalence :
    (alphaOnSite f N k p J).IsEquivalence :=
  (exists_alphaOnSite f N k p J).choose_spec.1

theorem alphaOnSite_represents :
    Model.Represents PM SM (alphaCochains f N k p J) (homMk (alphaOnSite f N k p J)) :=
  (exists_alphaOnSite f N k p J).choose_spec.2

theorem alphaOnSite_marked :
    homMk (alphaOnSite f N k p J) ≫ homMk αS = homMk αM := by
  have h := (alphaOnSite_represents f N k p J).comp
    (siteEquivalence_represents f N k p J) (KpB_small f N k p J)
  rw [alphaCochains, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact h.unique (alphaDerived_represents f N k p J) (KpB_small f N k p J)

/-- Paper: Complete II.3.7.1.2, p. 202. Underlying this equivalence of
algebras is precisely the canonical comparison normalized at the
uncompleted site. -/
theorem alphaOnSite_underlying :
    (Rs).map ((raise B).map ((under).map (homMk (alphaOnSite f N k p J)))) ≫
      (siteUnderlying f N k p J).hom =
      (Rs).map (prismaticAlgebraUnderlying f N p J).hom ≫ (canonicalAlpha f N k p J).hom := by
  apply (cancel_mono (canonicalUnderlying f N k p J).hom).mp
  erw [Category.assoc, ← siteEquivalence_underlying,
    ← Category.assoc, ← (Rs).map_comp, ← (raise B).map_comp, ← (under).map_comp,
    alphaOnSite_marked, ← (Rs).map_comp, alphaDerived_underlying,
    (Rs).map_comp, canonicalAlpha, realizedAlpha, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
