module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Restriction
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_FlatSiteProduct

/-!
# The canonical equivalence of the two site algebras

Paper: Complete II.3.7.1.2, pp. 202–204. Both endpoints are the
products of the actual site constructions. The middle points of the
calculation are the pointed tests and the completed Adams envelopes.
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

/-- Represent the composite from the flat prismatic product to the
completed factorial product by an equivalence in the quasicategory. -/
theorem exists_siteAlpha :
    ∃ e : Edge FA SA, e.IsEquivalence ∧ homMk e = pr ≫ homMk aS := by
  have : Quasicategory (TotalLoc.derivedAlgebras Bc).obj := (TotalLoc.derivedAlgebras Bc).property
  have := (alphaOnSite_isEquivalence f N k p J).isIso_homotopyCategoryHomMk
  obtain ⟨e, he⟩ := homMk_surjective (pr ≫ homMk aS)
  refine ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).mpr ?_, he⟩
  rw [he]
  infer_instance

/-- Paper: Complete II.3.7.1.2, p. 202. The comparison in the
quasicategory of commutative algebras over B. -/
def siteAlpha : Edge FA SA := (exists_siteAlpha f N k p J).choose

theorem siteAlpha_isEquivalence : (siteAlpha f N k p J).IsEquivalence :=
  (exists_siteAlpha f N k p J).choose_spec.1

theorem siteAlpha_eq : homMk (siteAlpha f N k p J) = pr ≫ homMk aS :=
  (exists_siteAlpha f N k p J).choose_spec.2

theorem siteAlpha_marked :
    homMk (siteAlpha f N k p J) ≫ homMk αS = cmp := by
  rw [siteAlpha_eq, Category.assoc, alphaOnSite_marked, flatSiteAlphaDerived_eq]

private theorem underlyingComposite {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) {a b c : C} {u : a ⟶ b} {v : b ⟶ c}
    {x : D} {y : E} {m : F.obj a ⟶ x} {n : F.obj b ⟶ x} {k : G.obj (F.obj c) ⟶ y}
    {t : G.obj x ⟶ y} {e : a ⟶ c}
    (he : e = u ≫ v) (hu : F.map u ≫ n = m) (hv : G.map (F.map v) ≫ k = G.map n ≫ t) :
    G.map (F.map e) ≫ k = G.map m ≫ t := by
  rw [he, F.map_comp, G.map_comp, Category.assoc, hv, ← Category.assoc, ← G.map_comp, hu]

/-- On complexes the equivalence is the canonical comparison, with
the given identifications on both sides. -/
theorem siteAlpha_underlying :
    (Rs).map ((raise B).map ((under).map (homMk (siteAlpha f N k p J)))) ≫
      (siteUnderlying f N k p J).hom =
    (Rs).map (flatSiteAlgebraUnderlying f N p J).hom ≫ (canonicalAlpha f N k p J).hom :=
  underlyingComposite ((under) ⋙ raise B) Rs (siteAlpha_eq f N k p J)
    (flatSiteToPrismaticDerived_underlying f N p J) (alphaOnSite_underlying f N k p J)

/-- The chart normalization determines the comparison, including when
other representatives of both endpoint identifications are used. -/
theorem siteAlpha_unique {r : Pm ⟶ Fm} {e : Fm ⟶ Sm}
    {v : Sm ⟶ HomotopyCategory.mk KA}
    (hr : Model.Represents PM (flatSiteModel f N p J) (readTests f N p J) r)
    (hv : Model.Represents SM KS (M₀).hom v)
    (he : Model.Represents PM KS α₀ (r ≫ e ≫ v)) :
    e = homMk (siteAlpha f N k p J) := by
  obtain rfl := hv.unique (siteEquivalence_represents f N k p J) (KpB_small f N k p J)
  have := (TotalLoc.derivedAlgebras Bc).property
  have := (siteEquivalence_isEquivalence f N k p J).isIso_homotopyCategoryHomMk
  apply (cancel_mono (homMk αS)).mp
  rw [siteAlpha_marked]
  exact flatSiteAlphaDerived_unique f N k p J hr he

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
