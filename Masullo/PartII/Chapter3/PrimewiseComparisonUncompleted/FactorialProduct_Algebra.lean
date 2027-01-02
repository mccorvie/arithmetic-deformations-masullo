module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Realization
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Functorial
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison

/-!
# The product on the completed factorial-site cohomology

Paper: Complete II.3.7.1.2, pp. 202–203. The product on the completed
site is constructed using its own completed ring diagram. The map
from that diagram to the marked envelopes yields an equivalence
of commutative algebras with the prescribed underlying comparison.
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


theorem site_small : HasSmallCohomology FT :=
  .of_iso ((TC).mapIso M₀).symm (KpB_small f N k p J)

/-- A small subalgebra of the factorial site's own cosimplicial algebra. -/
def siteModel : Model FS := (model_nonempty (site_small f N k p J)).some

local notation "SM" => siteModel f N k p J

/-- Paper: Complete II.3.7.1.2, p. 202. The product on Kₚ given by
completion on the factorial site's chart diagram, over the completed base B. -/
@[expose] def KpSiteAlgebra : (TotalLoc.derivedAlgebras Bc).obj _⦋0⦌ :=
  derivedAlgebra (SM).alg

local notation "SA" => KpSiteAlgebra f N k p J

theorem KpSiteAlgebra_isLimit :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Bc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Bc (SM).alg ∧ IsLimitCone c ∧
        apex c = SA :=
  derivedAlgebra_isLimit _

/-- The underlying object of the site cochain algebra is the original Kₚ. -/
def siteUnderlying :
    (Rs).obj ((raise B).obj ((under).obj (.mk SA))) ≅ (U).obj (Kp f N k p) :=
  (Rs).mapIso (modelUnderlying SM) ≪≫ (siteIso f N k p J).symm

theorem siteUnderlying_eq :
    (siteUnderlying f N k p J).hom ≫ (siteIso f N k p J).hom =
      (Rs).map (modelUnderlying SM).hom := by
  rw [siteUnderlying, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The strict comparison on completed cochains induces an equivalence of
algebras and is represented by the marked comparison on every string. -/
theorem exists_siteEquivalence :
    ∃ e : Edge SA KA, e.IsEquivalence ∧ Model.Represents SM KS (M₀).hom (homMk e) :=
  let h := exists_equivalence SM KS (M₀).hom (by infer_instance) (KpB_small f N k p J)
  h.imp fun _ a => ⟨a.1, a.2.1⟩

/-- The comparison induced by the completed ring equivalences at the vertices. -/
def siteEquivalence : Edge SA KA := (exists_siteEquivalence f N k p J).choose

theorem siteEquivalence_isEquivalence :
    (siteEquivalence f N k p J).IsEquivalence :=
  (exists_siteEquivalence f N k p J).choose_spec.1

theorem siteEquivalence_represents :
    Model.Represents SM KS (M₀).hom (homMk (siteEquivalence f N k p J)) :=
  (exists_siteEquivalence f N k p J).choose_spec.2

/-- Underlying comparison with the actual map extending joint completion
of all the sections of the factorial site. -/
theorem siteEquivalence_underlying :
    (Rs).map ((raise B).map ((under).map (homMk (siteEquivalence f N k p J)))) ≫
      (Rs).map (KpAlgebraUnderlying f N k p J).hom =
    (siteUnderlying f N k p J).hom ≫ (canonicalUnderlying f N k p J).hom := by
  have h := (siteEquivalence_represents f N k p J).underlying
  erw [KpAlgebraUnderlying_total, ← Functor.map_comp, h, Functor.map_comp,
    ← siteIso_marked, Iso.trans_hom, ← Category.assoc, siteUnderlying_eq]
  rfl

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
