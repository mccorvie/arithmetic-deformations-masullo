module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction

/-!
# Restricting the primewise comparison to an étale scheme

Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The B-linear comparison and the
identification with Kₚ commute with restriction in the universe of the original
scheme. The vertical maps are the pullback on the flat prismatic site and the
pullback on Kₚ. Both are constructed independently of α.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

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


section
variable {C D : Type*} [Category* C] [Category* D]

private theorem lifted_inverse {X Y X' Y' : D} {e : X ≅ X'} {g : Y ≅ Y'} {u : X' ⟶ Y'}
    {v : X ⟶ Y} (h : v = e.hom ≫ u ≫ g.inv) : v ≫ g.hom = e.hom ≫ u := by
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem descend_square (F : C ⥤ D) [F.Faithful] {X Y U V : C}
    {a : X ⟶ Y} {b : U ⟶ V} {p : X ⟶ U} {q : Y ⟶ V}
    {X' Y' U' V' : D} {u : X' ⟶ Y'} {v : U' ⟶ V'} {j : X' ⟶ U'} {k : Y' ⟶ V'}
    {x : F.obj X ⟶ X'} {y : F.obj Y ⟶ Y'} {w : F.obj U ⟶ U'}
    {z : F.obj V ⟶ V'} [Mono z]
    (ha : F.map a ≫ y = x ≫ u) (hb : F.map b ≫ z = w ≫ v)
    (hp : F.map p ≫ w = x ≫ j) (hq : F.map q ≫ z = y ≫ k)
    (h : u ≫ k = j ≫ v) : a ≫ q = p ≫ b := by
  apply F.map_injective
  apply (cancel_mono z).mp
  rw [F.map_comp, F.map_comp, Category.assoc, hq, ← Category.assoc, ha,
    Category.assoc, h, Category.assoc (F.map p), hb, ← Category.assoc (F.map p), hp,
    Category.assoc]

private theorem descend_square_right (F : C ⥤ D) [F.Faithful] {X Y U V : C}
    {a : X ⟶ Y} {b : U ⟶ V} {p : X ⟶ U} {q : Y ⟶ V}
    {X' U' : D} {u : X' ⟶ F.obj Y} {v : U' ⟶ F.obj V} {j : X' ⟶ U'}
    {x : F.obj X ⟶ X'} {w : F.obj U ⟶ U'}
    (ha : F.map a = x ≫ u) (hb : F.map b = w ≫ v)
    (hp : F.map p ≫ w = x ≫ j)
    (h : u ≫ F.map q = j ≫ v) : a ≫ q = p ≫ b := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, ha, hb, Category.assoc, h, ← Category.assoc (F.map p), hp,
    Category.assoc]

end

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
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

/-- The pullback on prismatic cohomology in the universe of the scheme. -/
def deltaPullbackSmall [Smooth f] :
    RGammaDeltaSmall f N p J ⟶ RGammaDeltaSmall (π ≫ f) N p J :=
  (raiseFullyFaithful B).preimage ((raiseRGammaDelta f N p J).hom ≫ d ≫
    (raiseRGammaDelta (π ≫ f) N p J).inv)

theorem raise_deltaPullbackSmall [Smooth f] :
    (raise B).map (deltaPullbackSmall π f N p J) ≫ (raiseRGammaDelta (π ≫ f) N p J).hom =
      (raiseRGammaDelta f N p J).hom ≫ d :=
  lifted_inverse ((raiseFullyFaithful B).map_preimage _)

/-- Restriction of the totalization of the completed marked envelopes. -/
def markedTotalRestriction [Smooth f] : KpB f N k p J ⟶ KpB (π ≫ f) N k p J :=
  let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
  (TC).map (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose

/-- The B-linear restriction in the universe of the scheme. -/
def kpRestrictionSmall [Smooth f] : KpSmall f N k p J ⟶ KpSmall (π ≫ f) N k p J :=
  (raiseFullyFaithful B).preimage ((raiseKp f N k p J).hom ≫ markedTotalRestriction π f N k p J ≫
    (raiseKp (π ≫ f) N k p J).inv)

theorem raise_kpRestrictionSmall [Smooth f] :
    (raise B).map (kpRestrictionSmall π f N k p J) ≫ (raiseKp (π ≫ f) N k p J).hom =
      (raiseKp f N k p J).hom ≫ markedTotalRestriction π f N k p J :=
  lifted_inverse ((raiseFullyFaithful B).map_preimage _)

/-- Paper: Complete II.3.7.1.2, p. 202. Étale restriction over B. -/
theorem alphaSmall_restrict [Smooth f] :
    (alphaSmall f N k p J).hom ≫ kpRestrictionSmall π f N k p J =
      deltaPullbackSmall π f N p J ≫ (alphaSmall (π ≫ f) N k p J).hom :=
  descend_square (raise B) (raise_alphaSmall f N k p J) (raise_alphaSmall (π ≫ f) N k p J)
    (raise_deltaPullbackSmall π f N p J) (raise_kpRestrictionSmall π f N k p J)
    (adamsAlphaB_restrict π f N k p J)

/-- Scalar restriction commutes with the geometric pullback after passage to the
universe of the original scheme. -/
theorem deltaPullbackSmall_restrict [Smooth f] :
    (raise Â).map ((restrictSmall N p J).map (deltaPullbackSmall π f N p J)) ≫
      (restrictRaise (toCompletedBase J.prism p)).hom.app _ ≫
        (Rs).map (raiseRGammaDelta (π ≫ f) N p J).hom =
      ((restrictRaise (toCompletedBase J.prism p)).hom.app _ ≫
        (Rs).map (raiseRGammaDelta f N p J).hom) ≫ (Rs).map d := by
  have h := (restrictRaise (toCompletedBase J.prism p)).hom.naturality (deltaPullbackSmall π f N p J)
  erw [← Category.assoc, h, Category.assoc, Functor.comp_map, ← (Rs).map_comp,
    raise_deltaPullbackSmall, (Rs).map_comp, Category.assoc]
  rfl

/-- Paper: Complete II.3.7.1.2, p. 202, clause c4. The square with the actual Kₚ
restriction on the right and the geometric pullback on the left, over the original base. -/
theorem adamsAlphaSmall_restrict [Smooth f] :
    (adamsAlphaSmall f N k p J).hom ≫ KpRestriction π f N k p =
      (restrictSmall N p J).map (deltaPullbackSmall π f N p J) ≫
        (adamsAlphaSmall (π ≫ f) N k p J).hom := by
  refine descend_square_right (raise Â) ?_ ?_ (deltaPullbackSmall_restrict π f N p J)
    (adamsAlpha_restrict π f N k p J)
  · exact (raise_adamsAlphaSmall _ _ _ _ _).trans (Category.assoc _ _ _).symm
  · exact (raise_adamsAlphaSmall _ _ _ _ _).trans (Category.assoc _ _ _).symm

/-- Paper: Complete II.3.7.1.2, p. 202. The restriction from marked cochains
corresponds to the specified restriction of Kₚ after forgetting B-linearity. -/
theorem KpSmallUnderlying_restrict [Smooth f] :
    (KpSmallUnderlying f N k p J).hom ≫ KpRestriction π f N k p =
      (restrictSmall N p J).map (kpRestrictionSmall π f N k p J) ≫
        (KpSmallUnderlying (π ≫ f) N k p J).hom := by
  apply (cancel_epi ((restrictSmall N p J).map (alphaSmall f N k p J).hom)).mp
  have h := adamsAlphaSmall_restrict π f N k p J
  rw [adamsAlphaSmall_hom, adamsAlphaSmall_hom] at h
  refine Eq.trans ((Category.assoc _ _ _).symm.trans h) ?_
  rw [← Category.assoc, ← Functor.map_comp, ← alphaSmall_restrict, Functor.map_comp,
    Category.assoc]

/-- Coordinate description used to compare the derived algebra map. -/
theorem markedTotalRestriction_map [Smooth f] :
    markedTotalRestriction π f N k p J =
      let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
      (TC).map (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose := by
  unfold markedTotalRestriction
  rfl

end Masullo.ADIV.PrimewiseComparisonUncompleted
