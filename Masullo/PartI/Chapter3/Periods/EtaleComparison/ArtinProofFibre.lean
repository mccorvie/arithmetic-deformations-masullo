module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDescent
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGeometry
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

/-!
# Families of smooth complex curves

Smoothness gives classical local sections via algebraic étale
neighbourhoods. Integrality of the geometric fibres supplies the
preconnectedness required for the direct image calculation.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

open Stacks.Cohomology.FreeYonedaUnivLE
local notation "Loc(" T ")" => localHomeo.Over ⊤ T

section
variable {U S : Scheme.{0}} (f : U ⟶ S) (t : S ⟶ pt)

/-- Smooth morphisms with nonempty classical fibres have sections
on a covering family of local homeomorphisms. -/
theorem sections_smooth [Smooth f] (hs : Function.Surjective (pointMap f (t := t) rfl)) :
    LocalSections (pointMap f (t := t) rfl) := by
  intro y
  obtain ⟨x, hx⟩ := hs y
  have he : x.val ≫ f = y.val :=
    (pointMap_apply f rfl x).symm.trans (congrArg Subtype.val hx)
  have hyf : y.val (IsLocalRing.closedPoint ℂ) ∈ Set.range f :=
    ⟨x.val (IsLocalRing.closedPoint ℂ), by rw [← he]; rfl⟩
  obtain ⟨W, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth f _ hyf
  let r := pointMap g (t := f ≫ t) (s := W.toBase ≫ t) (by rw [← Category.assoc, hg])
  obtain ⟨w, hw⟩ := pointMap_lift W.toBase (t := t) rfl y ⟨W.point, W.map_point⟩
  refine ⟨(realize t).obj (Scheme.Etale.mk W.toBase), w, r, hw, ?_⟩
  apply TopCat.ext
  intro z
  apply Subtype.ext
  erw [ConcreteCategory.comp_apply, pointMap_apply, pointMap_apply, Category.assoc, hg,
    pointMap_apply]
  rfl

/-- The two topological conditions on the second family follow
from an algebraic condition on each complex fibre. -/
theorem integral_fibres {u : U ⟶ pt} (e : f ≫ t = u)
    [SmoothOfRelativeDimension 1 f] (h : ∀ y : C(t), IsIntegral (pullback f y.val)) :
    LocalSections (pointMap f e) ∧ ∀ x, IsPreconnected (pointMap f e ⁻¹' {x}) := by
  subst u
  have := SmoothOfRelativeDimension.smooth 1 f
  have hc (y : C(t)) : IsConnected (pointMap f (t := t) rfl ⁻¹' {y}) := by
    obtain ⟨g, hg⟩ := point_fibre f t _ _ y (IsPullback.of_hasPullback f y.val)
    have := h y
    have hc := preconnected_curve (pullback.snd f y.val)
    have : ConnectedSpace C(pullback.snd f y.val) :=
      { toPreconnectedSpace := hc, toNonempty := nonempty_complexPointSpace _ }
    rw [← hg, ← Set.image_univ]
    exact isConnected_univ.image _ g.hom.continuous.continuousOn
  exact ⟨sections_smooth f t (fun y => (hc y).nonempty), fun y => (hc y).isPreconnected⟩

theorem fibration_dimension (h : IsElementaryFibration f) :
    SmoothOfRelativeDimension 1 f := by
  obtain ⟨D, _, j, p, _, _, rfl, hp, -⟩ := h.exists_compactification
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (j ≫ p))

end

variable {X S : Scheme.{0}} (s : X ⟶ pt) {U W : X.Etale} (i : W ⟶ U)
  (f : U.left ⟶ S) (t : S ⟶ pt)
local notation "G" => realize s

theorem over_base (e : f ≫ t = U.hom ≫ s) : (i.left ≫ f) ≫ t = W.hom ≫ s := by
  erw [Category.assoc, e, ← Category.assoc, MorphismProperty.Over.w i]

/-- Compatibility of the fibre projections on realized étale objects. -/
theorem point_over_base (e : f ≫ t = U.hom ≫ s) :
    ((G).map i).left ≫ pointMap f e = pointMap (i.left ≫ f) (over_base s i f t e) := by
  rw [realize_map]
  apply TopCat.ext
  intro x
  apply Subtype.ext
  erw [ConcreteCategory.comp_apply, pointMap_apply, pointMap_apply, pointMap_apply, Category.assoc]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
