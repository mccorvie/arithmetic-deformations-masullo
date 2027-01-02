module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRestriction
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Points
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

/-!
# Connectedness along elementary fibrations

A smooth map surjective on complex points is a quotient map in the
classical topology. An étale neighbourhood with a lift suffices here.
Over a preconnected base this reduces preconnectedness of the total
space to connectedness for punctured curves over the complex point.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry Topology
open Masullo.ADI.Scholze EtaleToClassicalSite

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "C(" s ")" => complexPointSpace s

section
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A quotient of a space by preconnected fibres detects preconnectedness. -/
theorem preconnected_of_quotient [PreconnectedSpace B] {f : E → B}
    (h : IsQuotientMap f) (c : ∀ b, IsPreconnected (f ⁻¹' {b})) : PreconnectedSpace E := by
  apply preconnectedSpace_iff_clopen.mpr
  intro U hu
  have he : f ⁻¹' (f '' U) = U := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image f U)
    rintro x ⟨y, hy, hyx⟩
    exact (c (f x)).subset_isClopen hu ⟨y, hyx, hy⟩ (show x ∈ f ⁻¹' {f x} from rfl)
  have hu₁ : IsClopen (f '' U) :=
    ⟨h.isCoinducing.isClosed_preimage.mp (he.symm ▸ hu.isClosed),
      h.isCoinducing.isOpen_preimage.mp (he.symm ▸ hu.isOpen)⟩
  rcases isClopen_iff.mp hu₁ with h₀ | h₁
  · left
    rw [← he, h₀, Set.preimage_empty]
  · right
    rw [← he, h₁, Set.preimage_univ]

end

variable {U S : Scheme.{0}} (f : U ⟶ S) (t : S ⟶ pt)
local notation "π" => pointMap f (t := t) rfl

/-- Smoothness gives lifts through étale neighbourhoods of the target.
Realizing those neighbourhoods gives the quotient topology. -/
theorem quotient_smooth [Smooth f] (hs : Function.Surjective π) :
    IsQuotientMap π := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun Z => ⟨?_, fun h =>
    h.preimage (π).hom.continuous⟩, hs⟩
  intro hZ
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨x, hx⟩ := hs y
  have he : x.val ≫ f = y.val :=
    (pointMap_apply f rfl x).symm.trans (congrArg Subtype.val hx)
  have hyf : y.val (IsLocalRing.closedPoint ℂ) ∈ Set.range f :=
    ⟨x.val (IsLocalRing.closedPoint ℂ), by rw [← he]; rfl⟩
  obtain ⟨W, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth f _ hyf
  let q := pointMap W.toBase (t := t) rfl
  let r := pointMap g (t := f ≫ t) (s := W.toBase ≫ t) (by rw [← Category.assoc, hg])
  have eq : (⇑(π)) ∘ r = ⇑q := by
    funext w
    apply Subtype.ext
    erw [Function.comp_apply, pointMap_apply, pointMap_apply, pointMap_apply, Category.assoc, hg]
  have ho : IsOpen (q ⁻¹' Z) := by
    rw [← eq]
    exact hZ.preimage r.hom.continuous
  obtain ⟨w, hw⟩ := pointMap_lift W.toBase (t := t) rfl y ⟨W.point, W.map_point⟩
  refine ⟨q '' (q ⁻¹' Z), Set.image_preimage_subset q Z,
    (isLocalHomeomorph_pointMap W.toBase (t := t) rfl).isOpenMap _ ho, w, ?_, hw⟩
  exact Set.mem_preimage.mpr (hw.symm ▸ hy)

/-- A cartesian square over a complex point realizes the whole set
theoretic fibre with its inclusion in the total space. -/
theorem point_fibre {Y : Scheme.{0}} (j : Y ⟶ U) (p : Y ⟶ pt)
    (y : C(t)) (sq : IsPullback j p f y.val) :
    ∃ g : C(p) ⟶ C(f ≫ t), Set.range g = (π) ⁻¹' {y} := by
  have hj : j ≫ f ≫ t = p := by
    rw [← Category.assoc, sq.w, Category.assoc, y.property, Category.comp_id]
  refine ⟨pointMap j hj, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨z, rfl⟩
    apply Subtype.ext
    rw [pointMap_apply, pointMap_apply, Category.assoc, sq.w, ← Category.assoc, z.property,
      Category.id_comp]
  · intro hx
    have h : x.val ≫ f = 𝟙 pt ≫ y.val := by
      rw [Category.id_comp, ← pointMap_apply f (t := t) rfl]
      exact congrArg Subtype.val (show (π) x = y from hx)
    exact ⟨⟨sq.lift x.val (𝟙 pt) h, sq.lift_snd _ _ _⟩,
      Subtype.ext ((pointMap_apply _ _ _).trans (sq.lift_fst _ _ _))⟩

/-- Connectedness for a projective smooth geometrically irreducible
curve with a finite étale boundary removed. -/
@[expose] def CurveConnected : Prop :=
  ∀ {Y : Scheme.{0}} (p : Y ⟶ pt), IsElementaryFibration p → ConnectedSpace C(p)

/-- The only connectedness input for a tower step concerns the
one-dimensional fibre over a complex point. -/
theorem preconnected_fibration (c : CurveConnected) (h : IsElementaryFibration f)
    [PreconnectedSpace C(t)] : PreconnectedSpace C(f ≫ t) := by
  have : Smooth f := by
    obtain ⟨D, _, j, p, _, _, rfl, hp, -⟩ := h.exists_compactification
    have := SmoothOfRelativeDimension.smooth 1 p
    infer_instance
  have hf (y : C(t)) : IsConnected ((π) ⁻¹' {y}) := by
    obtain ⟨Y, j, p, hp, sq⟩ := fibre_fibration h y.val
    obtain ⟨g, hg⟩ := point_fibre f t j p y sq
    have := c p hp
    rw [← hg, ← Set.image_univ]
    exact isConnected_univ.image _ g.hom.continuous.continuousOn
  exact preconnected_of_quotient (quotient_smooth f t fun y => (hf y).nonempty)
    (fun y => (hf y).isPreconnected)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
