module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPointed
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibrePrimitive
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCompose
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Lifting first cohomology classes along an elementary fibration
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


section


/-- The map to the total space after a pointed base change. -/
@[expose] def fibre_inclusion {V B W S : Scheme.{0}} {f : V ⟶ B} {y : pt ⟶ B}
    {b : W ⟶ V} {p : W ⟶ pt} (hb : IsPullback b p f y)
    {a : S ⟶ B} {z : pt ⟶ S} (hz : z ≫ a = y) : W ⟶ pullback f a :=
  pullback.lift b (p ≫ z) (by rw [Category.assoc, hz, hb.w])

/-- Étale local lifting at a complex point, with constant coefficients.
No connectedness of the base chart or choice of a cover is required. -/
@[expose] def LiftsFirst (A : Ab₁) : Prop :=
  ∀ {V B : Scheme.{0}} (f : V ⟶ B) (t : B ⟶ pt) [Smooth t],
    IsElementaryFibration f → ∀ (y : C(t)) {W : Scheme.{0}} (b : W ⟶ V) (p : W ⟶ pt)
      (hb : IsPullback b p f y.val) (x : Sheaf.H.{2} ((constantSheaf W.smallEtaleTopology Ab₁).obj A) 1),
      ∃ (S : Scheme.{0}) (a : S ⟶ B) (z : pt ⟶ S) (_ : Etale a) (hz : z ≫ a = y.val)
        (u : Sheaf.H.{2} ((constantSheaf (pullback f a).smallEtaleTopology Ab₁).obj A) 1), restrict_first (fibre_inclusion hb hz) u = x

private theorem refine_base {B S : Scheme.{0}} (t : B ⟶ pt) [Smooth t]
    (y : C(t)) (a : S ⟶ B) [Etale a] (z : pt ⟶ S) (hz : z ≫ a = y.val) :
    ∃ (T : Scheme.{0}) (c : T ⟶ S) (w : C((c ≫ a) ≫ t)),
      IsOpenImmersion c ∧ PreconnectedSpace C((c ≫ a) ≫ t) ∧ w.val ≫ c = z := by
  have e : z ≫ a ≫ t = 𝟙 pt := by rw [← Category.assoc, hz, y.property]
  have : LocallyOfFiniteType (z ≫ a ≫ t) := by rw [e]; infer_instance
  have := locallyOfFiniteType_of_comp z (a ≫ t)
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace (a ≫ t)
  have he : IsLocalRing.closedPoint ℂ ∈ closedPoints (pt) := isClosed_singleton
  obtain ⟨T, c, hc, hm, d, hd⟩ := tower_neighbourhood (a ≫ t) _
    (z.closedPoints_subset_preimage_closedPoints he)
  obtain ⟨w, hw⟩ := (c.exists_comp_eq_iff_mem_range z).mpr hm
  have hw₁ : w ≫ (c ≫ a) ≫ t = 𝟙 pt := by rw [Category.assoc, ← Category.assoc w, hw, e]
  refine ⟨T, c, ⟨w, hw₁⟩, hc, ?_, hw⟩
  rw [Category.assoc]
  exact hd.preconnected

private theorem refine_total {V B W S T : Scheme.{0}} {f : V ⟶ B} {y : pt ⟶ B}
    {b : W ⟶ V} {p : W ⟶ pt} (hb : IsPullback b p f y)
    {a : S ⟶ B} {z : pt ⟶ S} (hz : z ≫ a = y) {c : T ⟶ S} {w : pt ⟶ T}
    (hw : w ≫ c = z) {U : Scheme.{0}} {j : U ⟶ V} {g : U ⟶ T}
    (sq : IsPullback j g f (c ≫ a)) :
    ∃ (l : W ⟶ U) (k : U ⟶ pullback f a),
      IsPullback l p g w ∧ fibre_inclusion hb hz = l ≫ k := by
  have ew : w ≫ c ≫ a = y := by rw [← Category.assoc, hw, hz]
  let l := sq.lift b (p ≫ w) (by rw [Category.assoc, ew, hb.w])
  let k := pullback.lift j (g ≫ c) (by rw [Category.assoc, sq.w])
  have h₁ : l ≫ j = b := sq.lift_fst _ _ _
  have h₂ : l ≫ g = p ≫ w := sq.lift_snd _ _ _
  refine ⟨l, k, IsPullback.of_right ?_ h₂ sq, ?_⟩
  · rw [h₁, ew]
    exact hb
  · apply pullback.hom_ext
    · simp only [fibre_inclusion, k, Category.assoc, pullback.lift_fst, h₁]
    · simp only [fibre_inclusion, k, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, h₂, Category.assoc, hw]

/-- The required relative covers follow from lifting first cohomology
with elementary abelian coefficients. -/
theorem pointed_of_lifts (q : ℕ) [Fact q.Prime]
    (r : ∀ n : ℕ, LiftsFirst (AddCommGrpCat.of (Fin n → ULift.{1} (ZMod q)))) :
    PointedCovers q := by
  intro V B f t _ hf y W b p hb n hn
  obtain ⟨hi, hd⟩ := elementary_curve p hn.elementary
  have := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨x, hx⟩ := hn.primitive p q
  obtain ⟨S, a, z, ha, hz, u, hu⟩ := r n f t hf y b p hb x
  obtain ⟨T, c, w, hc, ht, hw⟩ := refine_base t y a z hz
  obtain ⟨U, j, g, _, hg, sq⟩ := etale_fibration hf t (c ≫ a)
  obtain ⟨l, k, hl, he⟩ := refine_total hb hz hw sq
  have h : Primitive q (restrict_first l (restrict_first k u)) := by
    rw [restrict_first_comp k l _ he, hu]
    exact hx
  obtain ⟨Y, _, hs, tr, hy⟩ := connected_over_fibre l p g w.val hl h
  exact ⟨T, U, Y.left, c ≫ a, j, g, Y.hom, w, l, inferInstance, ht,
    by rw [← Category.assoc, hw, hz], hg, sq, hl, inferInstance, hs, tr, hy⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
