module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBalls
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

/-!
# Geometric fibres as models for local trivializations

The cartesian square of schemes over an actual complex point
identifies the space of points of the algebraic fibre homeomorphically
with the fibre in the classical topology.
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
open Topology

section
variable {A B D R : TopCat.{0}} (a : A ⟶ B) (b : A ⟶ D) (f : B ⟶ R) (g : D ⟶ R)

private theorem embedding_left (h : IsPullback a b f g) (hg : IsEmbedding g) : IsEmbedding a := by
  have he := (TopCat.fst_isEmbedding_of_right f hg).comp
    (TopCat.homeoOfIso h.isoPullback).isEmbedding
  change IsEmbedding (h.isoPullback.hom ≫ pullback.fst f g) at he
  rw [h.isoPullback_hom_fst] at he
  exact he

end

variable {U S : Scheme.{0}} (f : U ⟶ S) (t : S ⟶ pt)
local notation "π" => pointMap f (t := t) rfl

/-- Realization of the fibre over an actual point. -/
theorem fibre_homeo {Y : Scheme.{0}} (j : Y ⟶ U) (p : Y ⟶ pt)
    (y : C(t)) (sq : IsPullback j p f y.val) :
    Nonempty (C(p) ≃ₜ ((π) ⁻¹' {y})) := by
  have hj : j ≫ f ≫ t = p := by
    rw [← Category.assoc, sq.w, Category.assoc, y.property, Category.comp_id]
  let a : Over.mk p ⟶ Over.mk (f ≫ t) := Over.homMk j hj
  let b : Over.mk p ⟶ Over.mk (𝟙 pt) := Over.homMk p (Category.comp_id p)
  let r : Over.mk (f ≫ t) ⟶ Over.mk t := Over.homMk f rfl
  let g : Over.mk (𝟙 pt) ⟶ Over.mk t := Over.homMk y.val y.property
  have h : IsPullback a b r g := by
    apply IsPullback.of_map_of_faithful (Over.forget pt)
    exact sq
  have hs : IsPullback (pointMap j hj) (pointMap p (Category.comp_id p))
      (π) (pointMap y.val y.property) := h.map points
  have := (point_space (𝟙 pt)).2
  have he := embedding_left _ _ _ _ hs (IsEmbedding.of_subsingleton _)
  have hy : Set.range (pointMap y.val y.property) = {y} := by
    have hv (x : C(𝟙 pt)) : pointMap y.val y.property x = y := by
      apply Subtype.ext
      have hx : x.val = 𝟙 pt := (Category.comp_id _).symm.trans x.property
      rw [pointMap_apply, hx, Category.id_comp]
    exact Set.ext fun z => ⟨fun ⟨w, hw⟩ => hw ▸ hv w, fun h =>
      ⟨(point_space (𝟙 pt)).1.some, (hv _).trans (show z = y from h).symm⟩⟩
  have hr : Set.range (pointMap j hj) = (π) ⁻¹' {y} :=
    (Types.range_fst_of_isPullback (hs.map (forget TopCat))).trans
      (congrArg (fun D => (π) ⁻¹' D) hy)
  exact ⟨he.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- Classical local triviality, without prescribing a single model
on different connected components. -/
@[expose] def TrivialAround {E B : TopCat.{0}} (p : E ⟶ B) : Prop :=
  ∀ y : B, ∃ (F : TopCat.{0}) (e : Bundle.Trivialization F p), y ∈ e.baseSet

/-- A test solely on individual geometric fibres. -/
@[expose] def FibreShape (n : ℕ) : Prop :=
  ∀ (y : C(t)) {Y : Scheme.{0}} (j : Y ⟶ U) (p : Y ⟶ pt),
    IsElementaryFibration p → IsPullback j p f y.val → Shape C(p) n

/-- The local condition on the classical site follows from a family
of local trivializations and a description of the individual curves. -/
theorem patches_of_fibres [Smooth t] (hf : IsElementaryFibration f) {n : ℕ}
    (h : TrivialAround (π)) (c : FibreShape f t n) : LocalPatches (π) n := by
  apply TrivialPatches.local_patches _ _ (smooth_basis t)
  intro y
  obtain ⟨F, e, he⟩ := h y
  obtain ⟨Y, j, p, hp, sq⟩ := fibre_fibration hf y.val
  obtain ⟨u⟩ := fibre_homeo f t j p y sq
  have := smooth_fibration hp
  exact ⟨C(p), e.transFiberHomeomorph ((e.preimageSingletonHomeomorph he).symm.trans u.symm),
    he, curve_metrizable p hp, smooth_strong p, c y j p hp sq⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
