module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofProjection
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact
import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.Topology.Algebra.PointTopology.Smooth.Basic

/-!
# Properness of the projection on complex points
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


open TauCeti.SchemePointTopology Topology Polynomial
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

section
variable {U B : Scheme.{0}} (s : U ⟶ pt)

private theorem charts_agree :
    ∃ e : C(s) ≃ₜ Points (R := ℂ) s, ∀ x, (e x).val = x.val := by
  have hid : Spec.algebraMap ℂ ℂ = 𝟙 pt := Spec.map_eq_id.mpr (by ext z; rfl)
  let e : C(s) ≃ Points (R := ℂ) s :=
    ⟨fun x => ⟨x.val, x.property.trans hid.symm⟩, fun y => ⟨y.val, y.property.trans hid⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h (x : C(s)) : ContinuousAt e x ∧ ContinuousAt e.symm (e x) := by
    obtain ⟨A, j, hj, _, c, h₁, h₂, a, rfl⟩ := exists_complexPointChart s x
    have he : e ∘ c = chartPoint (R := ℂ) s A j hj := by
      funext y
      exact Subtype.ext ((h₁ y).trans (chartPoint_val _ _ _ _ _).symm)
    have hd : IsOpenEmbedding (e ∘ c) := he.symm ▸ isOpenEmbedding_chartPoint s A j hj
    refine ⟨h₂.continuousAt_iff.mp hd.continuous.continuousAt, hd.continuousAt_iff.mp ?_⟩
    exact h₂.continuous.continuousAt
  refine ⟨⟨e, continuous_iff_continuousAt.mpr (fun x => (h x).1),
    continuous_iff_continuousAt.mpr ?_⟩, fun _ => rfl⟩
  intro y
  exact (h (e.symm y)).2

/-- Affine-line coordinates for the complex topology. -/
theorem affine_line_homeo : Nonempty (C(Spec.algebraMap ℂ ℂ[X]) ≃ₜ ℂ) := by
  obtain ⟨e, -⟩ := charts_agree (Spec.algebraMap ℂ ℂ[X])
  exact ⟨(e.trans (affineHomeomorph ℂ[X]).symm).trans
    (TauCeti.PointTopology.polynomialHomeomorph ℂ ℂ)⟩

end

section
variable {X Y D P : TopCat.{0}} {j : X ⟶ D} {f : X ⟶ Y} {q : D ⟶ P} {u : Y ⟶ P}

private theorem closed_square [CompactSpace D] [T2Space P] (sq : IsPullback j f q u)
    (hj : IsEmbedding j) : IsClosedMap f := by
  intro A hA
  obtain ⟨K, hk, rfl⟩ := hj.isInducing.isClosed_iff.mp hA
  have e : f '' (j ⁻¹' K) = u ⁻¹' (q '' K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨j x, hx, ConcreteCategory.congr_hom sq.w x⟩
    · rintro ⟨w, hw, he⟩
      obtain ⟨x, hx, hy⟩ := Types.exists_of_isPullback (sq.map (forget TopCat)) w y he
      exact ⟨x, show j x ∈ K from (show j x = w from hx).symm ▸ hw, hy⟩
  rw [e]
  exact ((hk.isCompact.image q.hom.continuous).isClosed).preimage u.hom.continuous

end

section
variable {X Y D P : Scheme.{0}} {j : X ⟶ D} {f : X ⟶ Y} {q : D ⟶ P} {u : Y ⟶ P}

/-- Restrict a map between complete curves to the preimage of an
open subcurve. The resulting map of complex loci is closed. -/
theorem closed_projection (sq : IsPullback j f q u) [IsOpenImmersion j]
    (s : X ⟶ pt) (t : Y ⟶ pt) (p : D ⟶ pt) (v : P ⟶ pt) [IsProper p] [IsSeparated v]
    (hf : f ≫ t = s) (hq : q ≫ v = p) (hu : u ≫ v = t) : IsClosedMap (pointMap f hf) := by
  have hj : j ≫ p = s := by rw [← hq, ← Category.assoc, sq.w, Category.assoc, hu, hf]
  let i : Over.mk s ⟶ Over.mk p := Over.homMk j hj
  let b : Over.mk s ⟶ Over.mk t := Over.homMk f hf
  let a : Over.mk p ⟶ Over.mk v := Over.homMk q hq
  let c : Over.mk t ⟶ Over.mk v := Over.homMk u hu
  have h : IsPullback i b a c := by
    apply IsPullback.of_map_of_faithful (Over.forget pt)
    exact sq
  have := compactSpace_complexPointSpace p
  have := t2Space_complexPointSpace v
  have hs : IsPullback (pointMap j hj) (pointMap f hf) (pointMap q hq) (pointMap u hu) :=
    h.map points
  apply closed_square hs
  apply IsOpenEmbedding.isEmbedding
  apply (isLocalHomeomorph_pointMap j hj).isOpenEmbedding_of_injective
  intro x y e
  apply Subtype.ext
  apply (cancel_mono j).mp
  rw [← pointMap_apply j hj, e, pointMap_apply]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
