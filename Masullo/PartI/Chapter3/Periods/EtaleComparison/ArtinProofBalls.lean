module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofModel
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibre
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# Small balls on smooth complex schemes

The classical topology of a smooth complex scheme has a basis of
metrizable contractible opens. For the punctured curves we obtain
global metrizability by embedding in their compactifications.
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

open Topology
open scoped TauCeti.PointTopology

variable {Y : Scheme.{0}} (f : Y ⟶ pt)

section
variable [Smooth f]

private theorem smooth_ball (x : C(f)) (W : Opens C(f)) (hw : x ∈ W) :
    ∃ V : Opens C(f), x ∈ V ∧ V ≤ W ∧ MetrizableSpace V ∧ ContractibleSpace V := by
  obtain ⟨A, j, hj, _, c, _, hc, a, rfl⟩ := exists_complexPointChart f x
  have h : Smooth (Spec.algebraMap ℂ A) := hj ▸ inferInstanceAs (Smooth (j ≫ f))
  have : Algebra.Smooth ℂ A :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  obtain ⟨d, g, _, _, ha, -⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points a
  let e := g.lift_openEmbedding hc
  have hx : c a ∈ e.source := Set.mem_image_of_mem _ ha
  have he : e (c a) ∈ e.target ∩ e.symm ⁻¹' (W : Set C(f)) :=
    ⟨e.map_source hx, by rw [Set.mem_preimage, e.left_inv hx]; exact hw⟩
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm W.isOpen) _ he
  have hb := h.trans Set.inter_subset_left
  have := Metric.contractibleSpace_ball (x := e (c a)) hr
  let u := e.symm.homeomorphOfImageSubsetSource hb rfl
  exact ⟨⟨_, e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hb⟩,
    ⟨_, Metric.mem_ball_self hr, e.left_inv hx⟩,
    Set.image_subset_iff.mpr (h.trans Set.inter_subset_right),
    u.symm.isEmbedding.metrizableSpace, u.symm.contractibleSpace⟩

theorem smooth_strong : StronglyLocallyContractibleSpace C(f) where
  contractible_basis x := by
    rw [Filter.hasBasis_self]
    intro t ht
    obtain ⟨W, hw, ho, hx⟩ := mem_nhds_iff.mp ht
    obtain ⟨V, hv, hi, _, hc⟩ := smooth_ball f x ⟨W, ho⟩ hx
    exact ⟨V, V.isOpen.mem_nhds hv, hc, fun _ h => hw (hi h)⟩

/-- The base in an elementary fibration has the required small opens. -/
theorem smooth_basis : BallBasis C(f) := by
  intro x O h
  obtain ⟨V, hv, hi, hm, hc⟩ := smooth_ball f x O h
  have := smooth_strong f
  exact ⟨V, hv, hi, hm, hc, V.isOpen.stronglyLocallyContractibleSpace⟩

end

/-- Every geometric fibre of an elementary fibration has metrizable
complex locus, including the open part at infinity. -/
theorem curve_metrizable (h : IsElementaryFibration f) : MetrizableSpace C(f) := by
  obtain ⟨D, _, j, q, _, _, rfl, hq, hp, -⟩ := h.exists_compactification
  have := SmoothOfRelativeDimension.smooth 1 q
  have := isProper_of_isProjectiveMorphism q hp
  have := SingularSheafComparison.metrizable_complexPointSpace q
  have hi : Function.Injective (pointMap j (t := q) rfl) := by
    intro x y e
    apply Subtype.ext
    apply (cancel_mono j).mp
    exact (pointMap_apply j rfl x).symm.trans
      ((congrArg Subtype.val e).trans (pointMap_apply j rfl y))
  exact ((isLocalHomeomorph_pointMap j (t := q) rfl).isOpenEmbedding_of_injective hi).isEmbedding.metrizableSpace

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
