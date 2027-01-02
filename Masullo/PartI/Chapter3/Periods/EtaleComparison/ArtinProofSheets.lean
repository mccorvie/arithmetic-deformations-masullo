module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibreModel
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GeometricFibreDegree
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact

/-!
# Counting the sheets of a finite étale morphism

An étale map of classical spaces is a local homeomorphism. For a finite
étale morphism the rank gives a locally constant bound which is attained
on every fibre, including fibres over points outside the image.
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
open Filter Topology

section
variable {U B : Scheme.{0}} (f : U ⟶ B) (t : B ⟶ pt)
local notation "π" => pointMap f (t := t) rfl

/-- The inverse image of a Zariski open in the set of classical points
is open for the classical topology. -/
theorem classical_open (V : B.Opens) :
    IsOpen {y : C(t) | y.val (IsLocalRing.closedPoint ℂ) ∈ V} := by
  let g := pointMap V.ι (t := t) rfl
  have h : {y : C(t) | y.val (IsLocalRing.closedPoint ℂ) ∈ V} = Set.range g := by
    ext y
    constructor
    · intro h
      apply pointMap_lift V.ι rfl
      exact ⟨⟨_, h⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      change (g x).val (IsLocalRing.closedPoint ℂ) ∈ V
      unfold g
      rw [pointMap_apply]
      exact (x.val (IsLocalRing.closedPoint ℂ)).property
  rw [h]
  exact (isLocalHomeomorph_pointMap V.ι rfl).isOpenMap.isOpen_range

variable [IsFinite f] [Etale f]

theorem finite_points (p : U ⟶ pt) [IsFinite p] [Etale p] : Finite C(p) := by
  have := compactSpace_complexPointSpace p
  have := (point_space (𝟙 pt)).2
  have : DiscreteTopology C(𝟙 pt) := Subsingleton.discreteTopology
  have := (isLocalHomeomorph_pointMap p (Category.comp_id p)).comap_discreteTopology
  exact finite_of_compact_of_discrete

/-- The fibre cardinality is the locally free rank at the underlying
scheme point. -/
theorem sheet_count (y : C(t)) : Finite ((π) ⁻¹' {y}) ∧
    Nat.card ((π) ⁻¹' {y}) = f.finrank (y.val (IsLocalRing.closedPoint ℂ)) := by
  let g := pullback.snd f y.val
  obtain ⟨e⟩ := fibre_homeo f t _ g y (.of_hasPullback _ _)
  have := finite_points g
  refine ⟨Finite.of_equiv C(g) e.toEquiv, ?_⟩
  rw [← Nat.card_congr e.toEquiv]
  refine Eq.trans ?_ (Scheme.Hom.finrank_pullback_snd f y.val _)
  exact ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ _).mp
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_natCard_sections g) _).symm

theorem locally_same_count (y : C(t)) :
    ∀ᶠ z in 𝓝 y, Nat.card ((π) ⁻¹' {z}) = Nat.card ((π) ⁻¹' {y}) := by
  let b := y.val (IsLocalRing.closedPoint ℂ)
  let V : B.Opens := ⟨_, f.isLocallyConstant_finrank.isOpen_fiber (f.finrank b)⟩
  filter_upwards [(classical_open t V).mem_nhds (show y ∈ _ from rfl)] with z hz
  exact (sheet_count f t z).2.trans (Eq.trans hz (sheet_count f t y).2.symm)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
