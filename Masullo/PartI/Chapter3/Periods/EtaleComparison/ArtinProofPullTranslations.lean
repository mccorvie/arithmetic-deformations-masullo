module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTransitive
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# Transitivity after arbitrary base change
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
variable {X Y : Scheme.{0}} (l : Y ⟶ X)
local notation "G" => smallEtaleBaseChange l

/-- A family of translations transitive locally in the étale topology
has the same property on pullback. -/
theorem pull_transitive {U : X.Etale} {A : Ab₁} (σ : A → (U ⟶ U))
    (trans : ∀ (V : X.Etale) (f g : V ⟶ U) (v : V.left),
      ∃ (W : X.Etale) (i : W ⟶ V) (a : A), v ∈ Set.range i.left ∧ i ≫ f ≫ σ a = i ≫ g)
    (V : Y.Etale) (f g : V ⟶ (G).obj U) (v : V.left) :
    ∃ (W : Y.Etale) (i : W ⟶ V) (a : A), v ∈ Set.range i.left ∧
      i ≫ f ≫ (G).map (σ a) = i ≫ g := by
  let R : Sieve (U ⨯ U) := {
    arrows W i := ∃ a, i ≫ prod.fst ≫ σ a = i ≫ prod.snd
    downward_closed := by
      rintro W T i ⟨a, ha⟩ j
      exact ⟨a, by rw [Category.assoc, Category.assoc, ha]⟩ }
  have hr : R ∈ X.smallEtaleTopology _ := by
    rw [Scheme.mem_smallEtaleTopology_iff]
    intro x
    obtain ⟨W, i, a, ⟨w, hw⟩, ha⟩ := trans _ prod.fst prod.snd x
    exact ⟨W, i, w, ⟨a, ha⟩, hw⟩
  let m := prod.lift f g ≫ (PreservesLimitPair.iso (G) U U).inv
  have hf : m ≫ (G).map (prod.fst (X := U) (Y := U)) = f := by simp [m]
  have hg : m ≫ (G).map (prod.snd (X := U) (Y := U)) = g := by simp [m]
  have hc : (R.functorPushforward (G)).pullback m ∈ Y.smallEtaleTopology V :=
    Y.smallEtaleTopology.pullback_stable m ((CoverPreserving.of_isContinuous (G)
      X.smallEtaleTopology Y.smallEtaleTopology).cover_preserve hr)
  obtain ⟨W, i, w, ⟨T, j, b, ⟨a, ha⟩, hb⟩, hw⟩ :=
    (Scheme.mem_smallEtaleTopology_iff _).mp hc v
  refine ⟨W, i, a, ⟨w, hw⟩, ?_⟩
  rw [← hf, ← hg, Category.assoc, ← Category.assoc i, hb, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ha, Functor.map_comp, ← Category.assoc, ← hb,
    Category.assoc]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
