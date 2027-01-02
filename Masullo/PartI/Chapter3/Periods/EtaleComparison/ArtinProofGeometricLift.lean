module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofStrict
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBoundaryFibre

/-!
# The étale lifting criterion from base change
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
variable {S V W : Scheme.{0}} {f : V ⟶ S} {y : pt ⟶ S} {p : W ⟶ pt} {b : W ⟶ V}

private theorem inclusion_comp (hb : IsPullback b p f y) {T : Scheme.{0}}
    {a : T ⟶ S} {z : pt ⟶ T} (hz : z ≫ a = y)
    {U : S.Etale} (u : T ⟶ U.left) (hu : u ≫ U.hom = a) :
    fibre_inclusion hb (show (z ≫ u) ≫ U.hom = y by rw [Category.assoc, hu, hz]) =
      fibre_inclusion hb hz ≫ pullback.lift (pullback.fst f a) (pullback.snd f a ≫ u)
        (by rw [Category.assoc, hu, pullback.condition]) := by
  apply pullback.hom_ext
  · simp only [fibre_inclusion, Category.assoc, pullback.lift_fst]
  · simp only [fibre_inclusion, Category.assoc, pullback.lift_snd]
    rw [pullback.lift_snd_assoc, Category.assoc]

end

/-- The only required base change is for first direct images of the
fixed constant abelian sheaf along elementary fibrations. -/
@[expose] def ChangesFirst (A : Ab₁) : Prop :=
  ∀ {V S : Scheme.{0}} (f : V ⟶ S) (t : S ⟶ pt) [Smooth t], IsElementaryFibration f →
    ∀ (y : C(t)) {W : Scheme.{0}} (b : W ⟶ V) (p : W ⟶ pt)
      (hb : IsPullback b p f y.val), FirstChange f y.val p b A hb

/-- Lift first to the strict localization, then descend to a single
étale neighbourhood using the cohomology colimit. -/
theorem ChangesFirst.lifts {A : Ab₁} (h : ChangesFirst A) : LiftsFirst A := by
  intro V S f t _ hf y W b p hb x
  obtain ⟨hc, hs⟩ := fibration_qcqs t hf
  obtain ⟨D, hD⟩ := BigEtaleSite.exists_contains_of_small ({pt, S} : Set Scheme.{0})
  have h₀ : D.Contains pt := hD _ (by simp)
  have hS : D.Contains S := hD _ (by simp)
  obtain ⟨z, hz, v, hv⟩ := strict_class complex_geometric hb D h₀ hS A (h f t hf y b p hb) (point_iso D h₀) x
  obtain ⟨U, u, hu, w, hw⟩ := stage_class D f (complex_geometric.map y.val) hS A v
  have e : (z ≫ u) ≫ U.hom = y.val := by rw [Category.assoc, hu, hz]
  refine ⟨U.left, U.hom, z ≫ u, inferInstance, e, w, ?_⟩
  rw [← restrict_first_comp _ _ _ (inclusion_comp hb hz (U := U) u hu), hw, hv]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
