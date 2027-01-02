module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBoundaryFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveChart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineRootsOfUnity

/-!
# A common smooth model for the compactified curve and its fibre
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


open Stacks.EtaleCohomology.Purity Stacks.AlgebraicGeometry

section
variable {D E V S Z : Scheme.{0}}

/-- At each point the open immersion is pulled back from a model
along a map that stays smooth on the specified fibre. -/
@[expose] def CommonCharts (j : V ⟶ D) (a : E ⟶ D) : Prop :=
  ∀ x : D, ∃ (C Y M : Scheme.{0}) (e : C ⟶ D) (z : M ⟶ Y) (_ : Y ⟶ pt) (g : C ⟶ Y),
    Etale e ∧ x ∈ Set.range e ∧ IsOpenImmersion z ∧ QuasiCompact z ∧ Smooth g ∧
    Smooth (pullback.fst e a ≫ g) ∧ e ⁻¹' Set.range j = g ⁻¹' Set.range z

theorem range_of_square {A B C D : Scheme.{0}} {a : A ⟶ B} {b : A ⟶ C}
    {c : B ⟶ D} {d : C ⟶ D} (h : IsPullback a b c d) :
    Set.range a = c ⁻¹' Set.range d := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨b z, congrArg (fun k : A ⟶ D => k z) h.w.symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback h x v hv.symm
    exact ⟨z, hz⟩

variable (t : S ⟶ pt) [Smooth t] (q : D ⟶ S) [SmoothOfRelativeDimension 1 q]
  (y : C(t)) (a : E ⟶ D) (p : E ⟶ pt)

local notation "R" => (ULift (Fin (0 + 1)) : Type)
local notation "L(" B ")" => 𝔸(R; B)

include q p in
private theorem smooth_fibre_chart (ha : IsPullback a p q y.val)
    {C : Scheme.{0}} (e : C ⟶ D) (π : C ⟶ L(S)) [Etale π]
    (hπ : π ≫ (L(S) ↘ S) = e ≫ q) :
    Smooth (pullback.fst e a ≫ π ≫ affineLineBaseMap ℂ t) := by
  have sq := (IsPullback.of_hasPullback e a).flip.paste_horiz ha.flip
  have hu : IsPullback (pullback.snd e a ≫ p) (pullback.fst e a) y.val (π ≫ (L(S) ↘ S)) := by
    rw [hπ]
    exact sq
  have hL := (AffineSpace.isPullback_map (n := R) y.val).flip
  let u := hL.lift (pullback.snd e a ≫ p) (pullback.fst e a ≫ π)
    (by rw [hu.w, Category.assoc])
  have h₁ : u ≫ (L(pt) ↘ pt) = pullback.snd e a ≫ p := hL.lift_fst _ _ _
  have h₂ : u ≫ AffineSpace.map R y.val = pullback.fst e a ≫ π := hL.lift_snd _ _ _
  have hb : IsPullback u (pullback.fst e a) (AffineSpace.map R y.val) π :=
    IsPullback.of_right (by rw [h₁]; exact hu) h₂ hL
  have : Etale u := MorphismProperty.of_isPullback (P := @Etale) hb.flip inferInstance
  have : Smooth u := SmoothOfRelativeDimension.smooth 0 u
  rw [affineLineBaseMap, ← Category.assoc, ← h₂, Category.assoc,
    ← Category.assoc (AffineSpace.map R y.val), ← AffineSpace.map_comp, y.property]
  infer_instance

include q p in
/-- Use the identity open immersion over the interior. Near the boundary
the common model is the punctured affine line over the complex field. -/
theorem common_charts (ha : IsPullback a p q y.val) (j : V ⟶ D) [IsOpenImmersion j]
    (i : Z ⟶ D) [IsClosedImmersion i] [Etale (i ≫ q)]
    (h : Set.range i.base = (Set.range j.base)ᶜ) : CommonCharts j a := by
  intro x
  by_cases hx : x ∈ Set.range j
  · have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
    have : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) ha inferInstance
    refine ⟨V, pt, pt, j, 𝟙 pt, 𝟙 pt, j ≫ q ≫ t, inferInstance, hx, inferInstance,
      inferInstance, inferInstance, ?_, ?_⟩
    · rw [← Category.assoc, pullback.condition, Category.assoc, ha.w_assoc, y.property,
        Category.comp_id]
      infer_instance
    · exact Set.ext fun v => ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨v, rfl⟩⟩
  have hx₁ : x ∈ Set.range i.base := h.symm ▸ hx
  obtain ⟨z, rfl⟩ := hx₁
  obtain ⟨U, hu, π, ψ, he, hπ, hg, hb⟩ := exists_smooth_affineLine_chart ℂ t q i z
  refine ⟨U.toScheme, affineLine ℂ, (punctured ℂ).toScheme, U.ι, (punctured ℂ).ι,
    (affineLine ℂ ↘ pt), π ≫ affineLineBaseMap ℂ t, inferInstance,
    ⟨⟨i.base z, hu⟩, rfl⟩, inferInstance, inferInstance, hg,
    smooth_fibre_chart t q y a p ha U.ι π hπ, ?_⟩
  have hr := (range_of_square (isPullback_morphismRestrict i U)).symm.trans (range_of_square hb)
  change Set.range i = (Set.range j)ᶜ at h
  rw [h, range_origin, Set.preimage_compl, Set.preimage_compl] at hr
  rw [Scheme.Opens.range_ι]
  exact compl_injective hr

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
