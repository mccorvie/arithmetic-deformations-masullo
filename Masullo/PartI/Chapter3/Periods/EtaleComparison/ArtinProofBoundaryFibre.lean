module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofNumerical
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Pulling the compactification back to the chosen fibre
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
variable {V D Z S W : Scheme.{0}} (t : S ⟶ pt) [Smooth t]

include t in
/-- The quasi-compactness and quasi-separatedness required to read
the higher direct image on the strict henselization. -/
theorem fibration_qcqs {f : V ⟶ S} (h : IsElementaryFibration f) :
    QuasiCompact f ∧ QuasiSeparated f := by
  obtain ⟨D, _, j, q, _, hj, rfl, hq, hp, -⟩ := h.exists_compactification
  have := SmoothOfRelativeDimension.smooth 1 q
  have : IsProper q := isProper_of_isProjectiveMorphism q hp
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (q ≫ t)
  exact ⟨inferInstance, inferInstance⟩

private theorem range_square {U E : Scheme.{0}} {j : U ⟶ D} {a : E ⟶ D}
    {b : W ⟶ U} {k : W ⟶ E} (hb : IsPullback b k j a) :
    Set.range k = a ⁻¹' Set.range j := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨b w, congrArg (fun m : W ⟶ D => m w) hb.w⟩
  · rintro ⟨u, hu⟩
    obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback hb u x hu
    exact ⟨w, hw⟩

/-- Give the actual pullback fibre its open embedding into the
pulled-back compactification, keeping the closed complement. -/
theorem boundary_fibre (j : V ⟶ D) [IsOpenImmersion j] (q : D ⟶ S)
    (i : Z ⟶ D) [Etale (i ≫ q)] (e : Set.range i.base = (Set.range j.base)ᶜ)
    (y : pt ⟶ S) (b : W ⟶ V) (p : W ⟶ pt) (h : IsPullback b p (j ≫ q) y) :
    ∃ k : W ⟶ pullback q y, IsOpenImmersion k ∧ k ≫ pullback.snd q y = p ∧
      IsPullback b k j (pullback.fst q y) ∧
      Etale (pullback.snd i (pullback.fst q y) ≫ pullback.snd q y) ∧
      Set.range (pullback.snd i (pullback.fst q y)).base = (Set.range k.base)ᶜ := by
  let k := pullback.lift (b ≫ j) p (show (b ≫ j) ≫ q = p ≫ y by rw [Category.assoc, h.w])
  have hp : k ≫ pullback.snd q y = p := pullback.lift_snd _ _ _
  have hb : IsPullback b k j (pullback.fst q y) :=
    IsPullback.of_bot (by rw [hp]; exact h) (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback _ _)
  have hi := (IsPullback.of_hasPullback i (pullback.fst q y)).paste_vert
    (IsPullback.of_hasPullback q y)
  refine ⟨k, MorphismProperty.of_isPullback (P := @IsOpenImmersion) hb inferInstance,
    hp, hb, MorphismProperty.of_isPullback (P := @Etale) hi inferInstance, ?_⟩
  change Set.range i = (Set.range j)ᶜ at e
  rw [Scheme.Pullback.range_snd, range_square hb, e, Set.preimage_compl]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
