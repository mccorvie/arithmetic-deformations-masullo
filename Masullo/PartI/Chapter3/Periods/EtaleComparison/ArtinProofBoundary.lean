module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofNumerical
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.AffineOrProjective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveSmoothConnected
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.DescentFullyFaithful

/-!
# Relating the boundary counts on the curve and its analytification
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
variable {U D Z : Scheme.{0}}

/-- Every point of an étale complex scheme determines exactly one section. -/
theorem etale_points (p : Z ⟶ pt) [Etale p] :
    Function.Bijective (fun z : C(p) => z.val (IsLocalRing.closedPoint ℂ)) := by
  constructor
  · intro x y h
    have := isOpenImmersion_of_section_of_etale p y.val y.property
    have hr : Set.range x.val ⊆ Set.range y.val := by
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a (IsLocalRing.closedPoint ℂ)]
      exact ⟨_, h.symm⟩
    let l := IsOpenImmersion.lift y.val x.val hr
    have hl : l ≫ y.val = x.val := IsOpenImmersion.lift_fac _ _ _
    have e : l = 𝟙 pt := by rw [← Category.comp_id l, ← y.property, ← Category.assoc, hl,
      x.property, y.property]
    exact Subtype.ext (by rw [← hl, e, Category.id_comp])
  · intro z
    obtain ⟨j, hj, hz⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p (𝟙 pt) z
      (Subsingleton.elim (α := pt) _ _)
    refine ⟨⟨j, hj⟩, ?_⟩
    change j _ = z
    rw [Subsingleton.elim (IsLocalRing.closedPoint ℂ) (default : pt)]
    exact hz

theorem boundary_card (p : D ⟶ pt) (i : Z ⟶ D) [IsClosedImmersion i] [Etale (i ≫ p)]
    (j : U ⟶ D) (he : Set.range i.base = (Set.range j.base)ᶜ) :
    Nat.card C(i ≫ p) = Nat.card ↥(Set.range j.base)ᶜ := by
  rw [← he, Nat.card_congr (Equiv.ofBijective _ (etale_points (i ≫ p)))]
  exact Nat.card_congr (Equiv.ofInjective i.base i.isClosedEmbedding.injective)

theorem CurveRank.elementary {p : U ⟶ pt} {n : ℕ} (h : CurveRank p n) :
    IsElementaryFibration p := by
  obtain ⟨D, Z, j, q, i, hj, e, hq, hp, hg, hi, hr, he, hf, ht, hs, -⟩ := h
  exact ⟨D, Z, j, q, i, hj, e, hq, hp, hg, hi, hr, he, hf, ht, hs⟩

/-- An individual punctured curve in the numerical criterion is affine. -/
theorem CurveRank.affine {p : U ⟶ pt} {n : ℕ} (h : CurveRank p n) :
    IsCurve ℂ p ∧ IsAffine U ∧ Smooth p := by
  obtain ⟨hu, hd⟩ := elementary_curve p h.elementary
  have hs := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨D, Z, j, q, i, hj, rfl, hq, hp, hg, hi, hr, he, hf, ht, hb, -⟩ := h
  have : IsProper q := isProper_of_isProjectiveMorphism q hp
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace q
  have hc := isCurve_of_smoothOfRelativeDimension_one_of_connectedSpace (j ≫ q)
  refine ⟨hc, ?_, hs⟩
  rcases isAffine_or_isProjectiveMorphism ℂ (j ≫ q) with hU | hU
  · exact hU
  have : IsProper (j ≫ q) := isProper_of_isProjectiveMorphism _ hU
  have := IsProper.of_comp j q
  have : IrreducibleSpace D := GeometricallyIrreducible.irreducibleSpace_of_subsingleton q
  have hc : IsClopen (Set.range j) := ⟨j.isClosedMap.isClosed_range, j.isOpenMap.isOpen_range⟩
  obtain ⟨z, -⟩ := (i ≫ q).surjective (default : pt)
  have hz : i z ∈ Set.range i.base := ⟨z, rfl⟩
  rw [he] at hz
  exact (hz ((hc.eq_univ (Set.range_nonempty j)) ▸ Set.mem_univ _)).elim

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
