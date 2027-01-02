module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofProper
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofClosedPoints
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSheetsBound
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBoundary

/-!
# Reducing the projection criterion to finite morphisms of schemes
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


open Polynomial
local notation "L" => Spec (CommRingCat.of ℂ[X])
local notation "line" => Spec.algebraMap ℂ ℂ[X]

/-- A finite projection extending to a map of complete curves, with
a purely algebraic bound on the sum of the fibre deficits. All fibre
cardinalities in this definition refer to sets of scheme points. -/
@[expose] def AlgebraicProjection {U : Scheme.{0}} (s : U ⟶ pt) (n : ℕ) : Prop :=
  ∃ (D Y : Scheme.{0}) (p : D ⟶ pt) (v : Y ⟶ pt) (j : U ⟶ D) (u : L ⟶ Y)
    (f : U ⟶ L) (q : D ⟶ Y) (S : Finset L) (W : (L).Opens) (d : ℕ),
    IsProper p ∧ IsSeparated v ∧ IsOpenImmersion j ∧ IsPullback j f q u ∧
    f ≫ (line) = s ∧ q ≫ v = p ∧ u ≫ v = (line) ∧ IsFinite f ∧ Surjective f ∧
    (∀ b ∈ S, IsClosed ({b} : Set L)) ∧ (∀ b ∉ S, b ∈ W) ∧ Etale (f ∣_ W) ∧
    (∀ b ∉ S, IsClosed ({b} : Set L) → Nat.card (f ⁻¹' {b}) = d) ∧
    (∑ b ∈ S, ((d : ℤ) - Nat.card (f ⁻¹' {b}))) + 1 ≤ (n : ℤ) + d

/-- Only scheme-theoretic properties of ordinary curves over ℂ. -/
@[expose] def AlgebraicProjections : Prop :=
  ∀ {U : Scheme.{0}} (s : U ⟶ pt) (n : ℕ), CurveRank s n → AlgebraicProjection s n

/-- Pass from a finite projection to a closed map of the classical
spaces preserving the actual cardinalities of the exceptional fibres. -/
theorem AlgebraicProjection.realize {U : Scheme.{0}} (s : U ⟶ pt) [LocallyOfFiniteType s]
    {n : ℕ} (h : AlgebraicProjection s n) : PlaneProjection C(s) n := by
  obtain ⟨D, Y, p, v, j, u, f, q, S, W, d, hp, hv, hj, sq, hf, hq, hu, hfin, hs,
    hc, hw, he, hd, hn⟩ := h
  have : IsSeparated s := by rw [← hf]; infer_instance
  have : LocallyOfFiniteType (line) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType ℂ ℂ[X])))
  obtain ⟨e⟩ := affine_line_homeo
  let l : C(line) → (L) := fun x => x.val (IsLocalRing.closedPoint ℂ)
  have h₀ : ∀ b ∈ S, b ∈ Set.range l := fun b h => closed_lift (line) b (hc b h)
  have h₁ := closed_projection sq s (line) p v hf hq hu
  have h₂ : Function.Surjective (pointMap f hf) := fun y =>
    pointMap_lift f hf y (f.surjective _)
  apply projection_of_counts (pointMap f hf).hom e l (complex_injective (line)) S h₀ h₁ h₂ _
    (fun y => Nat.card (f ⁻¹' {y})) (point_fibre_count s (line) f hf) d n
    (fun y hy => hd (l y) hy (complex_closed (line) y)) hn
  exact (unramified_points s (line) f hf W).mono (fun x hx => hw _ hx)

theorem AlgebraicProjections.classical (h : AlgebraicProjections) : CurveProjections := by
  intro U s n c
  have := c.affine.2.2
  exact AlgebraicProjection.realize s (h s n c)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
