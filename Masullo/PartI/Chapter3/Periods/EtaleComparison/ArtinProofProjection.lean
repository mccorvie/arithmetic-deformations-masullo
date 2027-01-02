module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofStrips
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPointed
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBoundary

/-!
# A criterion using finite projections of individual punctured curves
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


/-- A closed finite-to-one map to the plane, unramified off a finite
set, with the indicated bound on total loss of sheets. -/
@[expose] def PlaneProjection (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∃ (p : ContinuousMap X ℂ) (S : Finset ℂ) (d : ℕ), IsClosedMap p ∧ Function.Surjective p ∧
    (∀ z, (p ⁻¹' {z}).Finite) ∧ IsLocalHomeomorphOn p (p ⁻¹' (S : Set ℂ)ᶜ) ∧
    (∀ z ∉ S, Nat.card (p ⁻¹' {z}) = d) ∧ deficit p S d + 1 ≤ (n : ℤ) + d

/-- The geometric hypothesis only concerns individual curves. -/
@[expose] def CurveProjections : Prop :=
  ∀ {U : Scheme.{0}} (s : U ⟶ pt) (n : ℕ), CurveRank s n → PlaneProjection C(s) n

/-- Count the inverse images of the strips, using closedness to
obtain an ordinary covering away from the exceptional values. -/
theorem PlaneProjection.tiled {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (h : PlaneProjection X n) (basis : DiscBasis X) : Tiled X n := by
  obtain ⟨p, S, d, hc, hs, hf, hl, hd, hn⟩ := h
  have cov := hc.isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ => hf z) hl
  obtain ⟨I, J, E, V, W, O, P, Q, hi, hj, he, hne, eq, -, hv, hw, hq, count⟩ :=
    plane_bands p basis hc hs hf d S cov hd
  exact ⟨I, J, E, V, W, O, P, Q, hi, hj, he, hne, eq, hv, hw, hq, by omega⟩

theorem CurveProjections.tiles (c : CurveProjections) : CurveTiles := by
  intro U s n h
  have := h.affine.2.2
  have := curve_metrizable s h.elementary
  apply (c s n h).tiled
  intro x O hx
  obtain ⟨V, hv, hl, _, hc, -⟩ := smooth_basis s x O hx
  exact ⟨V, hv, hl, hc⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
