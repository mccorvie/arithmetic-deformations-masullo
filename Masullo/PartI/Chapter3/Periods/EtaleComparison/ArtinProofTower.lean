module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibration
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRestriction
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.DescentFullyFaithful
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.TowerStep
import StacksFrontier.AlgebraicGeometry.Crystalline.FrobeniusAlphaPCoverSmooth
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible

/-!
# Open neighbourhoods admitting a tower of elementary fibrations

The dimension need only be constant in a neighbourhood of the chosen
point. At each stage we shrink the base around the image point and
use the cartesian square to keep the original point in the total space.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry GoodNeighbourhood

local notation "pt" => Spec (CommRingCat.of ℂ)

/-- A sequence of elementary fibrations terminating at the complex point. -/
@[expose] def Tower : ℕ → {X : Scheme.{0}} → (X ⟶ pt) → Prop
  | 0, _, s => IsIso s
  | d+1, X, s => ∃ (Y : Scheme.{0}) (f : X ⟶ Y) (t : Y ⟶ pt),
      IsElementaryFibration f ∧ Tower d t ∧ f ≫ t = s

/-- The open part of the compactification is smooth over the base. -/
theorem smooth_fibration {U S : Scheme.{0}} {f : U ⟶ S}
    (h : IsElementaryFibration f) : Smooth f := by
  obtain ⟨D, _, j, p, _, _, rfl, hp, -⟩ := h.exists_compactification
  have := SmoothOfRelativeDimension.smooth 1 p
  infer_instance

/-- Every stage of the tower is smooth over the complex numbers. -/
theorem Tower.smooth {X : Scheme.{0}} {s : X ⟶ pt} {d : ℕ} (h : Tower d s) :
    Smooth s := by
  induction d generalizing X with
  | zero =>
    have : IsIso s := h
    infer_instance
  | succ d ih =>
    obtain ⟨S, f, t, hf, ht, rfl⟩ := h
    have := smooth_fibration hf
    have := ih ht
    infer_instance

section
private theorem closed_in_open {Y : Scheme.{0}} (x : Y) (hx : IsClosed ({x} : Set Y))
    (V : Y.Opens) (hv : x ∈ V) :
    IsClosed ({⟨x, hv⟩} : Set V.toScheme) := by
  have e : ({⟨x, hv⟩} : Set V.toScheme) = V.ι ⁻¹' {x} := by
    ext y
    exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
  rw [e]
  exact hx.preimage V.ι.continuous

private theorem shrink_step {U S : Scheme.{0}} {f : U ⟶ S}
    (hf : IsElementaryFibration f) (q : S ⟶ pt)
    (x : U) (d : ℕ) (h : ∃ (T : Scheme.{0}) (a : T ⟶ S),
      IsOpenImmersion a ∧ f x ∈ Set.range a ∧ Tower d (a ≫ q)) :
    ∃ (W : Scheme.{0}) (j : W ⟶ U), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      Tower (d+1) (j ≫ f ≫ q) := by
  obtain ⟨T, a, ha, ⟨y, hy⟩, ht⟩ := h
  obtain ⟨W, j, g, hj, hg, sq⟩ := restrict_fibration hf a
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback sq x y hy.symm
  exact ⟨W, j, hj, ⟨z, hz⟩, T, g, a ≫ q, hg, ht, by
    rw [← Category.assoc, ← sq.w, Category.assoc]⟩

private theorem tower_irreducible (d : ℕ) {Y : Scheme.{0}} (p : Y ⟶ pt)
    [SmoothOfRelativeDimension d p] [IrreducibleSpace Y]
    (x : Y) (hx : IsClosed ({x} : Set Y)) :
    ∃ (W : Scheme.{0}) (j : W ⟶ Y),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ Tower d (j ≫ p) := by
  induction d generalizing Y with
  | zero =>
    have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
    obtain ⟨j, hj, hjx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p (𝟙 pt) x
      (Subsingleton.elim (α := pt) _ _)
    refine ⟨pt, j, isOpenImmersion_of_section_of_etale p j hj, ⟨default, hjx⟩, ?_⟩
    rw [hj]
    exact inferInstanceAs (IsIso (𝟙 pt))
  | succ d ih =>
    obtain ⟨U, S, q, f, hu, hf, hq, _, hs, e⟩ := fibration_neighbourhood p d x hx
    have : Smooth q := SmoothOfRelativeDimension.smooth d q
    have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace q
    have : Smooth f := smooth_fibration hf
    let y : U.toScheme := ⟨x, hu⟩
    have hy : IsClosed ({f y} : Set S) :=
      f.closedPoints_subset_preimage_closedPoints (closed_in_open x hx U hu)
    obtain ⟨W, j, hj, ⟨z, hz⟩, ht⟩ := shrink_step hf q y d (ih q (f y) hy)
    refine ⟨W, j ≫ U.ι, inferInstance, ⟨z, ?_⟩, ?_⟩
    · exact congrArg U.ι hz
    · rw [Category.assoc, ← e]
      exact ht

end

/-- A smooth scheme admits an open tower neighbourhood of each closed
point. This is a local assertion, with no global irreducibility or
equidimensionality assumption. -/
theorem tower_neighbourhood {Y : Scheme.{0}} (p : Y ⟶ pt) [Smooth p]
    (x : Y) (hx : IsClosed ({x} : Set Y)) :
    ∃ (W : Scheme.{0}) (j : W ⟶ Y), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      ∃ d, Tower d (j ≫ p) := by
  obtain ⟨U, hu, d, hd⟩ := Smooth.exists_smoothOfRelativeDimension_nbhd p x
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
  have : IsNormal U.toScheme := isNormal_of_smooth_over_field (U.ι ≫ p)
  obtain ⟨V, hv, hi⟩ := exists_isIntegral_opens_of_isNormal U.toScheme ⟨x, hu⟩
  have hcomp : SmoothOfRelativeDimension (0 + d) (V.ι ≫ U.ι ≫ p) := inferInstance
  rw [Nat.zero_add] at hcomp
  obtain ⟨W, j, hj, ⟨z, hz⟩, ht⟩ := tower_irreducible d (V.ι ≫ U.ι ≫ p)
    ⟨⟨x, hu⟩, hv⟩ (closed_in_open _ (closed_in_open x hx U hu) V hv)
  refine ⟨W, j ≫ V.ι ≫ U.ι, inferInstance, ⟨z, ?_⟩, d, ?_⟩
  · exact congrArg (V.ι ≫ U.ι) hz
  · rw [Category.assoc, Category.assoc]
    exact ht

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
