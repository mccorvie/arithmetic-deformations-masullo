module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower_Diagram
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagonal

/-!
# Restriction of the relative Čech–Alexander resolutions

Paper: Complete Theorem II.3.8.2.1, p. 208. We use the prescribed generating sets and a fixed family of Adams diagonals.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry CrystallineTower.Marked CrystallineTower
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "T" => B ⧸ J
local notation "R" C:arg => Finite.sections C
local notation "Y" C:arg => adamsPullback G (R C) p
local notation "coord" C:arg => pullbackCoordinate G (R C) p

/-- The relative Čech–Alexander object on a diagonal chart. -/
def cover (p : Nat.Primes) (N : Normalization G) (C : DiagonalChart f) :
    MarkedDiagram N (Finite.chart N C) p :=
  (resolutions_exist N (Finite.chart N C) p).choose

theorem cover_spec (p : Nat.Primes) (N : Normalization G) (C : DiagonalChart f) :
    (cover p N C).IsCechAlexander :=
  (resolutions_exist N (Finite.chart N C) p).choose_spec.choose_spec.1

variable (M : MarkedFamily p N f)

/-- Evaluation on the chosen Adams diagonal. -/
def evaluate (C : DiagonalChart f) :
    (cover p N C).algebras ⟶ (M.diagram C).algebras :=
  (evaluation_existsUnique (cover p N C) (M.diagram C) (cover_spec p N C)).exists.choose

theorem evaluate_spec (C : DiagonalChart f) :
    IsEvaluation (F := cover p N C) (D := M.diagram C) (evaluate M C) :=
  (evaluation_existsUnique (cover p N C) (M.diagram C) (cover_spec p N C)).exists.choose_spec

variable {C D E : DiagonalChart f}

local notation "A₀" C:arg => cover p N C
local notation "r" g:arg => Finite.restriction g
local notation "s" g:arg => MarkedFamily.restriction_generators (N := N) g

/-- Compatibility with the marked point and each lift of a generator. -/
@[expose] def Matches (g : C ⟶ D)
    (a : (cover p N C).algebras ⟶ (cover p N D).algebras) : Prop :=
  ∃ z : Y C →ₐ[T] Y D, (∀ x, z ((coord C) x) = (coord D) ((r g) x)) ∧
    Restricts (r g) (s g) z (A₀ C) (A₀ D) a

theorem change_exists (g : C ⟶ D) :
    ∃ a, Matches (p := p) (N := N) g a ∧ evaluate M C ≫ M.refine g = a ≫ evaluate M D := by
  obtain ⟨z, a, d, hz, ha, _, hx, h⟩ := evaluation_restriction (r g) (s g)
    (A₀ C) (M.diagram C) (A₀ D) (M.diagram D) (cover_spec p N C) (M.adams C)
    (cover_spec p N D) (M.adams D) _ (evaluate_spec M C) _ (evaluate_spec M D)
  have he : d = M.refine g := by
    apply NatTrans.ext
    funext t
    exact Interpolation.HodgeTateSpectral.adams_ext (M.diagram C) (M.diagram D)
      (M.adams C) (M.adams D) t t (D.envelope_flat t.len N)
      fun i => (hx t i).trans (M.refine_variable g t i).symm
  exact ⟨a, ⟨z, hz, ha⟩, he ▸ h⟩

/-- The restriction preserving the chosen lifts. -/
def changeCover (g : C ⟶ D) : (A₀ C).algebras ⟶ (A₀ D).algebras :=
  (change_exists M g).choose

theorem changeCover_matches (g : C ⟶ D) : Matches g (changeCover M g) :=
  (change_exists M g).choose_spec.1

theorem changeCover_evaluation (g : C ⟶ D) :
    evaluate M C ≫ M.refine g = changeCover M g ≫ evaluate M D :=
  (change_exists M g).choose_spec.2

end Masullo.ADIV.PrimeComparison.MarkedDescent
