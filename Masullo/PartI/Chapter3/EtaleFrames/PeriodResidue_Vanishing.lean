module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodResidue_Diagram
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodResidue_NormalizedLift

/-!
# The diagonal vanishing for the residue diagram

Paper: Complete I.3.5.3.1, pp. 102–103. If normalized cochains in one degree map to multiples of r, the same normalized term of the image modulo r is zero.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Scholze

variable {A B : SimplexCategory ⥤ CommAlgCat.{0} R}
variable (r : R) (f : A ⟶ B)

local notation "U" => RelativeAlgebra.modules R

open Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.NormalizedLimit
open AlgebraicTopology Opposite
open scoped Simplicial

/-- Normalized divisibility as a condition on the underlying algebra elements. -/
@[expose] def NormalDivisible (n : ℕ) : Prop :=
  ∀ x : cosimplicialNormSubmodule ((U).obj A) n,
    ∃ y : B.obj ⦋n⦌, r • y = (f.app ⦋n⦌).hom x.val

theorem residue_vanish (n : ℕ) (h : NormalDivisible r f n) :
    Subsingleton (cosimplicialNormSubmodule ((U).obj (residueDiagram r f)) n) := by
  have hz (y : cosimplicialNormSubmodule ((U).obj (residueDiagram r f)) n) : y = 0 := by
    obtain ⟨x,hx⟩ := normalized_lift ((U).map (residueProjection r f)) n
      (residue_surjective r f ⦋n⦌) y
    exact Subtype.ext (hx.symm.trans ((residue_zero r f ⦋n⦌ x.val).mpr (h x)))
  exact ⟨fun y z => (hz y).trans (hz z).symm⟩
end Masullo.Complete.EInfinity.BEDecalage.Residue
