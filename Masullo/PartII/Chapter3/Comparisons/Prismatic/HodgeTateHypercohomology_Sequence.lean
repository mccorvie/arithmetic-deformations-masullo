module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Abutment
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# The page and convergence assertion

Paper: Complete Proposition II.3.8.3.2, p. 210. The filtration is on the cohomology of the specified abutment and its successive quotients are identified at every stable page.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows DerivedCategory
open Masullo.ADIV.Interpolation.HodgeTateSpectral

universe u v w t s l

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {R : Type t} [CommRing R] [HasDerivedCategory.{l} (ModuleCat.{s} R)]
  (G : DerivedCategory A ⥤ DerivedCategory (ModuleCat.{s} R))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Spectral sequence with
second page given by derived sections of the indicated objects and abutment
given by the cohomology of T. -/
@[expose] def HasHodgeTateSequence (W : ℕ → A) (T : DerivedCategory (ModuleCat.{s} R)) : Prop :=
  ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{s} R),
    (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅
      (homologyFunctor _ i).obj (G.obj ((singleFunctor A 0).obj (W j))))) ∧
    ∀ d : ℕ, let M := (homologyFunctor _ d).obj T
              ∃ F : ℕ → Submodule R M, Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
                ∀ i j : ℕ, i+j = d → ∀ (r : ℤ) (_hr : (d : ℤ) + 2 ≤ r),
                  Nonempty ((E.page r (by omega)).X (i,j) ≅
                    ModuleCat.of R (F i ⧸ (F (i+1)).comap (F i).subtype))

end Masullo.ADIV.PrimeComparison.HodgeTateChart
