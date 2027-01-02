module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Intervals

/-!
# The first quadrant sequence on a given abutment

Paper: Complete Proposition II.3.8.3.2, p. 210. Model the graded pieces and full interval by specified isomorphisms.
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
variable [G.CommShift ℤ] [G.IsTriangulated] (K : DerivedCategory A)

/-- Transport the second page from the cohomology objects and the
abutment from derived sections of the given connective complex. -/
theorem htSequence [K.IsGE 0] (hG : ∀ (X : DerivedCategory A) (n : ℤ),
    X.IsGE n → (G.obj X).IsGE n)
    (W : ℕ → A) (T : DerivedCategory (ModuleCat.{s} R))
    (w : ∀ j : ℕ, W j ≅ (homologyFunctor A j).obj K) (e : T ≅ G.obj K) :
    HasHodgeTateSequence G W T := by
  let X := htIntervals G K
  have : X.IsFirstQuadrant := htIntervals_firstQuadrant G K hG
  let M := fun d : ℕ => (homologyFunctor _ d).obj T
  obtain ⟨h₂,hF⟩ := firstQuadrant_abutment X M
    (fun d => ⟨(homologyFunctor _ d).mapIso e.symm⟩)
  refine ⟨X.E₂SpectralSequenceNat,?_,hF⟩
  intro i j
  exact ⟨(h₂ i j).some ≪≫ htIntervalStep G K i j ≪≫
    (singleFunctor A 0 ⋙ G ⋙ homologyFunctor _ i).mapIso (w j).symm⟩

end Masullo.ADIV.PrimeComparison.HodgeTateChart
