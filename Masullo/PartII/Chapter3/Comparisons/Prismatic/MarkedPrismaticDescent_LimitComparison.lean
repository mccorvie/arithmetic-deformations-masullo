module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_GlobalModel

/-!
# A single derived limit indexed by charts and simplices

Paper: Complete Theorem II.3.8.2.1, p. 208. Reduce to a diagram of algebras in the base universe.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.StringCobar
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  (R : Type u) [CommRing R] (e : J ≌ I)
open Masullo.ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

local notation "H" => raiseDiagram R e
local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
open HomologicalComplex
local notation "E₊" => ComplexShape.embeddingUpNat


/-- If the diagram is presented by simultaneous affine cochain models, its
derived limit computes the cohomology of the diagram of individual terms.
All operations on the right, apart from the final universe change, are small. -/
theorem limitModel (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))
    (T : Plus (J ⥤ ModuleCat.{u + 1} R))
    (h : Nonempty (Plus.ι.obj T ≅ largeObject R (cofaceModels (e.functor ⋙ Z)))) :
    Nonempty (Plus.ι.obj ((diagramRlim R J).obj T) ≅
      (ModuleCat.uliftFunctor.{u + 1, u} R).mapDerivedCategory.obj
        (derivedRow (Functor.uncurry.obj Z ⋙
          forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)))) := by
  let U := forget₂ (CommAlgCat.{u} R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := derivedLimit R e (Z ⋙ affineCochains R) T
    (a ≪≫ raiseIso R e (Z ⋙ affineCochains R))
  obtain ⟨c⟩ := derivedDiagram_cofaces (Z ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj U)
  exact ⟨b ≪≫ (ModuleCat.uliftFunctor.{u + 1, u} R).mapDerivedCategory.mapIso c⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
