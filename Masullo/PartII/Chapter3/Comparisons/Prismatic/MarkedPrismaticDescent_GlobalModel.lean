module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_RootComparisons
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Transpose

/-!
# Descent in the derived category of diagrams

Paper: Complete Theorem II.3.8.2.1, p. 208. Use both maps to rooted cochains before taking a limit.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos ChaoticNerve
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.SectionModels Masullo.Roos SiteSquare

universe u

open TauCeti HomologicalComplex HodgeTateChart Prismatic CechCochains
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}

local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℕ)

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

/-- Coherent comparison on the category of charts, prior to the derived limit. -/
theorem FrameFamily.coherent (F : FrameFamily (P := P) V D) :
    Nonempty (Plus.ι.obj (sectionDiagram P V) ≅
      largeObject P.obj.carrier (cofaceModels D)) := by
  obtain ⟨a⟩ := large_quasiIso P.obj.carrier F.fromSections F.fromSections_quasiIso
  obtain ⟨b⟩ := large_quasiIso P.obj.carrier F.fromCofaces F.fromCofaces_quasiIso
  exact ⟨a ≪≫ b.symm⟩

section Comparison
variable {R : Type u} [CommRing R] {I : Type u} [SmallCategory I]
  {Z Z' : I ⥤ CosimplicialObject (CommAlgCat.{u} R)}

/-- A map of cosimplicial algebras over a chart category that is a quasi-isomorphism
on the alternating complexes induces an isomorphism on the reindexed diagrams. -/
theorem comparison (g : J ⥤ I) (a : Z ⟶ Z')
    (h : ∀ i, QuasiIso (HodgeTateChart.cechLin (a.app i))) :
    Nonempty (largeObject R (cofaceModels (g ⋙ Z)) ≅
      largeObject R (cofaceModels (g ⋙ Z'))) := by
  let w := Functor.whiskerLeft g (Functor.whiskerRight a
    (affineCochains R ⋙ (ModuleCat.uliftFunctor.{u + 1,u} R).mapHomologicalComplex (.up ℕ)))
  exact large_quasiIso R w (fun j => h (g.obj j))

end Comparison

end Masullo.ADIV.PrimeComparison.MarkedDescent
