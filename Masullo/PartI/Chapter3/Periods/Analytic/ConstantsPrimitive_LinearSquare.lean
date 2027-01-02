module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Transpose

/-!
# The square on reduced cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pass the given square to ordinary scalar extension including
the two restriction isomorphisms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory DerivedCategory
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (q : ℕ) (i : ℤ) {X X' : DerivedCategory (ModuleCat.{1} R)}
    {Y Y' : DerivedCategory (ModuleCat.{1} S)}

local notation "F(" R ")" => (derivedReduction q ⋙ homologyFunctor (ModuleCat R : Type 2) i)


/-- Kernel and cokernel will be tested on this module map. -/
@[expose] def transposeH (a : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y) :
    (ModuleCat.extendScalars.{1,1,1} f).obj ((F(R)).obj X) ⟶ (F(S)).obj Y :=
  ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
    (reducedLinearMap f q i a)

/-- Naturality of the actual restriction and transpose on reduced cohomology. -/
theorem transposeH_square
    (a : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y)
    (b : X' ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y')
    (h : u ≫ b = a ≫ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.map v) :
    (ModuleCat.extendScalars.{1,1,1} f).map ((F(R)).map u) ≫ transposeH f q i b =
      transposeH f q i a ≫ (F(S)).map v := by
  unfold transposeH
  apply (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv_naturality_right_square
  have hr := (mapReduction (ModuleCat.restrictScalars.{1} f) q).hom.naturality v
  have ht := ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso i).hom.naturality
    ((derivedReduction q).map v)
  simp only [Functor.comp_map] at hr ht
  rw [reducedLinearMap, reducedLinearMap, Functor.comp_map, Functor.comp_map,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h, (derivedReduction q).map_comp,
    Category.assoc, hr]
  simp only [Functor.map_comp, Category.assoc, ht]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
