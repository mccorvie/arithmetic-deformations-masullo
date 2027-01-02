module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Cohomology

/-!
# Reduction of the comparison to ordinary scalar extension

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compute the reduction of the actual derived transpose on
cohomology of the reduced complexes, including the change of scalars.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)

local notation "H(" R "," n ")" => homologyFunctor (ModuleCat R : Type 2) n

/-- Map on reduced cohomology before extension of scalars. -/
@[expose] def reducedLinearMap (p : ℕ) (n : ℤ)
    {X : DerivedCategory (ModuleCat.{1} R)} {Y : DerivedCategory (ModuleCat.{1} S)}
    (b : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y) :
    (H(R,n)).obj ((derivedReduction p).obj X) ⟶
      (ModuleCat.restrictScalars.{1} f).obj ((H(S,n)).obj ((derivedReduction p).obj Y)) :=
  (H(R,n)).map ((derivedReduction p).map b ≫
    (mapReduction (ModuleCat.restrictScalars.{1} f) p).hom.app Y) ≫
      ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso n).hom.app _

/-- The kernel and cokernel test after reduction for the derived transpose
follows from the same test for the ordinary transpose on reduced cohomology. -/
theorem killsDefect.reduced_transpose (hf : f.Flat) (p : ℕ) (n : ℤ)
    {X : DerivedCategory (ModuleCat.{1} R)} {Y : DerivedCategory (ModuleCat.{1} S)}
    (b : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y) (x : S)
    (h : killsDefect x (((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
      (reducedLinearMap f p n b))) :
    killsDefect x ((derivedReduction p ⋙ H(S,n)).map (((extendAdj f).homEquiv _ _).symm b)) := by
  let d := (derivedReduction p).map b ≫ (mapReduction (ModuleCat.restrictScalars.{1} f) p).hom.app Y
  have hu := killsDefect.derived_transpose f hf n d x h
  have := extend_reduction_isIso f hf p X
  refine hu.of_square ((H(S,n)).mapIso (asIso
    (reductionMate (ModuleCat.restrictScalars.{1} f) p (extendAdj f) X))) (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, asIso_hom, Functor.comp_map,
    ← Functor.map_comp, reductionMate_transpose]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
