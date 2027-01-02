module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransposeIso

/-!
# Returning to the reduced module map

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Transport the kernel and cokernel test from a reduced derived
transpose back to ordinary scalar extension.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)

local notation "H(" R "," n ")" => homologyFunctor (ModuleCat R : Type 2) n


/-- The reduced linear test follows from the same test on the
reduction of the derived transpose. -/
theorem transposeH_of_reduced (hf : f.Flat) (p : ℕ) (n : ℤ)
    {X : DerivedCategory (ModuleCat.{1} R)} {Y : DerivedCategory (ModuleCat.{1} S)}
    (b : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y) (x : S)
    (h : killsDefect x ((derivedReduction p ⋙ H(S,n)).map
      (((extendAdj f).homEquiv _ _).symm b))) :
    killsDefect x (transposeH f p n b) := by
  let d := (derivedReduction p).map b ≫
    (mapReduction (ModuleCat.restrictScalars.{1} f) p).hom.app Y
  have := extend_reduction_isIso f hf p X
  let r := (H(S,n)).mapIso (asIso
    (reductionMate (ModuleCat.restrictScalars.{1} f) p (extendAdj f) X))
  have hu : killsDefect x ((H(S,n)).map (((extendAdj f).homEquiv _ _).symm d)) := by
    refine h.of_square r.symm (Iso.refl _) ?_
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    dsimp only [r, Functor.mapIso_hom, asIso_hom]
    rw [Functor.comp_map, ← Functor.map_comp, reductionMate_transpose]
  obtain ⟨v,hv⟩ := plainTranspose_arrow f hf n d
  change killsDefect x (plainTranspose f n d)
  refine hu.of_square v.symm (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, hv, Iso.inv_hom_id_assoc]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
