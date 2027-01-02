module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Extension
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Arrow
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp

/-!
# The underived transpose on cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compare the transpose for the particular derived adjunction of the
period map with the ordinary transpose on cohomology through the unit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence
attribute [local instance] HasDerivedCategory.standard
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)

local notation "H(" R "," n ")" => homologyFunctor (ModuleCat R : Type 2) n

private theorem homology_unit (hf : f.Flat) (n : ℤ) (X : DerivedCategory (ModuleCat.{1} R)) :
    ∃ e : (H(S,n)).obj ((totalDerivedExtensionScalars.{1,1,1} f).functor.obj X) ≅
        (ModuleCat.extendScalars.{1,1,1} f).obj ((H(R,n)).obj X),
      (H(R,n)).map ((extendAdj f).unit.app X) ≫
        ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso n).hom.app
          ((totalDerivedExtensionScalars.{1,1,1} f).functor.obj X) ≫
        (ModuleCat.restrictScalars.{1} f).map e.hom =
          (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).unit.app ((H(R,n)).obj X) := by
  let a := @derivedExtensionScalarsAdjunction.{1,1,1} R S _ _ f _ _
    (totalDerivedExtensionScalars.{1,1,1} f).functor
    (totalDerivedExtensionScalars.{1,1,1} f).comparison
    (totalDerivedExtensionScalars.{1,1,1} f).isLeftDerived
  let e := ((extendAdj f).leftAdjointUniq a).app X
  refine ⟨(H(S,n)).mapIso e ≪≫ (flatDerivedHomologyIso f hf n).app X, ?_⟩
  have hu : (extendAdj f).unit.app X ≫
      (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.map e.hom = a.unit.app X :=
    Adjunction.unit_leftAdjointUniq_hom_app (extendAdj f) a X
  have hn := ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso n).hom.naturality e.hom
  simp only [Functor.comp_map] at hn
  rw [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    ← Category.assoc _ _ ((ModuleCat.restrictScalars.{1} f).map _),
    ← hn, ← Category.assoc, ← Functor.map_comp_assoc, hu]
  exact homology_derivedUnit_comp_flatDerivedHomologyIso_hom f hf n X

/-- Taking cohomology of the transpose for flat derived scalar extension
has the same kernel and cokernel test as ordinary scalar extension. -/
theorem killsDefect.derived_transpose (hf : f.Flat) (n : ℤ)
    {X : DerivedCategory (ModuleCat.{1} R)} {Y : DerivedCategory (ModuleCat.{1} S)}
    (b : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y) (x : S)
    (h : killsDefect x (((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
      ((H(R,n)).map b ≫ ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso n).hom.app Y))) :
    killsDefect x ((H(S,n)).map (((extendAdj f).homEquiv _ _).symm b)) := by
  obtain ⟨e, he⟩ := homology_unit f hf n X
  refine h.of_square e.symm (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
  apply ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp,
    ← he, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  let u := ((extendAdj f).homEquiv X Y).symm b
  have hn := ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso n).hom.naturality u
  simp only [Functor.comp_map] at hn
  have hv : (extendAdj f).unit.app X ≫ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.map u = b :=
    ((extendAdj f).homEquiv X Y).apply_symm_apply b
  rw [← hn, ← Functor.map_comp_assoc, hv]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
