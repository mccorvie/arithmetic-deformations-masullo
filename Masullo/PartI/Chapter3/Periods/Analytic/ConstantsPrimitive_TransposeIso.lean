module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LinearSquare
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp

/-!
# Cohomology of the transpose as a map

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The chosen scalar adjunction and the computed one are compared by
uniqueness. This time we need the resulting isomorphism of arrows.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence
attribute [local instance] HasDerivedCategory.standard
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)

local notation "H(" R "," n ")" => homologyFunctor (ModuleCat R : Type 2) n


/-- The ordinary transpose of a map on cohomology, before reduction. -/
@[expose] def plainTranspose (n : ℤ)
    {X : DerivedCategory (ModuleCat.{1} R)} {Y : DerivedCategory (ModuleCat.{1} S)}
    (b : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y) :
    (ModuleCat.extendScalars.{1,1,1} f).obj ((H(R,n)).obj X) ⟶ (H(S,n)).obj Y :=
  ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
    ((H(R,n)).map b ≫ ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso n).hom.app Y)

/-- The two transposes agree on cohomology after a change of the source
by the isomorphism coming from the adjunction unit. -/
theorem plainTranspose_arrow (hf : f.Flat) (n : ℤ)
    {X : DerivedCategory (ModuleCat.{1} R)} {Y : DerivedCategory (ModuleCat.{1} S)}
    (b : X ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj Y) :
    ∃ e : (ModuleCat.extendScalars.{1,1,1} f).obj ((H(R,n)).obj X) ≅
        (H(S,n)).obj ((totalDerivedExtensionScalars.{1,1,1} f).functor.obj X),
      plainTranspose f n b = e.hom ≫ (H(S,n)).map (((extendAdj f).homEquiv _ _).symm b) := by
  let a := @derivedExtensionScalarsAdjunction.{1,1,1} R S _ _ f _ _
    (totalDerivedExtensionScalars.{1,1,1} f).functor
    (totalDerivedExtensionScalars.{1,1,1} f).comparison
    (totalDerivedExtensionScalars.{1,1,1} f).isLeftDerived
  let e := ((extendAdj f).leftAdjointUniq a).app X
  let t := (flatDerivedHomologyIso f hf n).app X
  let u := ((extendAdj f).homEquiv _ _).symm b
  refine ⟨t.symm ≪≫ (H(S,n)).mapIso e.symm, ?_⟩
  have hu : (extendAdj f).unit.app X ≫
      (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.map e.hom = a.unit.app X :=
    Adjunction.unit_leftAdjointUniq_hom_app (extendAdj f) a X
  have hv : a.unit.app X ≫
      (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.map (e.inv ≫ u) = b := by
    rw [← hu, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
    exact ((extendAdj f).homEquiv _ _).apply_symm_apply b
  have he := homology_derivedUnit_comp_flatDerivedHomologyIso_hom f hf n X
  have hn := ((ModuleCat.restrictScalars.{1} f).mapDerivedCategoryHomologyIso n).hom.naturality
    (e.inv ≫ u)
  simp only [Functor.comp_map] at hn
  change plainTranspose f n b = (t.inv ≫ (H(S,n)).map e.inv) ≫ (H(S,n)).map u
  rw [Category.assoc, ← Functor.map_comp]
  apply ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).injective
  rw [plainTranspose, Equiv.apply_symm_apply, Adjunction.homEquiv_unit,
    Functor.map_comp, ← he, Category.assoc, Category.assoc, ← Functor.map_comp_assoc]
  change _ = (H(R,n)).map (a.unit.app X) ≫ _ ≫
    (ModuleCat.restrictScalars.{1} f).map (t.hom ≫ t.inv) ≫ _
  rw [Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, ← hn,
    ← Functor.map_comp_assoc, hv]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
