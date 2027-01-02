module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_SpecialAlgebra

/-!
# Extension by zero and the adjunction for reduction

Paper: Complete I.3.5.5.1, p. 107. Track the unit of extension of scalars under extension by
zero, including the two canonical degree identifications.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor


open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

variable {A R : Type} [CommRing A] [CommRing R] (f : A →+* R)
local notation "adj" => ModuleCat.extendRestrictScalarsAdj f
local notation "U" => ModuleCat.restrictScalars f
local notation "L" => ModuleCat.extendScalars f
local notation "UN" => CategoryTheory.Functor.mapHomologicalComplex U (ComplexShape.up ℕ)
local notation "UZ" => CategoryTheory.Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "LN" => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℕ)
local notation "LZ" => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
local notation "e" => ComplexShape.embeddingUpNat
local notation "DR" => CategoryTheory.Functor.mapDerivedCategory U
local notation "T" => totalDerivedExtensionScalars f

variable (K : CochainComplex (ModuleCat.{0} A) ℕ) (Y : CochainComplex (ModuleCat.{0} R) ℕ)

private theorem inverse_component (j : ℕ) (i : ℤ) (h : (e).f j = i) :
    (mapHomologicalComplexExtendIso L K e).inv.f i =
      (L).map (K.extendXIso e h).hom ≫ (((LN).obj K).extendXIso e h).inv := by
  apply (cancel_epi ((mapHomologicalComplexExtendIso L K e).hom.f i)).mp
  rw [← comp_f, Iso.hom_inv_id, id_f, mapHomologicalComplexExtendIso_hom_f _ _ _ h,
    Category.assoc, ← Category.assoc ((L).map _), ← Functor.map_comp, Iso.inv_hom_id,
    (L).map_id, Category.id_comp, Iso.hom_inv_id]

theorem extend_adjoint
    (a : K ⟶ (UN).obj Y) (b : (LN).obj K ⟶ Y)
    (h : ∀ n, a.f n = (adj).unit.app (K.X n) ≫ (U).map (b.f n)) :
    extendMap a e ≫ (mapHomologicalComplexExtendIso U Y e).hom =
      ((adj).mapHomologicalComplex (.up ℤ)).unit.app (K.extend e) ≫
        (UZ).map ((mapHomologicalComplexExtendIso L K e).inv ≫ extendMap b e) := by
  ext i : 1
  cases h' : (e).r i with
  | none => exact (K.isZero_extend_X' e i h').eq_of_src _ _
  | some j =>
    have hi := (e).f_eq_of_r_eq_some h'
    rw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ hi, h,
      comp_f, Functor.mapHomologicalComplex_map_f, comp_f, inverse_component _ _ _ _ hi,
      extendMap_f _ _ hi, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    change (K.extendXIso e hi).hom ≫ _ = (adj).unit.app ((K.extend e).X i) ≫ _
    have hu : (K.extendXIso e hi).hom ≫ (adj).unit.app (K.X j) =
        (adj).unit.app ((K.extend e).X i) ≫ (U).map ((L).map (K.extendXIso e hi).hom) :=
      (adj).unit.naturality _
    rw [(U).map_comp, (U).map_comp, ← Category.assoc, hu, Category.assoc]

end Masullo.Complete.EInfinity.RelativeTaylor
