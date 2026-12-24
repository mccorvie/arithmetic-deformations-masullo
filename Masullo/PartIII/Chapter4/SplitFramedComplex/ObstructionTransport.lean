module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Categorical transport of lifted module coordinates, used in Complete Proposition
III.4.6.2.1 (p. 359). -/

public section
noncomputable section

namespace Masullo.ADIII.ObstructionTransport

open CategoryTheory Limits

section CoordMaps

variable {O : Type} [CommRing O]

private theorem obs_moduleCatLift_full : (moduleCatLift O).Full := by
  change (ModuleCat.uliftFunctor.{1, 0} O ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := O)).toRingHom).Full
  infer_instance

private theorem obs_moduleCatLift_faithful : (moduleCatLift O).Faithful := by
  change (ModuleCat.uliftFunctor.{1, 0} O ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := O)).toRingHom).Faithful
  infer_instance

/-- Transport a map on completed-fibre cohomology to the small coordinate modules. -/
def obsCoordinateMap {A B : ModuleCat.{1} (ULift.{1} O)} {X Y : ModuleCat.{0} O}
    (e : A ≅ (moduleCatLift O).obj X) (e' : B ≅ (moduleCatLift O).obj Y) (f : A ⟶ B) :
    X →ₗ[O] Y := by
  have : (moduleCatLift O).Full := obs_moduleCatLift_full
  exact ((moduleCatLift O).preimage (e.inv ≫ f ≫ e'.hom)).hom

/-- Lifting the transported map recovers its conjugate between the lifted modules. -/
theorem obsCoordinateMap_lift {A B : ModuleCat.{1} (ULift.{1} O)} {X Y : ModuleCat.{0} O}
    (e : A ≅ (moduleCatLift O).obj X) (e' : B ≅ (moduleCatLift O).obj Y) (f : A ⟶ B) :
    (moduleCatLift O).map (ModuleCat.ofHom (obsCoordinateMap e e' f)) =
      e.inv ≫ f ≫ e'.hom := by
  have : (moduleCatLift O).Full := obs_moduleCatLift_full
  exact (moduleCatLift O).map_preimage _

/-- Equality of the lifted linear maps implies equality on the small modules. -/
theorem obsLiftMap_injective {X Y : ModuleCat.{0} O} {f g : X →ₗ[O] Y}
    (h : (moduleCatLift O).map (ModuleCat.ofHom f) =
      (moduleCatLift O).map (ModuleCat.ofHom g)) : f = g := by
  have : (moduleCatLift O).Faithful := obs_moduleCatLift_faithful
  exact congrArg ModuleCat.Hom.hom ((moduleCatLift O).map_injective h)

/-- Transport preserves the identity map when the coordinate identification is fixed. -/
theorem obsCoordinateMap_id {A : ModuleCat.{1} (ULift.{1} O)} {X : ModuleCat.{0} O}
    (e : A ≅ (moduleCatLift O).obj X) :
    obsCoordinateMap e e (𝟙 A) = LinearMap.id := by
  apply obsLiftMap_injective
  rw [obsCoordinateMap_lift]
  change e.inv ≫ 𝟙 A ≫ e.hom = (moduleCatLift O).map (𝟙 X)
  rw [(moduleCatLift O).map_id X, Category.id_comp, Iso.inv_hom_id]

/-- Transport preserves composition through the intermediate coordinate identification. -/
theorem obsCoordinateMap_comp {A B C : ModuleCat.{1} (ULift.{1} O)}
    {X Y Z : ModuleCat.{0} O} (e : A ≅ (moduleCatLift O).obj X)
    (e' : B ≅ (moduleCatLift O).obj Y) (e'' : C ≅ (moduleCatLift O).obj Z)
    (f : A ⟶ B) (g : B ⟶ C) :
    obsCoordinateMap e e'' (f ≫ g) =
      obsCoordinateMap e' e'' g ∘ₗ obsCoordinateMap e e' f := by
  apply obsLiftMap_injective
  rw [obsCoordinateMap_lift]
  change _ = (moduleCatLift O).map
    (ModuleCat.ofHom (obsCoordinateMap e e' f) ≫ ModuleCat.ofHom (obsCoordinateMap e' e'' g))
  rw [Functor.map_comp, obsCoordinateMap_lift, obsCoordinateMap_lift]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- A zero transported map comes from a zero map on the lifted objects. -/
theorem obsCoordinateMap_zero {A B : ModuleCat.{1} (ULift.{1} O)}
    {X Y : ModuleCat.{0} O} (e : A ≅ (moduleCatLift O).obj X)
    (e' : B ≅ (moduleCatLift O).obj Y) (f : A ⟶ B)
    (hf : obsCoordinateMap e e' f = 0) : f = 0 := by
  have h := obsCoordinateMap_lift e e' f
  rw [hf, ModuleCat.ofHom_zero, Functor.map_zero] at h
  have h' := congrArg (fun a ↦ e.hom ≫ a ≫ e'.inv) h
  simpa only [comp_zero, zero_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h'.symm

end CoordMaps

end Masullo.ADIII.ObstructionTransport
