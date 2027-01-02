module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar

/-!
# The unit on any presentation by an unbounded complex

Paper: Complete I.1.6.4.3, p. 46. After the comparison to ordinary
tensor, the map from the old base is the localization of the chain
adjunction unit. No acyclicity is required for that equation.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory TauCeti SSet SSet.HomotopyCategory DerivedCategory
open CAlgEndpoint AlgebraTotalization
attribute [local instance] HasDerivedCategory.standard modAdditive

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  {a : (TotalLoc.derivedAlgebras R).obj.HomotopyCategory}
  {X : CochainComplex (ModuleCat.{0} R) ℤ}
local notation "U" T:max => algebraToDerived (CommRingCat.of T)
local notation "A" => mapHomotopyCategory (extend φ)
local notation "L" => derived φ
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)
local notation "Res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars φ)
variable (i : (U R).obj a ≅ Q.obj X)

/-- The canonical map from the underlying object of the extended algebra
to the ordinary tensor of this complex. -/
@[expose] def toOrdinary :
    (U S).obj ((A).obj a) ⟶ Q.obj ((E).obj X) :=
  (underlyingIso φ).inv.app a ≫ (L).functor.map i.hom ≫ (L).comparison.app X

theorem toOrdinary_isIso (h : IsIso ((L).comparison.app X)) : IsIso (toOrdinary φ i) := by
  exact ((underlyingIso φ).symm.app a ≪≫ (L).functor.mapIso i ≪≫
    @asIso _ _ _ _ ((L).comparison.app X) h).isIso_hom

theorem toOrdinary_kFlat (h : X.KFlat) : IsIso (toOrdinary φ i) :=
  toOrdinary_isIso φ i ((L).comparison_isIso_of_kFlat X h)

/-- Compute the adjoint of any chain map out of this tensor presentation. -/
theorem unit_comp {Y : CochainComplex (ModuleCat.{0} S) ℤ} (g : (E).obj X ⟶ Y) :
    (AlgebraScalar.unit φ).app a ≫ (Res).map (toOrdinary φ i ≫ Q.map g) =
      i.hom ≫ Q.map (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} φ).mapHomologicalComplex
        (.up ℤ)).homEquiv _ _ g) ≫
          (ModuleCat.restrictScalars.{0} φ).mapDerivedCategoryFactors.inv.app Y := by
  rw [← unit_adjoint, ← Adjunction.homEquiv_naturality_right, toOrdinary, Category.assoc]
  erw [Iso.hom_inv_id_app_assoc, Category.assoc, Adjunction.homEquiv_naturality_left,
    comparison_adjoint]

/-- In particular the extension map itself is the adjunction unit on cochains. -/
theorem unit_on_complex :
    (AlgebraScalar.unit φ).app a ≫ (Res).map (toOrdinary φ i) =
      i.hom ≫ Q.map (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} φ).mapHomologicalComplex
        (.up ℤ)).unit.app X) ≫
          (ModuleCat.restrictScalars.{0} φ).mapDerivedCategoryFactors.inv.app ((E).obj X) := by
  have h := unit_comp φ i (𝟙 ((E).obj X))
  erw [Q.map_id, Category.comp_id, Adjunction.homEquiv_unit,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

end Masullo.Complete.EInfinity.AlgebraScalar
