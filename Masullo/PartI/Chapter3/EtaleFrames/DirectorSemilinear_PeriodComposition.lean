module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodTranspose

/-!
# The tensor reassociation and the derived comparison
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "C" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "E" t:max => Functor.mapHomologicalComplex (ModuleCat.extendScalars t) (ComplexShape.up ℤ)

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)

/-- The reassociation of degreewise extensions, before localization. -/
@[expose] def reassociate : E (g.comp f) ≅ E f ⋙ E g :=
  NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) (ComplexShape.up ℤ)

theorem reassociate_map (X : C A) :
    Q.map ((reassociate f g).hom.app X) =
      (extensionOfScalarsComplexComp.{0,0} f g).hom.app X := rfl

/-- The ordinary associator presents the derived composition constraint
when both canonical comparison maps are retained. -/
theorem composition_comparison (X : C A) :
    (totalDerivedExtensionScalarsComp.{0,0} f g).inv.app (Q.obj X) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map
        ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app X) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).comparison.app ((E f).obj X) =
    (totalDerivedExtensionScalars.{0,0,0} (g.comp f)).comparison.app X ≫ Q.map ((reassociate f g).hom.app X) := by
  rw [reassociate_map]
  apply (cancel_mono ((extensionOfScalarsComplexComp.{0,0} f g).inv.app X)).mp
  erw [Category.assoc, Category.assoc, totalDerivedExtensionScalarsComp_comparison,
    Iso.inv_hom_id_app_assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
