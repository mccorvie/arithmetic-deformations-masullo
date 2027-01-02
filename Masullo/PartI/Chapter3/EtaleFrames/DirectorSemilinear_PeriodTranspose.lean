module

public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
public import StacksFrontier.Homology.HomComplex.RHom.ChangeOfRingsTransposeLocalization

/-!
# Derived transposition on the indicated complex
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "C" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "E" t:max => Functor.mapHomologicalComplex (ModuleCat.extendScalars t) (ComplexShape.up ℤ)
local notation "R" t:max => ModuleCat.restrictScalars t
local notation "H" t:max =>
  Adjunction.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj t) (ComplexShape.up ℤ)

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)

/-- Compute the transpose using the derived comparison, without any
flatness hypothesis on the first scalar extension. -/
theorem transpose_comparison {X : C A} {Y : C B} (w : (E f).obj X ⟶ Y) :
    (totalDerivedExtensionScalars.{0,0,0} f).adjunction.homEquiv _ _
      ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app X ≫ Q.map w) =
      Q.map ((H f).homEquiv X Y w) ≫ (R f).mapDerivedCategoryFactors.inv.app Y := by
  let d := totalDerivedExtensionScalars.{0,0,0} f
  exact @derivedExtensionScalarsAdjunction_homEquiv_Q_map.{0,0,0} A B _ _ f _ _
    d.functor d.comparison d.isLeftDerived _ _ w

/-- The unique induced arrow in the derived category with a given transpose. -/
theorem from_transpose {X : C A} {Y : C B}
    (w : X ⟶ ((R f).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)
    {v : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj (Q.obj X) ⟶ Q.obj Y}
    (hv : (totalDerivedExtensionScalars.{0,0,0} f).adjunction.homEquiv _ _ v =
      Q.map w ≫ (R f).mapDerivedCategoryFactors.inv.app Y) :
    v = (totalDerivedExtensionScalars.{0,0,0} f).comparison.app X ≫ Q.map (((H f).homEquiv X Y).symm w) := by
  apply ((totalDerivedExtensionScalars.{0,0,0} f).adjunction.homEquiv _ _).injective
  rw [hv, transpose_comparison, Equiv.apply_symm_apply]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
