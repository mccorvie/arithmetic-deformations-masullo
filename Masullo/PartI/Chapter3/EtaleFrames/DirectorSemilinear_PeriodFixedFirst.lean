module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodMoveMark

/-!
# The marked first leg of scalar extension
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "C" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "D" T:max => DerivedCategory (ModuleCat T : Type 1)
local notation "R" t:max => ModuleCat.restrictScalars t
local notation "H" t:max =>
  Adjunction.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj t) (ComplexShape.up ℤ)

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)
local notation "U" t:max => Functor.mapHomologicalComplex (R t) (ComplexShape.up ℤ)

/-- Reading the first coefficient arrow in the derived category is
sufficient to determine it after the source marking and target inclusion. -/
theorem fixed_first {X : C A} {M : D A} {N Y : C B}
    (d : Q.obj X ⟶ M) (v : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj M ⟶ Q.obj N)
    (n : N ⟶ Y) (w : X ⟶ (U f).obj Y)
    (hv : d ≫ (totalDerivedExtensionScalars.{0,0,0} f).adjunction.homEquiv _ _ v ≫
        (R f).mapDerivedCategory.map (Q.map n) =
      Q.map w ≫ (R f).mapDerivedCategoryFactors.inv.app Y) :
    (totalDerivedExtensionScalars.{0,0,0} f).functor.map d ≫ v ≫ Q.map n =
      (totalDerivedExtensionScalars.{0,0,0} f).comparison.app X ≫ Q.map (((H f).homEquiv X Y).symm w) := by
  apply from_transpose
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  exact hv

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
