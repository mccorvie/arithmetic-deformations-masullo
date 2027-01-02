module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodCoefficient

/-!
# The two-step comparison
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

/-- Localizing the two consecutive chain maps and then composing
agrees with localization after a single extension of coefficients. -/
theorem double_comparison {X : C A} {Y : C B} {Z : C S}
    (w : (E f).obj X ⟶ Y) (t : (E g).obj Y ⟶ Z) :
    (totalDerivedExtensionScalarsComp.{0,0} f g).inv.app (Q.obj X) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map
        ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app X ≫ Q.map w) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).comparison.app Y ≫ Q.map t =
    (totalDerivedExtensionScalars.{0,0,0} (g.comp f)).comparison.app X ≫
      Q.map ((reassociate f g).hom.app X ≫ (E g).map w ≫ t) := by
  let d := totalDerivedExtensionScalars.{0,0,0} g
  have hn : d.functor.map (Q.map w) ≫ d.comparison.app Y =
      d.comparison.app ((E f).obj X) ≫ Q.map ((E g).map w) :=
    d.comparison.naturality w
  erw [Functor.map_comp, Category.assoc, ← Category.assoc _ (d.comparison.app Y), hn,
    Category.assoc, Q.map_comp, Q.map_comp,
    ← Category.assoc _ _ (Q.map ((E g).map w) ≫ Q.map t),
    ← Category.assoc _ _ (Q.map ((E g).map w) ≫ Q.map t), composition_comparison,
    Category.assoc]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
