module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodDouble

/-!
# Moving the two source markings through extension of scalars
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "C" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "D" T:max => DerivedCategory (ModuleCat T : Type 1)
local notation "E" t:max => Functor.mapHomologicalComplex (ModuleCat.extendScalars t) (ComplexShape.up ℤ)

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)

/-- Move the source marking and the inclusion of normalized cochains
through the composition constraint without inverting either comparison. -/
theorem move_mark {X M : D A} {N Y : C B} {Z : C S}
    (d : X ⟶ M) (v : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj M ⟶ Q.obj N)
    (n : N ⟶ Y) (t : (E g).obj Y ⟶ Z) :
    (totalDerivedExtensionScalars.{0,0,0} (g.comp f)).functor.map d ≫
      (totalDerivedExtensionScalarsComp.{0,0} f g).inv.app M ≫
        (totalDerivedExtensionScalars.{0,0,0} g).functor.map v ≫
          (totalDerivedExtensionScalars.{0,0,0} g).comparison.app N ≫
          Q.map ((E g).map n ≫ t) =
    (totalDerivedExtensionScalarsComp.{0,0} f g).inv.app X ≫
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map
        ((totalDerivedExtensionScalars.{0,0,0} f).functor.map d ≫ v ≫ Q.map n) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).comparison.app Y ≫ Q.map t := by
  let b := totalDerivedExtensionScalars.{0,0,0} g
  have hn : b.functor.map (Q.map n) ≫ b.comparison.app Y =
      b.comparison.app N ≫ Q.map ((E g).map n) :=
    b.comparison.naturality n
  have hh := (totalDerivedExtensionScalarsComp.{0,0} f g).inv.naturality d
  dsimp only [Functor.comp_map] at hh
  erw [← Category.assoc, hh, Category.assoc, Q.map_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, ← Category.assoc _ (b.comparison.app Y), hn, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
