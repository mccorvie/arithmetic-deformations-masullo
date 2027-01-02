module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodFixedFirst

/-!
# Transposing through two different base changes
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
local notation "R" t:max => ModuleCat.restrictScalars t
local notation "H" t:max =>
  Adjunction.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj t) (ComplexShape.up ℤ)

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)
local notation "U" t:max => Functor.mapHomologicalComplex (R t) (ComplexShape.up ℤ)

variable {X : C A} {Y : C B} {Z : C S}

/-- Transpose after ordinary coefficient extension, still in the category
of cochain complexes. -/
@[expose] def compound (w : X ⟶ (U f).obj Y) (t : (E g).obj Y ⟶ Z) :
    X ⟶ (U (g.comp f)).obj Z :=
  (H (g.comp f)).homEquiv X Z ((reassociate f g).hom.app X ≫
    (E g).map (((H f).homEquiv X Y).symm w) ≫ t)

theorem compound_apply (w : X ⟶ (U f).obj Y) (t : (E g).obj Y ⟶ Z)
    (i : ℤ) (x : X.X i) :
    ((compound f g w t).f i) x = (((H g).homEquiv Y Z t).f i) ((w.f i) x) := by
  unfold compound
  rw [reassociate_apply, Equiv.apply_symm_apply]

/-- The chain transpose determines the derived mate of the composite
of the two actual comparison arrows. -/
theorem compound_mate {M : D A} {N : C B}
    (d : Q.obj X ⟶ M) (v : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj M ⟶ Q.obj N)
    (n : N ⟶ Y) (w : X ⟶ (U f).obj Y) (t : (E g).obj Y ⟶ Z)
    (hv : d ≫ (totalDerivedExtensionScalars.{0,0,0} f).adjunction.homEquiv _ _ v ≫
      (R f).mapDerivedCategory.map (Q.map n) =
      Q.map w ≫ (R f).mapDerivedCategoryFactors.inv.app Y) :
    (totalDerivedExtensionScalars.{0,0,0} (g.comp f)).adjunction.homEquiv _ _
      ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).functor.map d ≫
        (totalDerivedExtensionScalarsComp.{0,0} f g).inv.app M ≫
          (totalDerivedExtensionScalars.{0,0,0} g).functor.map v ≫
            (totalDerivedExtensionScalars.{0,0,0} g).comparison.app N ≫
            Q.map ((E g).map n ≫ t)) =
      Q.map (compound f g w t) ≫ (R (g.comp f)).mapDerivedCategoryFactors.inv.app Z := by
  rw [move_mark, fixed_first f d v n w hv, double_comparison, transpose_comparison]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
