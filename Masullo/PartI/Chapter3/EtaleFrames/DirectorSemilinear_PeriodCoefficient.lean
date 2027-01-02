module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodComposition

/-!
# Transposition on one coefficient and on the whole complex
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "C" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "E" t:max => Functor.mapHomologicalComplex (ModuleCat.extendScalars t) (ComplexShape.up ℤ)
local notation "H" t:max =>
  Adjunction.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj t) (ComplexShape.up ℤ)

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S] (f : A →+* B) (g : B →+* S)

open ModuleCat
open scoped TensorProduct ChangeOfRings

/-- The transpose of the two-step coefficient map, evaluated at an
original element. This is a statement about the indicated tensor unit. -/
theorem coefficient {X : ModuleCat.{0} A} {Y : ModuleCat.{0} B} {Z : ModuleCat.{0} S}
    (w : (extendScalars f).obj X ⟶ Y) (t : (extendScalars g).obj Y ⟶ Z) (x : X) :
    (extendRestrictScalarsAdj (g.comp f)).homEquiv X Z
      ((extendScalarsComp f g).hom.app X ≫ (extendScalars g).map w ≫ t) x =
    (extendRestrictScalarsAdj g).homEquiv Y Z t
      ((extendRestrictScalarsAdj f).homEquiv X Y w x) := by
  exact congrArg (fun z => t ((extendScalars g).map w z))
    (extendScalarsComp_hom_app_one_tmul f g X x)

theorem degree {X : C A} {Y : C B} (w : (E f).obj X ⟶ Y) (i : ℤ) :
    ((H f).homEquiv X Y w).f i =
      (extendRestrictScalarsAdj f).homEquiv _ _ (w.f i) := rfl

theorem reassociate_apply {X : C A} {Y : C B} {Z : C S}
    (w : (E f).obj X ⟶ Y) (t : (E g).obj Y ⟶ Z) (i : ℤ) (x : X.X i) :
    (((H (g.comp f)).homEquiv X Z
      ((reassociate f g).hom.app X ≫ (E g).map w ≫ t)).f i) x =
      (((H g).homEquiv Y Z t).f i) ((((H f).homEquiv X Y w).f i) x) :=
  coefficient f g (w.f i) (t.f i) x

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
