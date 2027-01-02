module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Complex

/-!
# Derived scalar extension through a K-flat resolution
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory HomologicalComplex DerivedCategory CAlgEndpoint
attribute [local instance] modAdditive HasDerivedCategory.standard
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

local notation "Fl" => flatReplacement R ⋙ ObjectProperty.ι (flatCochains R)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "Ext" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1)) (ComplexShape.up ℤ)

/-- The derived functor sends the resolution to the original input. -/
@[expose] def derivedAugmentation :
    (Fl) ⋙ Q ⋙ (derived φ).functor ≅ Q ⋙ (derived φ).functor :=
  let a := Functor.whiskerRight (flatAugmentation R) (Q ⋙ (derived φ).functor)
  have _ha (x : Ch R) : IsIso (a.app x) := by
    have := flatAugmentation_quasiIso R x
    exact ((derived φ).functor).map_isIso (Q.map ((flatAugmentation R).app x))
  have := NatIso.isIso_of_isIso_app a
  asIso a

/-- The derived comparison is an isomorphism after the replacement. -/
@[expose] def resolvedComparison :
    (Fl) ⋙ Q ⋙ (derived φ).functor ≅ (Fl) ⋙ Ext ⋙ Q :=
  let b := Functor.whiskerLeft (Fl) (derived φ).comparison
  have _hb (x : Ch R) : IsIso (b.app x) :=
    (derived φ).comparison_isIso_of_kFlat _ ((flatReplacement R).obj x).property
  have hb := NatIso.isIso_of_isIso_app b
  @asIso _ _ _ _ b hb

/-- A single natural isomorphism on all complexes computed with the
original K-flat replacement. -/
@[expose] def flatComparison :
    Q ⋙ (derived φ).functor ≅ flatReplacement R ⋙ flat φ ⋙ (flatCochains S).ι ⋙ Q :=
  (derivedAugmentation φ).symm ≪≫ resolvedComparison φ

end Masullo.Complete.EInfinity.AlgebraScalar
