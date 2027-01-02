module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint_Operators
public import StacksFrontier.Homology.MapHomologicalComplexBraided
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import StacksFrontier.Homology.KFlat.ScalarBaseChange
import StacksFrontier.Homology.Tor.DerivedChangeOfRings

/-!
# Strong symmetric monoidal scalar extension of K-flat complexes

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
The tensorator uses the total tensor product, with the Koszul symmetry.
K-flatness is imposed on the input complexes for the derived functor.
The ring map can be an arbitrary quotient.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory HomologicalComplex
open Functor.LaxMonoidal Functor.Monoidal

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "F" => (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "E" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "c" => ComplexShape.up ℤ

attribute [local instance] CochainComplex.symmetricCategory

theorem modAdditive : (F).Additive :=
  (ModuleCat.extendRestrictScalarsAdj φ).left_adjoint_additive

attribute [local instance] modAdditive

scoped instance modBraided : (F).Braided where
  braided X Y := by
    have h : (F).map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ F Y X =
        Functor.OplaxMonoidal.δ F X Y ≫ (β_ ((F).obj X) ((F).obj Y)).hom :=
      ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).injective
        (ModuleCat.MonoidalCategory.tensor_ext (fun _ _ => rfl))
    rw [← cancel_mono (Functor.OplaxMonoidal.δ F Y X), Category.assoc, h,
      μ_δ_assoc, Category.assoc, μ_δ, Category.comp_id]

scoped instance complexBraided : (E).Braided where
  braided K L := Functor.mapHomologicalComplexTensorator_braiding F K L

local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)

/-- Apply degreewise extension to the K-flat model. -/
@[expose] def flat : Flat R ⥤ Flat S :=
  (flatCochains S).lift ((flatCochains R).ι ⋙ E) fun X =>
    CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{0,0,0} φ X.obj X.property

theorem flat_quasiIso {X Y : Flat R} (f : X ⟶ Y) (hf : QuasiIso f.hom) :
    QuasiIso ((flat φ).map f).hom :=
  CochainComplex.DerivedTensor.KFlatDerived.quasiIso_extendScalars_map_of_kFlat.{0,0,0}
    φ f.hom X.property Y.property

/-- The monoidal comparisons between flat complexes are those on all complexes. -/
instance flatMonoidal : (flat φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (εIso E)
      μIso := fun X Y => ObjectProperty.isoMk _ (μIso E X.obj Y.obj)
      μIso_hom_natural_left := fun f X => InducedCategory.hom_ext (μ_natural_left E f.hom X.obj)
      μIso_hom_natural_right := fun X f => InducedCategory.hom_ext (μ_natural_right E X.obj f.hom)
      associativity := fun X Y Z => InducedCategory.hom_ext
        (Functor.LaxMonoidal.associativity E X.obj Y.obj Z.obj)
      left_unitality := fun X => InducedCategory.hom_ext (left_unitality E X.obj)
      right_unitality := fun X => InducedCategory.hom_ext (right_unitality E X.obj) }

/-- Compatibility with the signed symmetry, including complexes in negative degrees. -/
instance flatBraided : (flat φ).Braided where
  braided X Y := InducedCategory.hom_ext (Functor.LaxBraided.braided («F» := E) X.obj Y.obj)

theorem flat_tensor (X Y : Flat R) :
    (μ (flat φ) X Y).hom =
      (Functor.mapHomologicalComplexTensorator F X.obj Y.obj).hom := rfl

theorem flat_unit :
    (ε (flat φ)).hom = (Functor.mapHomologicalComplexUnitIso («c» := c) F).hom := rfl

end Masullo.Complete.EInfinity.AlgebraScalar
