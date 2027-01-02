module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_FlatComparison

/-!
# Comparison of derived and cochain evaluation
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

private theorem compare_resolved {C : Type*} [Category* C]
    {a b c d : C} (e : a ≅ b) (i : a ≅ c) (f : c ⟶ d) (g : b ⟶ d)
    (h : e.hom ≫ g = i.hom ≫ f) : (e.symm ≪≫ i).hom ≫ f = g := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← h, Iso.inv_hom_id_assoc]

theorem flatComparison_map (x : Ch R) :
    (flatComparison φ).hom.app x ≫ Q.map ((Ext).map ((flatAugmentation R).app x)) =
      (derived φ).comparison.app x :=
  compare_resolved ((derivedAugmentation φ).app x) ((resolvedComparison φ).app x)
    (Q.map ((Ext).map ((flatAugmentation R).app x))) ((derived φ).comparison.app x)
    ((derived φ).comparison.naturality ((flatAugmentation R).app x))

/-- Thus even on a nonflat input the given cochain map computes the
specific derived arrow, via the derived-to-ordinary comparison. -/
theorem flatComparison_apply (x : Ch R) {y : Ch S} (f : (Ext).obj x ⟶ y) :
    (flatComparison φ).hom.app x ≫ Q.map ((Ext).map ((flatAugmentation R).app x) ≫ f) =
      (derived φ).comparison.app x ≫ Q.map f := by
  erw [Q.map_comp, ← Category.assoc, flatComparison_map]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
