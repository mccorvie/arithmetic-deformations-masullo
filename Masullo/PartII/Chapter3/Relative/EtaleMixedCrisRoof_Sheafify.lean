module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Topology
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Coefficient universe and resolutions on the crystalline basis
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}

section

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)

private theorem forget_preserves_cover_colimits (A : DividedPowerRing.{u}) (X : C) :
    PreservesColimitsOfShape ((J).Cover X)ᵒᵖ (forget (ModuleCat.{u+1} A)) := by
  let D := ModuleCat.{u+1} A
  let U := ((J).Cover X)ᵒᵖ
  let forgetModule : D ⥤ AddCommGrpCat.{u+1} := forget₂ _ _
  have : PreservesColimitsOfShape U forgetModule :=
    ModuleCat.forget₂PreservesColimitsOfShape.{u+1, u, u+1, u+1} A U
  have h : PreservesFilteredColimitsOfSize.{u+1, u+1} (forget AddCommGrpCat.{u+1}) :=
    AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
  have : PreservesColimitsOfShape U (forget AddCommGrpCat.{u+1}) :=
    h.preserves_filtered_colimits U
  exact Limits.comp_preservesColimitsOfShape forgetModule (forget AddCommGrpCat.{u+1})

/-- Sheafification for modules in the universe of the affine crystalline site. -/
theorem module_sheafify (A : DividedPowerRing.{u}) : HasSheafify (J) (ModuleCat.{u+1} A) := by
  let D := ModuleCat.{u+1} A
  have : ∀ (P : (C)ᵒᵖ ⥤ D) (X : C) (U : J.Cover X),
      HasMultiequalizer (U.index P) := fun _ _ _ ↦ by infer_instance
  have : ∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D :=
    fun _ ↦ by infer_instance
  have : ∀ X : C, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D) :=
    forget_preserves_cover_colimits J A
  exact HasSheafify.mk' J D (plusPlusAdjunction J D)

end

instance instSiteSheafify : HasSheafify (topology g U) (ModuleCat.{u+1} A) :=
  module_sheafify _ _

/-- The sheaves in which the global structure module is resolved have enough injectives. -/
theorem enough (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) :
    EnoughInjectives (Sheaf (topology g U) (ModuleCat.{u+1} A)) := by
  have : AB5 (ModuleCat.{u+1} A) := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} (ModuleCat.{u+1} A) := {}
  have : IsGrothendieckAbelian.{u+1} (Sheaf (topology g U) (ModuleCat.{u+1} A)) := {}
  infer_instance

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
