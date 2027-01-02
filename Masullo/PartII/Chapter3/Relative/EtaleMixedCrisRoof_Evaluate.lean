module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Diagram
public import Mathlib.Algebra.Homology.Functor

/-!
# Resolution maps on an affine crystalline window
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
variable {J : Type u} [PartialOrder J]

attribute [local instance] ModuleCat.hasLimitsOfShape
local notation "upN" => ComplexShape.up ℕ

namespace Atlas

variable (D : Atlas g U J)

variable (I : InjectiveResolution (structureSheaf g U)) (j : J)

/-- Evaluate the single resolution on every window. -/
@[expose] def chartComplex : CochainComplex (J ⥤ (ModuleCat.{u+1} A)) ℕ :=
  (D.charts.mapHomologicalComplex upN).obj I.cocomplex

/-- The termwise comparison is natural in the sheaf. -/
theorem atIso_natural {P Q : Sheaf (topology g U) (ModuleCat.{u+1} A)} (a : P ⟶ Q) :
    (D.charts.map a).app j ≫ (D.atIso Q j).hom = (D.atIso P j).hom ≫
      limMap (Functor.whiskerLeft (D.atOpen j).embed.op a.hom) := by
  apply limit.hom_ext
  intro T
  rw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc (D.atIso P j).hom,
    atIso_π, atIso_π]
  exact D.evaluate_natural P a _

/-- Evaluation on an intersection computes its crystalline derived sections
by restricting the chosen resolution. -/
@[expose] def chartIso : ((D.chartComplex I).asFunctor.obj j) ≅
    derivedSections ((D.atOpen j).resolution I) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ D.atIso (I.cocomplex.X n) j)
    (fun p q _ ↦ (D.atIso_natural j (I.cocomplex.d p q)).symm)

/-- The limit of the diagram of injective values is the complex of global sections. -/
@[expose] def globalIso :
    (lim.mapHomologicalComplex upN).obj (D.chartComplex I) ≅
      ((sheafToPresheaf _ _ ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ D.sectionsIso.app (I.cocomplex.X n))
    (fun p q _ ↦ (D.sectionsIso.hom.naturality (I.cocomplex.d p q)).symm)

theorem chartComplex_injective (n : ℕ) : Injective ((D.chartComplex I).X n) :=
  D.charts.injective_obj_of_injective (I.injective n)

end Atlas

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
