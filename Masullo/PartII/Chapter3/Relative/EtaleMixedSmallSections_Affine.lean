module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Resolution
public import StacksFrontier.AlgebraicGeometry.DeRham.KatzOdaCechClasses
public import StacksFrontier.AlgebraicGeometry.DeRham.DeRhamCohomologyDirectImage
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-!
# Acyclicity of the terms of the relative de Rham complex on affine opens
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.DeRhamCohomologyDirectImage AlgebraicGeometry.DeRhamKatzOdaCech
open Stacks.SheafOfModules.Tensor (ringSheaf)

universe u
attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance 2000] abelianSheaf enoughSheaf

variable {X S : Scheme.{u}} (q : X ⟶ S)

/-- The acyclicity needed for a resolution on one open. Only its affineness
and the affine diagonal for the usual Čech vanishing theorem are needed. -/
theorem open_acyclic [IsAffineHom (pullback.diagonal (terminal.from X))]
    (W : X.Opens) (h : IsAffineOpen W) (n : ℤ) :
    (SheafOfModules.evaluation.{u} (ringSheaf (baseSheaf q)) (op W)).rightAcyclic
      ((deRhamCochainComplexPlus q).obj.X n) := by
  refine (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr ?_
  intro m hm
  have e := acyclic_deRhamPlus q (fun _ : PUnit.{u+1} ↦ W) (fun _ ↦ h) n 0
    (fun _ ↦ PUnit.unit) m hm
  rw [iInf_const] at e
  exact e

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
