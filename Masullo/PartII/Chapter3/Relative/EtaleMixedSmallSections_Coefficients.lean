module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Model
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections
public import StacksFrontier.AlgebraicGeometry.DeRham.KatzOdaCechClasses

/-!
# The action of the base ring on sections of the inverse image sheaf
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2
open Stacks.DeRhamDirectImage Stacks.DeRhamSmooth AlgebraicGeometry.DeRhamCohomologyDirectImage
open Stacks.Cohomology.DerivedDirectImageComposition

universe u
attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso


open AlgebraicGeometry.DeRhamKatzOdaCech
open Stacks.SheafOfModules.Tensor (ringSheaf)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec A)

/-- The coefficient action factors through the inverse image of the base. -/
@[expose] def coeff : A →+* (ringSheaf (baseSheaf q)).obj.obj (op ⊤) :=
  (baseRingHom q).comp (Scheme.ΓSpecIso A).inv.hom

section

variable (M : SheafOfModules.{u} (ringSheaf (baseSheaf q)))

/-- The two actions agree on global sections. -/
theorem top_smul (a : A) (x : (onOpen (coeff q) ⊤).obj M) :
    (show (relativePushforward q ⋙ globalSectionsOver (𝟙 (Spec A))).obj M from a • x) =
      a • (show (relativePushforward q ⋙ globalSectionsOver (𝟙 (Spec A))).obj M from x) := by
  let R := ringSheaf (baseSheaf q)
  change (R.obj.map (isTerminalTop.op.to (op ⊤))).hom (coeff q a) •
    (show (SheafOfModules.evaluation R (op ⊤)).obj M from x) = _
  rw [Subsingleton.elim (isTerminalTop.op.to (op (⊤ : X.Opens))) (𝟙 _), R.obj.map_id]
  rfl

end

/-- Global sections with this coefficient action are the usual affine
global sections after relative pushforward. -/
@[expose] def sectionsIso : onOpen (coeff q) ⊤ ≅
    relativePushforward q ⋙ globalSectionsOver (𝟙 (Spec A)) :=
  NatIso.ofComponents (fun M ↦ LinearEquiv.toModuleIso
    (show (onOpen (coeff q) ⊤).obj M ≃ₗ[A]
      (relativePushforward q ⋙ globalSectionsOver (𝟙 (Spec A))).obj M from
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ top_smul q M a x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })) (fun _ ↦ rfl)

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
