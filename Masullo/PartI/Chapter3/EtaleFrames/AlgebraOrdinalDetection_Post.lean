module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Ext

/-!
# The image of an ordinary cone

Paper: Complete I.3.5.5.1, pp. 107–108. The nerve of a cone commutes with the application
of a functor, on the entire simplicial join.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

variable {J : Type} [Category.{0} J]
  {A B : Type 1} [Category.{0} A] [Category.{0} B] (T : J ⥤ A) (c : Cone T)

local notation "N" => nerve (ULift J : Type 1)

theorem leg_value (z : (N) _⦋0⦌) :
    ((joinLeg z).map (RowLimit.strict T c)).edge =
      (nerve.edgeMk (c.π.app (nerveEquiv z).down)).edge := by
  let t := RowLimit.arrows T c z
  have hv : (⟨t.obj 0, t.obj 1, t.hom⟩ : Quiver.Total A) =
      ⟨c.pt, T.obj (nerveEquiv z).down, c.π.app (nerveEquiv z).down⟩ := by
    have e := RowLimit.arrows_map T c z 0
    rw [ComposableArrows.totalArrow_def] at e
    exact e
  exact (ComposableArrows.mk₁_hom t).symm.trans
    (congrArg (fun a : Quiver.Total A => ComposableArrows.mk₁ a.hom) hv)

theorem strict_post (F : A ⥤ B) :
    RowLimit.strict T c ≫ nerveMap F = RowLimit.strict (T ⋙ F) (F.mapCone c) := by
  apply ext_strict
  · rw [← Category.assoc, RowLimit.strict_left, RowLimit.strict_left]
    exact (SSet.const_comp (nerveEquiv.symm c.pt) (nerveMap F)).trans
      (congrArg SSet.const (nerveMap_app_nerveEquiv_symm F c.pt))
  · rw [← Category.assoc, RowLimit.strict_right, RowLimit.strict_right]
    rfl
  · intro k
    change (nerveMap F).app _ (((joinLeg k).map (RowLimit.strict T c)).edge) = _
    rw [leg_value, leg_value, nerve.edgeMk_edge, nerveMap_app_mk₁, nerve.edgeMk_edge]
    rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
