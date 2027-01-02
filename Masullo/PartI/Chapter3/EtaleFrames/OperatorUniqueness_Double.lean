module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Descent

/-!
# Double mapping cylinder in simplicial spaces

Paper: Complete I.3.5.3.1, pp. 102–103. Join two copies of the target along the vertical cylinder of the source. The two ends have a common retraction.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {X Y Z : SimplicialObject SSet.{u}} (p : X ⟶ Y)

/-- Simultaneous retraction of the vertical mapping cylinders. -/
@[expose] def retractCyl : cylinder p ⟶ Y where
  app m := collapse (p.app m)
  naturality m n f := by
    change cylinderMap p f ≫ collapse (p.app n) = collapse (p.app m) ≫ Y.map f
    apply pushout.hom_ext
    · rw [← Category.assoc, cylinderMap_inl, Category.assoc, collapse, pushout.inl_desc,
        collapse, pushout.inl_desc_assoc, Category.assoc, ← p.naturality,
        ← Category.assoc, whiskerRight_fst, Category.assoc]
    · rw [← Category.assoc, cylinderMap_inr, Category.assoc, final_collapse,
        ← Category.assoc, final_collapse, Category.comp_id, Category.id_comp]

theorem front_retractCyl : front p ≫ retractCyl p = p :=
  NatTrans.ext (funext fun m => initial_collapse (p.app m))

theorem back_retractCyl : back p ≫ retractCyl p = 𝟙 Y :=
  NatTrans.ext (funext fun m => final_collapse (p.app m))

/-- Fold the two ends together by projecting the interval onto the target. -/
@[expose] def foldCyl : pushout (front p) p ⟶ Y :=
  pushout.desc (retractCyl p) (𝟙 _) (by rw [front_retractCyl, Category.comp_id])

theorem left_foldCyl : pushout.inr (front p) p ≫ foldCyl p = 𝟙 Y := by
  rw [foldCyl, pushout.inr_desc]

theorem right_foldCyl : (back p ≫ pushout.inl (front p) p) ≫ foldCyl p = 𝟙 Y := by
  rw [Category.assoc, foldCyl, pushout.inl_desc, back_retractCyl]

end Masullo.Complete.EInfinity.OperatorDescent
