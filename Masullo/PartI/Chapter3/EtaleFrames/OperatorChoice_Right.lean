module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Left

/-!
# Comparison with the selected lift

Apply the universal resolution to each augmentation. Its naturality produces the other leg of the zigzag.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open ComposableArrows

namespace Series

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D) (G : ObjectProperty C) (W : MorphismProperty C)

variable {J : Type u} [SmallCategory J] {n : ℕ}

variable {G W}

variable (r : Replacement P G W n)


/-- Resolve the augmentation of the original string. -/
@[expose] def toSelected (h : Weak P W) (x : Strings (projection G W) n) :
    middleObj P r h x ⟶ selected P r (x.seq ⋙ projection G W) :=
  ⟨{ app := fun i => ⟨(r.diagram.map (compare P h x)).app i,𝟙 _,
        (NatTrans.congr_app (r.map.naturality (compare P h x)) i).trans
          (Category.comp_id _).symm⟩
     naturality := fun _ _ k => Choice.Hom.ext
       ((r.diagram.map (compare P h x)).naturality k)
       ((Category.comp_id _).trans (Category.id_comp _).symm) },
    fun _ => ⟨rfl,rfl⟩⟩

/-- Natural comparison with the choice depending only on the base. -/
@[expose] def canonical (h : Weak P W) :
    middle P r h ⟶ Strings.base (projection G W) n ⋙ Discrete.functor (selected P r) where
  app := toSelected P r h
  naturality x y f := by
    apply hom_ext G W
    · intro i
      have hr : r.diagram.map (beforeMap P h f) ≫ r.diagram.map (compare P h y) =
          r.diagram.map (compare P h x) ≫ r.diagram.map (afterMap P f) := by
        rw [← CategoryTheory.Functor.map_comp,compare_natural,CategoryTheory.Functor.map_comp]
      exact (NatTrans.congr_app hr i).trans (congrArg
        (fun b => (r.diagram.map (compare P h x)).app i ≫ b)
        (selected_components P r f i).1.symm)
    · intro i
      exact (Category.comp_id (f.map.app i).right).trans
        ((selected_components P r f i).2.symm.trans (Category.id_comp _).symm)

end Series

end Masullo.Complete.EInfinity.OperatorDescent
