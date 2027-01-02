module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Middle

/-!
# Forgetting the extra resolution

The natural augmentation gives one leg of the zigzag from the intermediate resolution to the original lift.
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

/-- Augment on the left and keep the target fixed. -/
@[expose] def toOriginal (h : Weak P W) (x : Strings (projection G W) n) :
    middleObj P r h x ⟶ x :=
  ⟨{ app := fun i => ⟨(r.map.app (before P x)).app i,𝟙 _,(Category.comp_id _).symm⟩
     naturality := fun _ _ k => Choice.Hom.ext
       ((r.map.app (before P x)).naturality k)
       ((Category.comp_id _).trans (Category.id_comp _).symm) },
    fun _ => ⟨rfl,rfl⟩⟩

/-- Natural comparison to the identity on all strings of choices. -/
@[expose] def original (h : Weak P W) :
    middle P r h ⟶ 𝟭 (Strings (projection G W) n) where
  app := toOriginal P r h
  naturality _ _ f := hom_ext G W
    (fun i => NatTrans.congr_app (r.map.naturality (beforeMap P h f)) i)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Series

end Masullo.Complete.EInfinity.OperatorDescent
