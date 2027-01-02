module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Section

/-!
# The intermediate double resolution

Resolve each source again and compose the augmentations. This construction varies functorially on the entire category of lift strings.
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

/-- The intermediate resolution used in the contracting zigzag. -/
@[expose] def middleObj (h : Weak P W) (x : Strings (projection G W) n) :
    Strings (projection G W) n :=
  pack G W (r.map.app (before P x) ≫ (compare P h x).map) (r.good (before P x))
    (fun i => h.comp (r.weak (before P x) i) (x.seq.obj i).weak)

theorem middle_comm (h : Weak P W) {x y : Strings (projection G W) n} (f : x ⟶ y)
    (i : Fin (n+1)) :
    (r.diagram.map (beforeMap P h f)).app i ≫
      (r.map.app (before P y)).app i ≫ (y.seq.obj i).arrow =
      ((r.map.app (before P x)).app i ≫ (x.seq.obj i).arrow) ≫ (f.map.app i).right := by
  have hr : (r.diagram.map (beforeMap P h f)).app i ≫ (r.map.app (before P y)).app i =
      (r.map.app (before P x)).app i ≫ (f.map.app i).left :=
    NatTrans.congr_app (r.map.naturality (beforeMap P h f)) i
  erw [← Category.assoc,hr,Category.assoc,(f.map.app i).comm,Category.assoc]
  rfl

/-- The map of the intermediate resolutions induced by a vertical transformation. -/
@[expose] def middleMap (h : Weak P W) {x y : Strings (projection G W) n} (f : x ⟶ y) :
    middleObj P r h x ⟶ middleObj P r h y :=
  ⟨{ app := fun i => ⟨(r.diagram.map (beforeMap P h f)).app i,(f.map.app i).right,
        middle_comm P r h f i⟩
     naturality := fun _ _ k => Choice.Hom.ext
       ((r.diagram.map (beforeMap P h f)).naturality k) ((afterMap P f).map.naturality k) },
    fun i => f.over i⟩

/-- Resolve the sources of strings of choices. -/
@[expose] def middle (h : Weak P W) :
    Strings (projection G W) n ⥤ Strings (projection G W) n where
  obj := middleObj P r h
  map := middleMap P r h
  map_id x := hom_ext G W (fun i => NatTrans.congr_app
    ((congrArg r.diagram.map (before_id P h x)).trans (r.diagram.map_id _)) i) (fun _ => rfl)
  map_comp f g := hom_ext G W (fun i => NatTrans.congr_app
    ((congrArg r.diagram.map (before_comp P h f g)).trans (r.diagram.map_comp _ _)) i)
    (fun _ => rfl)

end Series

end Masullo.Complete.EInfinity.OperatorDescent
