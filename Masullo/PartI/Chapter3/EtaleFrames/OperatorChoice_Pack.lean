module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Augment

/-!
# Packaging a resolved arrow of diagrams

A weak transformation from a good string supplies an actual string in the category of choices.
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

/-- Assemble a string of choices from an augmentation of a good string. -/
@[expose] def pack {A B : ComposableArrows C n} (a : A ⟶ B)
    (g : ∀ i, G (A.obj i)) (w : ∀ i, W (a.app i)) : Strings (projection G W) n :=
  ⟨{ obj := fun i => ⟨A.obj i,B.obj i,a.app i,g i,w i⟩
     map := fun f => ⟨A.map f,B.map f,a.naturality f⟩
     map_id := fun i => Choice.Hom.ext (A.map_id i) (B.map_id i)
     map_comp := fun f k => Choice.Hom.ext (A.map_comp f k) (B.map_comp f k) }⟩

theorem hom_ext {x y : Strings (projection G W) n} {f g : x ⟶ y}
    (l : ∀ i, (f.map.app i).left = (g.map.app i).left)
    (r : ∀ i, (f.map.app i).right = (g.map.app i).right) :
    f = g := Strings.Hom.ext (NatTrans.ext (funext fun i => Choice.Hom.ext (l i) (r i)))

end Series

end Masullo.Complete.EInfinity.OperatorDescent
