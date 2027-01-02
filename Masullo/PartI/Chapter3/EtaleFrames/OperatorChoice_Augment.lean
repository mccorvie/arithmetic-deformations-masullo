module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Final

/-!
# Augmentation of a string

The comparison of source and target is itself a vertical natural transformation in the original category.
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


/-- The vertical arrow between the two strings of a resolution. -/
@[expose] def compare (h : Weak P W) (x : Strings (projection G W) n) :
    before P x ⟶ after P x :=
  ⟨CategoryTheory.Functor.whiskerLeft x.seq (augment G W),
    fun j => h.vertical (x.seq.obj j).weak⟩

theorem compare_natural (h : Weak P W) {x y : Strings (projection G W) n}
    (f : x ⟶ y) :
    beforeMap P h f ≫ compare P h y = compare P h x ≫ afterMap P f :=
  Strings.Hom.ext (NatTrans.ext (funext fun j => (f.map.app j).comm))

theorem before_id (h : Weak P W) (x : Strings (projection G W) n) :
    beforeMap P h (𝟙 x) = 𝟙 (before P x) := Strings.Hom.ext (NatTrans.ext (by rfl))

theorem before_comp (h : Weak P W) {x y z : Strings (projection G W) n}
    (f : x ⟶ y) (g : y ⟶ z) :
    beforeMap P h (f ≫ g) = beforeMap P h f ≫ beforeMap P h g :=
  Strings.Hom.ext (NatTrans.ext (by rfl))

end Series

end Masullo.Complete.EInfinity.OperatorDescent
