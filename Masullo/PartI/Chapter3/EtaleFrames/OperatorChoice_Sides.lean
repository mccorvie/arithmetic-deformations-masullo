module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Choices

/-!
# The two sides of a string of resolutions

The target changes by identity transformations. The source changes by weak transformations over the original base.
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


/-- String of the sources of a resolution. -/
@[expose] def before (x : Strings (projection G W) n) : Strings P n :=
  ⟨x.seq ⋙ source G W⟩

/-- String of the targets of a resolution. -/
@[expose] def after (x : Strings (projection G W) n) : Strings P n :=
  ⟨x.seq ⋙ projection G W⟩

/-- The source transformation retained by a map of resolutions. -/
@[expose] def beforeMap (h : Weak P W) {x y : Strings (projection G W) n}
    (f : x ⟶ y) : before P x ⟶ before P y :=
  ⟨CategoryTheory.Functor.whiskerRight f.map (source G W),
    fun j => h.vertical (weak_of_over P G W h _ (f.over j))⟩

/-- Target transformation over identities. -/
@[expose] def afterMap {x y : Strings (projection G W) n}
    (f : x ⟶ y) : after P x ⟶ after P y :=
  ⟨CategoryTheory.Functor.whiskerRight f.map (projection G W),fun j => by
    obtain ⟨e,he⟩ := f.over j
    refine ⟨congrArg P.obj e,?_⟩
    change P.map ((projection G W).map (f.map.app j)) = _
    rw [he,eqToHom_map]
    rfl⟩

end Series

end Masullo.Complete.EInfinity.OperatorDescent
