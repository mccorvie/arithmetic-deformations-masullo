module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Right

/-!
# Contracting the category of choices of an operator string

The identity is linked to the selected lift by a zigzag of two natural transformations over the projected strings.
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


/-- The contraction supplied by double resolution. -/
@[expose] def contraction (h : Weak P W) : Strings.Contraction (projection G W) n where
  lift := selected P r
  section_eq := selected_proj P r
  links := (Linked.of_arrow (original P r h)).symm.trans (Linked.of_arrow (canonical P r h))

theorem contractions (h : Weak P W)
    (s : ∀ m : ℕ, Steps (J := Strings P m) P G W) (m : ℕ) :
    Nonempty (Strings.Contraction (projection G W) m) :=
  ⟨contraction P (replace P G W (s m)).some h⟩

end Series

end Masullo.Complete.EInfinity.OperatorDescent
