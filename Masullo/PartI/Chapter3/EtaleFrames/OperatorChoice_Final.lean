module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Sides

/-!
# The target transformation is an equality

The proof allows propositional equalities between base strings and between entries of a tuple.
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


theorem after_eq {x y : Strings (projection G W) n} (f : x ⟶ y) :
    (afterMap P f).map = eqToHom (Strings.seq_eq (projection G W) f) := by
  apply NatTrans.ext
  funext j
  obtain ⟨e,he⟩ := f.over j
  change (projection G W).map (f.map.app j) = _
  rw [he,eqToHom_app] <;> rfl

theorem discrete_identity {A : Type u} {E : Type u} [SmallCategory E]
    (U : A → E) {x y : A} (f : Discrete.mk x ⟶ Discrete.mk y) :
    (Discrete.functor U).map f = eqToHom (congrArg U (Discrete.eq_of_hom f)) := by
  obtain rfl : x = y := Discrete.eq_of_hom f
  rw [show f = 𝟙 (Discrete.mk x) from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id,eqToHom_refl]
  rfl

end Series

end Masullo.Complete.EInfinity.OperatorDescent
