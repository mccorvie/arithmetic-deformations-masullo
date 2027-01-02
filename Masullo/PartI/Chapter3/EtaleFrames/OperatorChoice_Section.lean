module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Pack

/-!
# The selected lift of a base string

The chosen string is the universal replacement evaluated on the base. Its projection recovers the given string strictly.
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

/-- The lift obtained by resolving the projected diagram itself. -/
@[expose] def selected (d : ComposableArrows C n) : Strings (projection G W) n :=
  pack G W (r.map.app ⟨d⟩) (r.good ⟨d⟩) (r.weak ⟨d⟩)

theorem selected_proj (d : ComposableArrows C n) :
    (selected P r d).seq ⋙ projection G W = d := rfl

theorem selected_map {d d' : ComposableArrows C n} (f : Discrete.mk d ⟶ Discrete.mk d')
    (a : (⟨d⟩ : Strings P n) ⟶ ⟨d'⟩) (e : d = d') (h : a.map = eqToHom e)
    (i : Fin (n+1)) :
    ((((Discrete.functor (selected P r)).map f).map.app i).left =
      (r.diagram.map a).app i) ∧
    (((Discrete.functor (selected P r)).map f).map.app i).right = a.map.app i := by
  subst d'
  have ha : a = 𝟙 _ := Strings.Hom.ext h
  rw [ha,show f = 𝟙 (Discrete.mk d) from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  exact ⟨rfl,rfl⟩

theorem selected_components {x y : Strings (projection G W) n} (f : x ⟶ y)
    (i : Fin (n+1)) :
    let t := (Strings.base (projection G W) n ⋙ Discrete.functor (selected P r)).map f
    (t.map.app i).left = (r.diagram.map (afterMap P f)).app i ∧
      (t.map.app i).right = (f.map.app i).right :=
  selected_map P r ((Strings.base (projection G W) n).map f) (afterMap P f)
    (Strings.seq_eq _ f) (after_eq P f) i

end Series

end Masullo.Complete.EInfinity.OperatorDescent
