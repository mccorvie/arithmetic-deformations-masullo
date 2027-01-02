module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Category

/-!
# The projected string is constant along vertical maps

Naturality supplies equality of functors on the base, including the transport along endpoint equalities.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings

variable {n m : ℕ}

theorem seq_eq {x y : Strings P n} (f : x ⟶ y) : x.seq ⋙ P = y.seq ⋙ P := by
  choose e he using f.over
  refine CategoryTheory.Functor.ext (fun j => e j) ?_
  intro i j g
  have h := congrArg P.map (f.map.naturality g)
  rw [P.map_comp,P.map_comp,he,he] at h
  simp only [CategoryTheory.Functor.comp_map]
  rw [← Category.assoc,← h,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

/-- A vertical transformation maps to an equality in the discrete set of strings. -/
@[expose] def base (n : ℕ) : Strings P n ⥤ Discrete (ComposableArrows D n) where
  obj x := ⟨x.seq ⋙ P⟩
  map f := eqToHom (congrArg Discrete.mk (seq_eq P f))

/-- The change of horizontal indices on the discrete base. -/
@[expose] def reindexBase (D : Type u) [SmallCategory D] (a : Fin (n+1) ⥤ Fin (m+1)) :
    Discrete (ComposableArrows D m) ⥤ Discrete (ComposableArrows D n) :=
  Discrete.functor fun x => ⟨a ⋙ x⟩
end Strings

end Masullo.Complete.EInfinity.OperatorDescent
