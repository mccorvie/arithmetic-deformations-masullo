module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Base

/-!
# Restriction of strings and of their vertical maps

Precomposition preserves the vertical condition and commutes with passage to the base.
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

/-- Restrict a string along a monotone map of ordinals. -/
@[expose] def reindex (a : Fin (n+1) ⥤ Fin (m+1)) : Strings P m ⥤ Strings P n where
  obj x := ⟨a ⋙ x.seq⟩
  map f := ⟨CategoryTheory.Functor.whiskerLeft a f.map,fun j => f.over (a.obj j)⟩
  map_id x := Hom.ext (NatTrans.ext (by rfl))
  map_comp f g := Hom.ext (NatTrans.ext (by rfl))

theorem reindex_base (a : Fin (n+1) ⥤ Fin (m+1)) :
    reindex P a ⋙ base P n = base P m ⋙ reindexBase D a := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intros
  exact Subsingleton.elim _ _
end Strings

end Masullo.Complete.EInfinity.OperatorDescent
