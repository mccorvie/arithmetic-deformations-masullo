module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Horizontal

/-!
# Evaluation at a vertex

The restriction to a fixed position in the string is the nerve of the functor selecting that position.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings

variable {n m : ℕ}


/-- Select an entry of a string and the corresponding components of its vertical maps. -/
@[expose] def entry (i : Fin (n+1)) : Strings P n ⥤ C where
  obj x := x.seq.obj i
  map a := a.map.app i

theorem evaluate_entry (i : Fin (n+1)) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve (Strings P n))) ≫
      evaluate P n = nerveMap (entry P i) := by
  apply NatTrans.ext
  funext t
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro j k f
  change (a.obj j).seq.map (𝟙 i) ≫ (a.map f).map.app i =
    𝟙 _ ≫ (a.map f).map.app i ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
