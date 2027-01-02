module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Restriction

/-!
# Nerves of the categories of strings

The horizontal simplicial operators are restriction on both families.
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


/-- The nerve of the category of strings in each horizontal degree. -/
@[expose] def rows : SimplicialObject SSet.{u} where
  obj m := nerve (Strings P m.unop.len)
  map f := nerveMap (reindex P (SimplexCategory.toCat.map f.unop).toFunctor)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The discrete vertical nerves for strings in the base category. -/
@[expose] def discreteRows (D : Type u) [SmallCategory D] : SimplicialObject SSet.{u} where
  obj m := nerve (Discrete (ComposableArrows D m.unop.len))
  map f := nerveMap (reindexBase D (SimplexCategory.toCat.map f.unop).toFunctor)
  map_id m := by
    have h : reindexBase D (SimplexCategory.toCat.map (𝟙 m).unop).toFunctor =
        𝟭 (Discrete (ComposableArrows D m.unop.len)) :=
      CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
    rw [h]
    rfl
  map_comp _ _ := rfl

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
