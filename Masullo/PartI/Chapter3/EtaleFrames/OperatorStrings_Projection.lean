module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Rows

/-!
# Projection of strings

The map to the discrete vertical nerves is induced by the projection functor.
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


/-- Forget all the choices in a string, retaining its image. -/
@[expose] def projection : rows P ⟶ discreteRows D where
  app t := nerveMap (base P t.unop.len)
  naturality _ _ f := by
    exact congrArg nerveMap (reindex_base P (SimplexCategory.toCat.map f.unop).toFunctor)

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
