module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Currying

/-!
# The simplicial map to the functor cores

Package all horizontal degrees of the vertical restriction.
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


variable {Q : SSet.{u}} (F : nerve C ⟶ Q)

variable [Quasicategory Q]

/-- A relative functor as a map out of the simplicial space of strings. -/
@[expose] def relative (h : Inverts P F) : rows P ⟶ space Q where
  app m := value P F h m.unop.len
  naturality _ _ f := value_natural P F h f.unop

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
