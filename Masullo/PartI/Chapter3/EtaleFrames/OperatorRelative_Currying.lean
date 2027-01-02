module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Inverts

/-!
# Currying into the functor cores

These maps are strictly natural for all simplicial operators on the horizontal strings.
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

/-- The vertical restriction to invertible transformations. -/
@[expose] def value (h : Inverts P F) (n : ℕ) :
    nerve (Strings P n) ⟶ ((ihom Δ[n]).obj Q).core.toSSet :=
  Subcomplex.lift _ (range_core P F h n)

theorem value_ι (h : Inverts P F) (n : ℕ) :
    value P F h n ≫ ((ihom Δ[n]).obj Q).core.ι = curry (evaluate P n ≫ F) :=
  Subcomplex.lift_ι _ _

theorem value_natural (h : Inverts P F) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (reindex P (SimplexCategory.toCat.map f).toFunctor) ≫ value P F h m =
      value P F h n ≫ res Q (stdSimplex.map f) := by
  apply (cancel_mono ((ihom Δ[m]).obj Q).core.ι).mp
  rw [Category.assoc,value_ι,Category.assoc,res,core.map_ι,← Category.assoc (value P F h n),
    value_ι,curry_horizontal]

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
