module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Test

/-!
# Contraction data on a single category of strings

A choice of a lift of each base string and a functorial zigzag to it suffice in each degree.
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


/-- A contraction of each component to a lift of its base string. -/
structure Contraction (n : ℕ) where
  lift : ComposableArrows D n → Strings P n
  section_eq (d : ComposableArrows D n) : (lift d).seq ⋙ P = d
  links : Linked (𝟭 (Strings P n)) (base P n ⋙ Discrete.functor lift)

theorem Contraction.section_functor (a : Contraction P n) :
    Discrete.functor a.lift ⋙ base P n = 𝟭 (Discrete (ComposableArrows D n)) :=
  CategoryTheory.Functor.ext (fun d => congrArg Discrete.mk (a.section_eq d.as))
    (fun _ _ _ => Subsingleton.elim _ _)

theorem Contraction.weak (a : Contraction P n) :
    IsWeakHomotopyEquivalence (nerveMap (base P n)) := by
  apply nerve_weak (base P n) (Discrete.functor a.lift) a.links.symm
  rw [Contraction.section_functor P a]
  exact Linked.refl _

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
