module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Contractions

/-!
# Descent with independently contractible string choices

There is no compatibility condition between the chosen contractions for different string lengths.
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


theorem projection_weak (h : ∀ k : ℕ, Nonempty (Contraction P k)) (k : ℕ) :
    IsWeakHomotopyEquivalence ((projection P).app (op ⦋k⦌)) :=
  Contraction.weak P (h k).some

theorem descend {Q : SSet.{u}} [Quasicategory Q] (h : ∀ k : ℕ, Nonempty (Contraction P k))
    (a : rows P ⟶ space Q) : ∃ g : nerve D ⟶ Q,
    Equivalent Q (read Q (marks P) a) (nerveMap P ≫ g) :=
  descend_functor Q (projection P) (nerveMap P) (marks P) (discreteMarks D)
    (projects P) (projection_weak P h) a

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
