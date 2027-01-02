module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Descent

/-!
# Resolving diagrams over a fixed base

A relative factorization step need only be functorial in vertically varying data, including the transformations between the arrows being resolved.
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


/-- A family varying solely in the vertical direction of the projection. -/
@[expose] def Family (A : J ⥤ C) : Prop :=
  ∀ ⦃x y : J⦄ (f : x ⟶ y), OverId P (A.map f)

/-- All objects in the family have the required property. -/
@[expose] def Good (A : J ⥤ C) : Prop := ∀ j, G (A.obj j)

/-- The vertical family at each position may vary along ordinary horizontal arrows. -/
@[expose] def Rows (X : ComposableArrows (J ⥤ C) n) : Prop :=
  ∀ i, Family P (X.obj i)

/-- Input for resolving a string. A starting family and a relative factorization
in the family category suffice independently for each indexing category. -/
structure Steps : Prop where
  start {A : J ⥤ C} (hA : Family P A) :
    ∃ L : J ⥤ C, Family P L ∧ Good G L ∧ Nonempty (L ⟶ A)
  step {L A : J ⥤ C} (t : L ⟶ A) (hL : Family P L) (gL : Good G L) (hA : Family P A) :
    ∃ M : J ⥤ C, ∃ i : L ⟶ M, ∃ p : M ⟶ A,
      Family P M ∧ Good G M ∧ (∀ j, W (p.app j)) ∧ i ≫ p = t

end Series

end Masullo.Complete.EInfinity.OperatorDescent
