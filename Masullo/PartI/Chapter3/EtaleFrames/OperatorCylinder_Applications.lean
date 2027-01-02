module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCylinder_Space
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Fibrant

/-!
# Descent to the simplicial space of functors

A family descends along a rowwise weak homotopy equivalence up to a homotopy through pointwise equivalences.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory Opposite

variable {X Y : SimplicialObject SSet.{u}} (p : X ⟶ Y)

local notation "Cyl(" p ")" => pushout ι₁ p

variable (Q : SSet.{u}) [Quasicategory Q]

theorem descend_space (h : ∀ n : ℕ, IsWeakHomotopyEquivalence (p.app (op ⦋n⦌)))
    (a : X ⟶ space Q) :
    ∃ b : Y ⟶ space Q, Nonempty (Vertical a (p ≫ b)) :=
  descend p h (space_fibrant Q) a

end Masullo.Complete.EInfinity.OperatorDescent
