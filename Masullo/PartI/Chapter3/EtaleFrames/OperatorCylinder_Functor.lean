module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCylinder_Row
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Cancellation

/-!
# Horizontal naturality of the endpoints

The initial end gives a rowwise monic weak homotopy equivalence for every rowwise weak homotopy equivalence.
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

/-- The initial end in the mapping cylinder. -/
@[expose] def front : X ⟶ cylinder p where
  app m := ι₀ ≫ pushout.inl ι₁ (p.app m)
  naturality m n f := by
    change X.map f ≫ ι₀ ≫ pushout.inl ι₁ (p.app n) =
      (ι₀ ≫ pushout.inl ι₁ (p.app m)) ≫ cylinderMap p f
    rw [Category.assoc,cylinderMap_inl,ι₀_comp_assoc]

/-- The copy of the target at the final end. -/
@[expose] def back : Y ⟶ cylinder p where
  app m := pushout.inr ι₁ (p.app m)
  naturality _ _ f := (cylinderMap_inr p f).symm

theorem front_rowwise (h : ∀ n : ℕ, IsWeakHomotopyEquivalence (p.app (op ⦋n⦌))) :
    Rowwise (front p) where
  inject n := cylinder_mono (p.app _)
  weak n := by
    have := h n
    exact cylinder_weak (p.app (op ⦋n⦌))

theorem back_boundary (m : SimplexCategoryᵒᵖ) :
    ι₁ ≫ pushout.inl ι₁ (p.app m) = (p ≫ back p).app m := pushout.condition

end Masullo.Complete.EInfinity.OperatorDescent
