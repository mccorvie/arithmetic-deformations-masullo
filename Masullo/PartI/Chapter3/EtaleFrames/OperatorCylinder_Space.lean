module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCylinder_Functor
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Full

/-!
# Descent with a coherent vertical homotopy

A vertical simplicial homotopy between maps of simplicial spaces preserves every horizontal operator.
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

variable {Z : SimplicialObject SSet.{u}}

/-- Homotopy in the vertical direction, natural in the horizontal variable. -/
structure Vertical (a b : X ⟶ Z) where
  app (m : SimplexCategoryᵒᵖ) : X.obj m ⊗ Δ[1] ⟶ Z.obj m
  atZero (m : SimplexCategoryᵒᵖ) : ι₀ ≫ app m = a.app m
  atOne (m : SimplexCategoryᵒᵖ) : ι₁ ≫ app m = b.app m
  natural {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    X.map f ▷ Δ[1] ≫ app n = app m ≫ Z.map f

/-- The entire mapping cylinder determines a coherent homotopy. -/
@[expose] def track (g : cylinder p ⟶ Z) : Vertical (front p ≫ g) (p ≫ back p ≫ g) where
  app m := pushout.inl ι₁ (p.app m) ≫ g.app m
  atZero m := (Category.assoc _ _ _).symm
  atOne m := by
    erw [← Category.assoc,pushout.condition,Category.assoc]
    rfl
  natural f := by
    erw [← Category.assoc,← cylinderMap_inl,Category.assoc,Category.assoc]
    exact congrArg (pushout.inl ι₁ _ ≫ ·) (g.naturality f)

theorem descend (h : ∀ n : ℕ, IsWeakHomotopyEquivalence (p.app (op ⦋n⦌)))
    (hz : Fibrant Z) (a : X ⟶ Z) :
    ∃ b : Y ⟶ Z, Nonempty (Vertical a (p ≫ b)) := by
  let g := extend (front p) a (front_rowwise p h) hz
  have hg : front p ≫ g = a := extend_eq _ _ _ _
  exact ⟨back p ≫ g,⟨hg ▸ track p g⟩⟩

end Masullo.Complete.EInfinity.OperatorDescent
