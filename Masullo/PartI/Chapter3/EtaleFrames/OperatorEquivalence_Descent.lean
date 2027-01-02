module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Invertible

/-!
# Extracting the descended functor and its equivalence

The functor is obtained on the specified simplicial set. The comparison is a natural equivalence before passage to homotopy categories.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

variable (Q : SSet.{u}) {K L M T : SSet.{u}}

local notation "Maps(" K "," Q ")" => (SSet.core (Functor.obj (ihom K) Q) : SSet)

variable {S D : SSet.{u}} {X Y : SimplicialObject SSet.{u}}

/-- A map with vertically weakly equivalent rows allows descent of a functor
carried by the source simplicial space. -/
theorem descend_functor [Quasicategory Q] (p : X ⟶ Y) (r : S ⟶ D)
    (m : Marks S X) (n : Marks D Y) (hp : Projects p r m n)
    (hw : ∀ k : ℕ, IsWeakHomotopyEquivalence (p.app (op ⦋k⦌)))
    (a : X ⟶ space Q) : ∃ g : D ⟶ Q, Equivalent Q (read Q m a) (r ≫ g) := by
  obtain ⟨b,⟨h⟩⟩ := descend_space p Q hw a
  refine ⟨read Q n b,?_⟩
  rw [← read_projects Q p r m n hp]
  exact read_equiv Q m h

end Masullo.Complete.EInfinity.OperatorDescent
