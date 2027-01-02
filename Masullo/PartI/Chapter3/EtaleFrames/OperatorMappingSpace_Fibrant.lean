module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Matching

/-!
# Extension of a coherent simplicial family

For quasicategory targets the restriction maps are Kan fibrations on the cores of functor categories.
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

variable [Quasicategory Q] {X Y : SimplicialObject SSet.{u}}

/-- Every map to the simplicial space of functors extends along a rowwise
monic weak homotopy equivalence. -/
theorem extend_space (i : X ⟶ Y) (hi : Rowwise i) (f : X ⟶ space Q) :
    ∃ g : Y ⟶ space Q, i ≫ g = f :=
  ⟨extend i f hi (space_fibrant Q),extend_eq i f hi (space_fibrant Q)⟩

end Masullo.Complete.EInfinity.OperatorDescent
