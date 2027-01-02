module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Family
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Full

/-!
# Matching objects for functor cores

The matching fibration is restriction from the entire simplex to its boundary.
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

variable [Quasicategory Q]

/-- The actual matching object, consisting of functors on the boundary and their equivalences. -/
@[expose] def matching (n : ℕ) : Matching (space Q) n where
  obj := Maps((∂Δ[n+1] : SSet),Q)
  proj := res Q ∂Δ[n+1].ι
  face j := res Q (boundary.ι j)
  comm j := (res_comp Q (boundary.ι j) ∂Δ[n+1].ι).symm
  kan := by infer_instance
  fib := res_fibration Q _
  lift v h := fill Q v h
  ext a b := boundary_swap_ext Q a b

theorem space_fibrant : Fibrant (space Q) where
  start := by
    change KanComplex Maps(Δ[0],Q)
    infer_instance
  next n := ⟨matching Q n⟩

end Masullo.Complete.EInfinity.OperatorDescent
