module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Naturality

/-!
# Extending maps to a Reedy fibrant simplicial space

The construction needs only rowwise monic weak equivalences of simplicial spaces, without fibrancy of either source.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite SimplicialObject

variable {X Y : SimplicialObject SSet.{u}} (i : X ⟶ Y)

variable {Z : SimplicialObject SSet.{u}} (f : X ⟶ Z)

/-- A full simplicial map extending the given map in every row. -/
@[expose] def extend (hi : Rowwise i) (hz : Fibrant Z) : Y ⟶ Z where
  app t := row i f hi hz t.unop.len
  naturality s t g := by
    have h : natural i f hi hz g.unop := by rw [all_natural]; trivial
    exact h

theorem extend_eq (hi : Rowwise i) (hz : Fibrant Z) : i ≫ extend i f hi hz = f := by
  apply NatTrans.ext
  funext s
  exact (sequence i f hi hz (s.unop.len+1)).agrees s.unop.len (by omega)

end Masullo.Complete.EInfinity.OperatorDescent
