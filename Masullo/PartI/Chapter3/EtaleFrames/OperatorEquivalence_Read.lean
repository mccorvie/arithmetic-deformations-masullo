module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Pointwise

/-!
# Agreement on the marked vertices

A compatible projection of the marked vertices gives a commuting square of the extracted maps.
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

/-- Marks project to the specified simplex under the map of simplicial spaces. -/
@[expose] def Projects (p : X ⟶ Y) (r : S ⟶ D) (m : Marks S X) (n : Marks D Y) : Prop :=
  ∀ t (x : S.obj t), (p.app t).app _ (m.atSimplex t x) = n.atSimplex t (r.app t x)

theorem read_projects (p : X ⟶ Y) (r : S ⟶ D) (m : Marks S X) (n : Marks D Y)
    (hp : Projects p r m n) (b : Y ⟶ space Q) :
    read Q m (p ≫ b) = r ≫ read Q n b := by
  apply NatTrans.ext
  funext t
  ext x
  change readSimplex Q t ((b.app t).app _ ((p.app t).app _ (m.atSimplex t x))) =
    readSimplex Q t ((b.app t).app _ (n.atSimplex t (r.app t x)))
  rw [hp t x]

end Masullo.Complete.EInfinity.OperatorDescent
