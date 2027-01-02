module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Recursive

/-!
# Interchanging the family index and the horizontal index

The augmentation of a resolved string is natural after exchanging the two indices.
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

/-- Transpose a family of vertical maps. -/
@[expose] def transpose {A B : ComposableArrows (J ⥤ C) n} (a : A ⟶ B) :
    A.flip ⟶ B.flip where
  app j :=
    { app i := (a.app i).app j
      naturality _ _ f := NatTrans.congr_app (a.naturality f) j }
  naturality x y f :=
    NatTrans.ext (funext fun i => (a.app i).naturality f)

/-- The diagram of all strings of this length, varying vertically. -/
@[expose] def universal (n : ℕ) :
    ComposableArrows (Strings P n ⥤ C) n := (Strings.forget P n).flip

theorem universal_rows (n : ℕ) : Rows P (universal P n) :=
  fun i _ _ f => f.over i

end Series

end Masullo.Complete.EInfinity.OperatorDescent
