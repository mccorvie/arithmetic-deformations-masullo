module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Contract

/-!
# A string contraction criterion

A lift from any source and a sum in each fibre compatible with maps suffice for coherent descent.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

/-- Any chosen lift of base strings contracts the corresponding fibres. -/
theorem contractions (r : Reach P) (s : Addition P) (n : ℕ) :
    Nonempty (Strings.Contraction P n) := by
  choose L hL using fun d : ComposableArrows D n => lift P r d
  refine ⟨L,hL,?_⟩
  exact link P s _ _ (fun x => (hL (x.seq ⋙ P)).symm)

end Masullo.Complete.EInfinity.OperatorDescent.Union
