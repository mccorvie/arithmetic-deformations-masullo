module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Objects

/-!
# Successive positive lifts

The extra index keeps even the nullary outputs nonempty.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent


theorem reach : Union.Reach arity where
  start n := ⟨singles n,⟨𝟙 n⟩⟩
  step X n u := ⟨target X u,step X u,rfl,(Category.comp_id u).symm⟩

/-- A tuple with its positivity witnesses. -/
@[expose] def tuple {m : FinPointed.{1}} (X : Fin m.len → Label) (h : ∀ i, Nonempty (X i).val) :
    positive.FullSubcategory :=
  ⟨(ι Label m).obj X,h⟩

/-- The sum of the two indexing sets at each position. -/
@[expose] def paired {m : FinPointed.{1}} (X Y : Fin m.len → Label)
    (h : ∀ i, Nonempty (X i).val) : positive.FullSubcategory :=
  ⟨(ι Label m).obj (Label.pairs X Y), fun i => (h i).map (fun x => Sum.inl x)⟩

end Masullo.Complete.EInfinity.OperatorLabels
