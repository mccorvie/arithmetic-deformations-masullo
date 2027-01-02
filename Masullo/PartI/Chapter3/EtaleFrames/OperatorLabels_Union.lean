module

public import Mathlib.Basic.Finite.Sum
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Objects

/-!
# Disjoint union of labels

The summands and the empty set are the ones on which the external multiplication and its unit are defined.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

namespace Label

/-- The label of the tensor unit. -/
@[expose] def zero : Label := ⟨FintypeCat.of (Fin 0)⟩

/-- A singleton indexing set. -/
@[expose] def one : Label := ⟨FintypeCat.of (Fin 1)⟩

/-- Concatenate two disjoint groups of indices. -/
@[expose] def sum (X Y : Label) : Label := ⟨FintypeCat.of (Sum X.val Y.val)⟩

/-- Sum two embeddings into separate summands. -/
@[expose] def add {X Y U V : Label} (f : X ⟶ U) (g : Y ⟶ V) :
    sum X Y ⟶ sum U V :=
  (emb f).sumMap (emb g)

/-- The injection of the first family of indices. -/
@[expose] def left (X Y : Label) : X ⟶ sum X Y :=
  Function.Embedding.inl

/-- The injection of the second family of indices. -/
@[expose] def right (X Y : Label) : Y ⟶ sum X Y :=
  Function.Embedding.inr

theorem add_left {X Y U V : Label} (f : X ⟶ U) (g : Y ⟶ V) :
    left X Y ≫ add f g = f ≫ left U V := rfl

theorem add_right {X Y U V : Label} (f : X ⟶ U) (g : Y ⟶ V) :
    right X Y ≫ add f g = g ≫ right U V := rfl

theorem joint {X Y Z : Label} (f g : sum X Y ⟶ Z) (l : left X Y ≫ f = left X Y ≫ g)
    (r : right X Y ≫ f = right X Y ≫ g) : f = g := by
  apply ext
  rintro (x | y)
  · exact congrArg (fun u => emb u x) l
  · exact congrArg (fun u => emb u y) r

end Label

end Masullo.Complete.EInfinity.OperatorLabels
