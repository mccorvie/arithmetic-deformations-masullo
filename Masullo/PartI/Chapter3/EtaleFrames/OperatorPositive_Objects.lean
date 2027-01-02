module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Extend

/-!
# Nonempty labels

Each non-basepoint position is labelled by a finite nonempty set of indices.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent


/-- The tuple has nonempty indexing sets. -/
@[expose] def positive : ObjectProperty (CategoryOfOperators.{1} Label) :=
  fun X => ∀ i, Nonempty (X.obj i).val

/-- The arity of a positive tuple. -/
@[expose] def arity : positive.FullSubcategory ⥤ FinPointed.{1} :=
  positive.ι ⋙ toFinPointed Label

/-- One index at every position. -/
@[expose] def singles (m : FinPointed.{1}) : positive.FullSubcategory :=
  ⟨⟨m,fun _ => Label.one⟩,fun _ => ⟨(0 : Fin 1)⟩⟩

/-- A target over a prescribed pointed map, including one fresh index in each output. -/
@[expose] def target (X : positive.FullSubcategory) {n : FinPointed.{1}}
    (u : arity.obj X ⟶ n) : positive.FullSubcategory :=
  ⟨⟨n, fun j => Label.sum (listTensor X.obj.obj (u.fiber j)) Label.one⟩,
    fun j => ⟨Sum.inr (0 : Fin 1)⟩⟩

/-- Include each input in the ordered sum at its output. -/
@[expose] def step (X : positive.FullSubcategory) {n : FinPointed.{1}}
    (u : arity.obj X ⟶ n) : X ⟶ target X u :=
  ObjectProperty.homMk ⟨u,fun j => Label.left (listTensor X.obj.obj (u.fiber j)) Label.one⟩

end Masullo.Complete.EInfinity.OperatorLabels
