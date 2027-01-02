module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLevels
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Right
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive

/-!
# Singleton operations on positive levels

Projection operators act by a unitor followed by an actual injection of labels.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorRealization

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (A : ChainAlgebra R)

theorem collect_single {I : Type} (X : I → Label)
    (i : I) (h : Nonempty (X i).val) {Y : Label}
    (g : listTensor X [i] ⟶ Y) :
    QuasiIso (OperatorLax.collect (levels A) X [i] ≫ (levels A).map g) := by
  let v := (ρ_ (X i)).inv ≫ g
  have he : g = (ρ_ (X i)).hom ≫ v := (Iso.hom_inv_id_assoc _ _).symm
  have hv : QuasiIso ((levels A).map v) := A.positive (Label.emb v) h
  rw [he, Functor.map_comp, ← Category.assoc, OperatorLax.collect_single]
  infer_instance

theorem collect_fibre {I : Type} (X : I → Label)
    (h : ∀ i, Nonempty (X i).val) {Y : Label} (l : List I)
    (g : listTensor X l ⟶ Y) (hl : ∃ i, l = [i]) :
    QuasiIso (OperatorLax.collect (levels A) X l ≫ (levels A).map g) := by
  obtain ⟨i,rfl⟩ := hl
  exact collect_single A X i (h i) g

theorem send_inert {X Y : CategoryOfOperators.{1} Label} (f : X ⟶ Y)
    (h : positive X) (hf : FinPointed.inert f.base) (j : Fin Y.base.len) :
    QuasiIso ((OperatorLax.send (levels A) f).app j) :=
  collect_fibre A X.obj h _ (f.app j) (inert_fibre hf j)

end Masullo.Complete.EInfinity.OperatorRealization
