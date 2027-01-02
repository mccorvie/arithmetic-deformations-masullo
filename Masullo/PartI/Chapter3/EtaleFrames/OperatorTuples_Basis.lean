module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Unit

/-!
# Initial family for resolving tuples

The empty tuple stays fixed throughout the family. Only vertical naturality is needed for the initial maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory


theorem start_family {J : Type 1} [SmallCategory J] (A : J ⥤ CategoryOfOperators.{1} Ch)
    (hA : Series.Family (project R) A) :
    ∃ L : J ⥤ CategoryOfOperators.{1} Ch, Series.Family (project R) L ∧
      Series.Good (flat R) L ∧ Nonempty (L ⟶ A) := by
  refine ⟨(CategoryTheory.Functor.const J).obj (empty R),
    fun _ _ _ => overId_identity _ _,fun _ => flat_empty R,⟨?_⟩⟩
  exact { app := fun j => start R (A.obj j)
          naturality := fun _ _ f => (Category.id_comp _).trans
            (start_natural R (A.map f) (hA f)).symm }

end Masullo.Complete.EInfinity.OperatorTuples
