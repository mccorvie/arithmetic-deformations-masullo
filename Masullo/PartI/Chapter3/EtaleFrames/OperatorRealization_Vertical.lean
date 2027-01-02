module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Singleton

/-!
# Vertical maps of tuples

A componentwise quasi-isomorphism over an identity is weak in the tuple category.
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

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

theorem vertical_weak {X Y : CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}
    (g : X ⟶ Y) (hg : OverId (project R) g) (h : ∀ j, QuasiIso (g.app j)) :
    weak R g := by
  rcases X with ⟨m,X⟩
  rcases Y with ⟨n,Y⟩
  rcases hg with ⟨e,he⟩
  change m = n at e
  subst n
  obtain ⟨f,rfl⟩ := exists_ι_map_eq (C := Ch) (n := m) (Y := X) (Y' := Y) g he
  apply IsWeak.tuple f
  intro j
  specialize h j
  rw [ι_map_app] at h
  exact (quasiIso_iff_comp_left _ _).mp ((quasiIso_iff_comp_left _ _).mp h)

theorem inert_equality {m n : FinPointed.{1}} (e : m = n) :
    FinPointed.inert (eqToHom e) := by
  subst n
  exact FinPointed.inert.id_mem m

theorem vertical_inert {X Y : positive.FullSubcategory} (f : X ⟶ Y)
    (h : OverId OperatorLabels.arity f) : FinPointed.inert f.hom.base := by
  obtain ⟨e,he⟩ := h
  change FinPointed.inert (OperatorLabels.arity.map f)
  rw [he]
  exact inert_equality e

end Masullo.Complete.EInfinity.OperatorRealization
