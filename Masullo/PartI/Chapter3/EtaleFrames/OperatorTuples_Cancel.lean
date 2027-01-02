module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Comp

/-!
# Cancellation of a weak postcomposition

A weak map followed by a weak composite determines the remaining arity and the quasi-isomorphisms at every entry.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

theorem weak_cancel {X Y Z : CategoryOfOperators.{1} Ch} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : weak R g) (hfg : weak R (f ≫ g)) : weak R f := by
  cases hg with
  | @tuple m Y Z ψ hψ =>
    obtain ⟨k,X⟩ := X
    obtain ⟨e,he⟩ := over_weak R hfg
    change k = m at e
    subst k
    change f.base ≫ 𝟙 m = 𝟙 m at he
    rw [Category.comp_id] at he
    obtain ⟨φ,rfl⟩ := exists_ι_map_eq (C := Ch) (n := m) (Y := X) (Y' := Y) f he
    rw [← CategoryTheory.Functor.map_comp,weak_tuple] at hfg
    apply IsWeak.tuple
    intro i
    have := hψ i
    exact (quasiIso_iff_comp_right (φ i) (ψ i)).mp (hfg i)

theorem weak_laws : Series.Weak (project R) (weak R) where
  ident := weak_id R
  comp := weak_comp R
  cancel := weak_cancel R
  vertical := over_weak R

end Masullo.Complete.EInfinity.OperatorTuples
