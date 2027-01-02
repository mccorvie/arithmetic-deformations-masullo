module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Point

/-!
# Resolving squares with arbitrary endpoint presentations

Transport along the arity equalities to reduce a vertical square to a pair of maps of tuples over fixed arities.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {X X' X'' Y Y' Y'' : CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}

theorem exists_graph
    (a : X ⟶ Y) (b : X' ⟶ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : OverId (project R) f) (hg : OverId (project R) g) (h : a ≫ g = f ≫ b) : ∃ z, Graph R a b f g z := by
  obtain ⟨m,X⟩ := X
  obtain ⟨m',X'⟩ := X'
  obtain ⟨n,Y⟩ := Y
  obtain ⟨n',Y'⟩ := Y'
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  change m = m' at p
  change n = n' at q
  subst m' n'
  obtain ⟨φ,rfl⟩ := exists_ι_map_eq (C := Ch) (n := m) (Y := X) (Y' := X') f hp
  obtain ⟨ψ,rfl⟩ := exists_ι_map_eq (C := Ch) (n := n) (Y := Y) (Y' := Y') g hq
  obtain ⟨u,a⟩ := a
  obtain ⟨v,b⟩ := b
  change m ⟶ n at u v
  obtain rfl := same_base R (X := X) (X' := X') (Y := Y) (Y' := Y')
    (u := u) (v := v) a b φ ψ h
  exact ⟨_,Graph.mk u a b φ ψ h⟩

end Masullo.Complete.EInfinity.OperatorTuples
