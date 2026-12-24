module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Entry

/-! # The empty summand and the nullary operation -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher BarrattEccles InjectionBar InjectionBar.Element External Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}

variable (A : ChainAlgebra R)
local notation "ord" n => FintypeCat.of (Fin n)
local notation "G₀" => constantFlag 0 ⦋0⦌
local notation "X" => replacement A
local notation "V" => Functor.obj (realization R) A

private def noInputs (w : Fin 1 → Perm (Fin 0)) :
    Flag.Layout (fun _ : Fin 0 ↦ G₀) w G₀ where
  coord _ := Equiv.equivOfIsEmpty (Σ _ : Fin 0, Fin 0) (Fin 0)
  same _ i := Fin.elim0 i
  diff _ i := Fin.elim0 i
  comm _ i := Fin.elim0 i

private theorem aggregate_empty (w : Fin 1 → Perm (Fin 0)) :
    (noInputs w).aggregate (A := A) (fun i ↦ Fin.elim0 i) = ⟨0,A.unit⟩ := by
  let u : Fin 0 ↪ Fin 0 := ⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩
  let x : Coeff A (ord 0) := ⟨0,A.unit⟩
  change x.rename (J := ord 0) u = x
  rw [Subsingleton.elim u (Function.Embedding.refl (Fin 0))]
  exact Coeff.rename_id x

/-- The unit is in the summand indexed by the empty set. -/
theorem unit_empty :
    (realizationBEAlgebra A).one = (ι A G₀ ≫ includeZero X).f 0 A.unit := by
  let z := fun i : Fin 0 ↦ insert A G₀ (Fin.elim0 i)
  have h := run A (BEOperations.identityVertex R 0) Fin.elim0
  have he : (fun i : Fin 0 ↦ elem (K := V) (Fin.elim0 i)) =
      fun i ↦ (z i).map (includeZero X) := funext fun i ↦ Fin.elim0 i
  erw [nullary_run, he, evaluate_zero A (1 : Perm (Fin 0)) z,
    rowAction_layout A _ (noInputs _), aggregate_empty] at h
  exact eq_of_heq (Element.mk.inj h).2

end RealizationBE
end Masullo.Complete.EInfinity
