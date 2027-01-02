module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Subcomplex
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Partial latching subcomplexes

Filter the horizontal degeneracies by their ordered indices and retain the old row throughout.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite SimplicialObject

variable {X Y : SimplicialObject SSet.{u}} (i : X ⟶ Y)

/-- The old simplices and the first k horizontal degeneracies. -/
@[expose] def stage : ∀ n : ℕ, ℕ → (Y _⦋n⦌).Subcomplex
  | 0, _ => Subcomplex.range (i.app (op ⦋0⦌))
  | n+1, k => Subcomplex.range (i.app (op ⦋n+1⦌)) ⊔
      ⨆ (j : Fin (n+1)) (_ : j.val < k), Subcomplex.range (Y.σ j)

theorem stage_mem (n k : ℕ) (a : SimplexCategoryᵒᵖ) (x : (Y _⦋n+1⦌).obj a) :
    x ∈ (stage i (n+1) k).obj a ↔
    (∃ y, (i.app (op ⦋n+1⦌)).app a y = x) ∨
      ∃ j : Fin (n+1), j.val < k ∧ ∃ z, (Y.σ j).app a z = x := by
  change (∃ y, (i.app (op ⦋n+1⦌)).app a y = x) ∨
    x ∈ (⨆ (j : Fin (n+1)) (_ : j.val < k), Subcomplex.range (Y.σ j)).obj a ↔ _
  simp only [Subfunctor.iSup_obj,Set.mem_iUnion,exists_prop]
  rfl

theorem stage_zero (n : ℕ) : stage i n 0 = Subcomplex.range (i.app (op ⦋n⦌)) := by
  cases n with
  | zero => rfl
  | succ n =>
    ext a x
    rw [stage_mem]
    exact or_iff_left (by rintro ⟨j,h,_⟩; omega)

theorem stage_step (n : ℕ) (k : Fin (n+1)) : stage i (n+1) (k.val+1) =
    stage i (n+1) k.val ⊔ Subcomplex.range (Y.σ k) := by
  ext a x
  change _ ↔ _ ∈ (stage i (n+1) k.val).obj a ∨ ∃ y, (Y.σ k).app a y = x
  rw [stage_mem,stage_mem]
  constructor
  · rintro (h|⟨j,h,z,hz⟩)
    · exact .inl (.inl h)
    · by_cases e : j = k
      · subst j
        exact .inr ⟨z,hz⟩
      · exact .inl (.inr ⟨j,by omega,z,hz⟩)
  · rintro ((h|⟨j,h,z,hz⟩)|⟨z,hz⟩)
    · exact .inl h
    · exact .inr ⟨j,by omega,z,hz⟩
    · exact .inr ⟨k,by omega,z,hz⟩

theorem sigma_mono {n : ℕ} (k : Fin (n+1)) : Mono (Y.σ k) :=
  mono_of_mono_fac (Y.δ_comp_σ_succ (i := k))

end Masullo.Complete.EInfinity.OperatorDescent
