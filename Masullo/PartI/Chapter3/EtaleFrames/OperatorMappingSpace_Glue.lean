module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Slices
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Faces

/-!
# Gluing matching faces after transposition

Convert the matching relations to the boundary multicoequalizer relations.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

variable (Q : SSet.{u}) {K L M T : SSet.{u}}

local notation "Maps(" K "," Q ")" => (SSet.core (Functor.obj (ihom K) Q) : SSet)

theorem swap_faces {n : ℕ} (v : Fin (n+2) → (T ⟶ (space Q) _⦋n⦌))
    (h : Faces (Z := space Q) n v) :
    boundary.IsCompatible (fun j => swap Q (K := Δ[n]) (v j)) := by
  cases n with
  | zero => exact (boundary.isCompatible_zero_iff_true _).mpr trivial
  | succ m =>
    rw [boundary.isCompatible_iff]
    intro j k hjk
    let a := j.castPred (Fin.ne_last_of_lt hjk)
    let b := k.pred (Fin.ne_zero_of_lt hjk)
    have le : a ≤ b := by
      change a.val ≤ b.val
      have h₀ : 0 < k.val := by omega
      change j.val ≤ k.val-1
      omega
    have e := h a b le
    have ej : a.castSucc = j := rfl
    have ek : b.succ = k := Fin.ext (show k.val-1+1 = k.val by omega)
    rw [ej,ek] at e
    change v j ≫ res Q (stdSimplex.δ b) = v k ≫ res Q (stdSimplex.δ a) at e
    have e' := congrArg (swap Q (K := Δ[m]) (T := T)) e
    erw [swap_res,swap_res] at e'
    exact e'

theorem raw_faces {n : ℕ} (v : Fin (n+2) → (T ⟶ (space Q) _⦋n⦌))
    (h : Faces (Z := space Q) n v) :
    ∃ g : T ⟶ (ihom (∂Δ[n+1] : SSet)).obj Q, ∀ j : Fin (n+2),
      g ≫ (pre (boundary.ι j)).app Q = v j ≫ ((ihom Δ[n]).obj Q).core.ι := by
  obtain ⟨a,ha⟩ := (swap_faces Q v h).exists_desc
  refine ⟨(ihomSwapEquiv _ T Q).symm a,fun j => ?_⟩
  apply (ihomSwapEquiv Δ[n] T Q).injective
  rw [ihomSwapEquiv_comp_pre_app,Equiv.apply_symm_apply]
  exact ha j

end Masullo.Complete.EInfinity.OperatorDescent
