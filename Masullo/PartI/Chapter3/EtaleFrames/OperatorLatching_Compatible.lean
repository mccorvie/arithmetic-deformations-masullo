module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Intersections

/-!
# Compatibility for any two degeneracies

The comparison also covers coincident degeneracies and the first positive dimension.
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

variable {Z : SimplicialObject SSet.{u}} (f : X ⟶ Z)

variable {n : ℕ}

theorem agree_lt (p : Partial i f (n+1)) (t : SimplexCategoryᵒᵖ)
    (j k : Fin (n+1)) (h : j < k)
    (y z : (Y _⦋n⦌).obj t) (he : (Y.σ j).app t y = (Y.σ k).app t z) :
    (p.row n (by omega) ≫ Z.σ j).app t y = (p.row n (by omega) ≫ Z.σ k).app t z := by
  cases n with
  | zero => omega
  | succ m =>
    let r : Fin (m+1) := ⟨j.val,by omega⟩
    let s : Fin (m+1) := ⟨k.val-1,by omega⟩
    have hrs : r ≤ s := show j.val ≤ k.val-1 by omega
    have ej : r.castSucc = j := rfl
    have ek : s.succ = k := Fin.ext (show k.val-1+1 = k.val by omega)
    rw [← ej,← ek] at he ⊢
    obtain ⟨x,rfl⟩ := (sigma_prev r s hrs t z).mp ⟨y,he⟩
    have hm := sigma_mono (Y := Y) r.castSucc
    have e : y = (Y.σ s).app t x :=
      map_inj _ t (he.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.σ_comp_σ hrs) t) x).symm)
    rw [e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (prev_eq i f p r s hrs) t) x

theorem agree_degen (p : Partial i f (n+1)) (t : SimplexCategoryᵒᵖ)
    (j k : Fin (n+1)) (y z : (Y _⦋n⦌).obj t) (he : (Y.σ j).app t y = (Y.σ k).app t z) :
    (p.row n (by omega) ≫ Z.σ j).app t y = (p.row n (by omega) ≫ Z.σ k).app t z := by
  rcases lt_trichotomy j k with h|rfl|h
  · exact agree_lt i f p t j k h y z he
  · have := sigma_mono (Y := Y) j
    rw [map_inj _ t he]
  · exact (agree_lt i f p t k j h z y he.symm).symm

end Masullo.Complete.EInfinity.OperatorDescent
