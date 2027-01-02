module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Sums

/-!
# Intersections of horizontal degeneracies

The last face recovers the original simplex and carries earlier degeneracies to the same earlier index.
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

theorem sigma_old {n : ℕ} (k : Fin (n+1)) (a : SimplexCategoryᵒᵖ) (x : (Y _⦋n⦌).obj a) :
    (∃ y, (i.app (op ⦋n+1⦌)).app a y = (Y.σ k).app a x) ↔
      ∃ z, (i.app (op ⦋n⦌)).app a z = x := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(X.δ k.succ).app a y,?_⟩
    have h : (X.δ k.succ ≫ i.app (op ⦋n⦌)).app a y =
        (Y.σ k ≫ Y.δ k.succ).app a x := by
      rw [δ_naturality]
      exact congrArg ((Y.δ k.succ).app a) hy
    rw [δ_comp_σ_succ] at h
    exact h
  · rintro ⟨z,rfl⟩
    exact ⟨(X.σ k).app a z,ConcreteCategory.congr_hom
      (NatTrans.congr_app (σ_naturality i k) a) z⟩

theorem sigma_prev {n : ℕ} (j k : Fin (n+1)) (h : j ≤ k)
    (a : SimplexCategoryᵒᵖ) (x : (Y _⦋n+1⦌).obj a) :
    (∃ y, (Y.σ j.castSucc).app a y = (Y.σ k.succ).app a x) ↔
      ∃ z, (Y.σ j).app a z = x := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(Y.δ k.succ).app a y,?_⟩
    have e : (Y.δ k.succ ≫ Y.σ j).app a y =
        (Y.σ k.succ ≫ Y.δ k.succ.succ).app a x := by
      rw [← Y.δ_comp_σ_of_gt (show j.castSucc < k.succ from Nat.lt_succ_of_le h)]
      exact congrArg ((Y.δ k.succ.succ).app a) hy
    rw [δ_comp_σ_succ] at e
    exact e
  · rintro ⟨z,rfl⟩
    exact ⟨(Y.σ k).app a z,ConcreteCategory.congr_hom
      (NatTrans.congr_app (Y.σ_comp_σ h) a) z⟩

end Masullo.Complete.EInfinity.OperatorDescent
