module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Partial

/-!
# Compatibility on successive degeneracy images

Pull back to the common double degeneracy and use the previous horizontal compatibility equation.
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

theorem map_inj {U V : SSet.{u}} (g : U ⟶ V) [Mono g] (t : SimplexCategoryᵒᵖ) :
    Function.Injective (g.app t) :=
  (mono_iff_injective _).mp (inferInstance : Mono (g.app t))

theorem agree_cross (hi : Rowwise i) (p : Partial i f (n+1))
    (t : SimplexCategoryᵒᵖ) (j : Fin (n+1))
    (x : (X _⦋n+1⦌).obj t) (y : (Y _⦋n⦌).obj t)
    (he : (i.app (op ⦋n+1⦌)).app t x = (Y.σ j).app t y) :
    (f.app (op ⦋n+1⦌)).app t x = (p.row n (by omega) ≫ Z.σ j).app t y := by
  have hm := hi.inject (n+1)
  obtain ⟨z,rfl⟩ := (sigma_old i j t y).mp ⟨x,he⟩
  have e : x = (X.σ j).app t z :=
    map_inj _ t (he.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (σ_naturality i j) t) z).symm)
  rw [e]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (degen_square i f p j) t) z

theorem prev_eq (p : Partial i f (n+2)) (j k : Fin (n+1)) (h : j ≤ k) :
    Y.σ k ≫ p.row (n+1) (by omega) ≫ Z.σ j.castSucc =
      Y.σ j ≫ p.row (n+1) (by omega) ≫ Z.σ k.succ := by
  rw [← Category.assoc,p.degen,Category.assoc,← Category.assoc (Y.σ j),p.degen,
    Category.assoc,σ_comp_σ _ h]

end Masullo.Complete.EInfinity.OperatorDescent
