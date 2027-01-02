module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTransport_Cancellation
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Vertical cancellation in families

Paper: Complete I.3.5.5.1, pp. 107–108. Use the tensor horn filler on a family of coCartesian lifts of one arrow.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x

variable {x y z : ((ihom K).obj X) _⦋0⦌}

lemma const_face (p : X ⟶ Y) (f : Edge x y) (e : Y _⦋1⦌)
    (he : ((ihom K).map p).app _ f.edge = (curry (snd K Y)).app _ e) :
    SSet.yonedaEquiv.symm (((ihom K).obj Y).σ 1 (((ihom K).obj Y).σ 1
      (((ihom K).map p).app _ f.edge))) =
      SSet.yonedaEquiv.symm (Y.σ 1 (Y.σ 1 e)) ≫ curry (snd K Y) := by
  rw [he, ← σ_naturality_apply, ← σ_naturality_apply, SSet.yonedaEquiv_symm_comp]

theorem family_lift_three (p : X ⟶ Y) [InnerFibration p] (f : Edge x y) (e : Y _⦋1⦌)
    (he : ((ihom K).map p).app _ f.edge = (curry (snd K Y)).app _ e)
    (hc : ∀ k : K _⦋0⦌, (f.map (evalAt k X)).IsCoCartesian p) :
    LiftThree ((ihom K).map p) f := by
  unfold LiftThree
  intro τ σ₀ hσ₀ hτ
  have h : uncurry σ₀ ≫ p =
      snd _ _ ≫ Λ[3, 0].ι ≫ SSet.yonedaEquiv.symm (Y.σ 1 (Y.σ 1 e)) := by
    dsimp only [τ] at hτ
    rw [const_face p f e he] at hτ
    rw [← uncurry_natural_right, hτ, ← Category.assoc, uncurry_natural_left,
      uncurry_curry, whiskerLeft_snd]
  obtain ⟨l, hl, hlp⟩ := exists_lift_tensor_horn_zero p _ (uncurry σ₀) h fun k ↦ by
    refine (hc k).of_edge_eq ?_
    rw [Edge.mk'_edge, Edge.map_edge, ← hσ₀, evalAt_eq, NatTrans.comp_app_apply]
    rw [uncurry_eq, NatTrans.comp_app_apply]
    apply congrArg (((ihom.ev K).app X).app _)
    exact Prod.ext (const_app_one (W := (ihom K).obj X) k (σ₀.app _
      (horn.edge 3 0 0 1 (Fin.zero_le _) (by simp)))) rfl
  refine ⟨curry l, ?_, ?_⟩
  · rw [← curry_natural_left, hl, curry_uncurry]
  · dsimp only [τ]
    rw [const_face p f e he, ← curry_natural_right, hlp, ← curry_natural_left,
      whiskerLeft_snd]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
