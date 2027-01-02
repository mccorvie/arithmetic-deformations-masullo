module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Vertices

/-!
# Extending components of a natural equivalence

Extract the component extension argument of DerivedCAlgCategoricalFibration without fixing a map on the target.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]


theorem extend_components [Quasicategory X] (F : K ⟶ X) (t : K _⦋0⦌ → X _⦋0⦌)
    (a : ∀ v, Edge (F.app _ v) (t v)) (ha : ∀ v, (a v).IsEquivalence) :
    ∃ z : ((ihom K).obj X) _⦋0⦌, ∃ d : Edge ((ihomObj₀Equiv _ _).symm F) z,
      d.IsEquivalence ∧ ∀ v, (d.map (evalAt v X)).edge = (a v).edge := by
  let b (v : K _⦋0⦌) : (isom X : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ _).symm (SSet.yonedaEquiv.symm (a v).edge), by
      rw [mem_isom_obj_zero_iff, Equiv.apply_symm_apply,
        show stdSimplex.edge 1 0 1 (Fin.zero_le _) = SSet.yonedaEquiv (𝟙 Δ[1]) from by
          ext i; fin_cases i <;> rfl, ← SSet.yonedaEquiv_comp, Category.id_comp,
        Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]
      exact ha v⟩
  let i := onVertices (K := K) (X := K) id
  have := isom.rlp_evalAt (C := X) 0 i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (onVertices b) i
      ((isom X).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X) F := by
    constructor
    rw [onVertices_comp, show i = onVertices id from rfl, onVertices_comp]
    apply congrArg onVertices
    funext v
    change (evalAt _ X).app _ ((ihomObj₀Equiv _ _).symm _) = F.app _ v
    rw [evalAt_app_ihomObj₀Equiv_symm, Edge.yonedaEquiv_symm_edge_app_zero]
  let H := (ihomSwapEquiv K Δ[1] X).symm (sq.lift ≫ (isom X).ι)
  have hH : H.app _ (stdSimplex.obj₀Equiv.symm 0) = (ihomObj₀Equiv K X).symm F := by
    apply (ihomObj₀Equiv K X).injective
    rw [← ihomSwapEquiv_evalAt, Equiv.apply_symm_apply, Category.assoc, sq.fac_right,
      Equiv.apply_symm_apply]
  let d : Edge ((ihomObj₀Equiv _ _).symm F) _ := Edge.mk (SSet.yonedaEquiv H) (by
    rw [← hH, ← (Edge.mk' (SSet.yonedaEquiv H)).yonedaEquiv_symm_edge_app_zero,
      Edge.mk'_edge, Equiv.symm_apply_apply]) rfl
  refine ⟨_, d, ?_, ?_⟩
  · apply (Edge.isEquivalence_mk'_edge_iff d).mp
    apply (range_ihomSwapEquiv_le_isom_iff H).mp
    rw [Equiv.apply_symm_apply]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  · intro v
    have hb : sq.lift.app _ v = b v := by
      have hh := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (.op ⦋0⦌)) v
      erw [NatTrans.comp_app_apply, onVertices_zero, onVertices_zero] at hh
      exact hh
    have hv : H ≫ evalAt v X = SSet.yonedaEquiv.symm (a v).edge := by
      rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply, NatTrans.comp_app_apply, hb]
      exact Equiv.apply_symm_apply _ _
    change (evalAt v X).app _ (SSet.yonedaEquiv H) = _
    rw [← SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply]

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
