module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Evaluation

/-!
# Pointwise equivalence of the extracted maps

Every parameter edge is in the core of the appropriate functor quasicategory.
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

variable {S D : SSet.{u}} {X Y : SimplicialObject SSet.{u}}

variable (m : Marks S X) {a b : X ⟶ space Q}

local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)

theorem eval_zero (h : Vertical a b) : edgeFamily Q m h ≫ evalAt v₀ Q = read Q m a := by
  apply NatTrans.ext
  funext t
  ext x
  exact (edge_at Q m h t x v₀).trans (congrArg (readSimplex Q t) (path_zero Q m h t x))

theorem eval_one (h : Vertical a b) : edgeFamily Q m h ≫ evalAt v₁ Q = read Q m b := by
  apply NatTrans.ext
  funext t
  ext x
  exact (edge_at Q m h t x v₁).trans (congrArg (readSimplex Q t) (path_one Q m h t x))

theorem path_range [Quasicategory Q] (v : Δ[1] ⟶ Maps(K,Q)) :
    Subcomplex.range (swap Q v) ≤ isom Q := by
  rw [swap,range_ihomSwapEquiv_le_isom_iff,
    ← range_le_core_iff_isEquivalence_yonedaEquiv]
  rintro t _ ⟨y,rfl⟩
  exact (v.app _ y).property

theorem edge_range [Quasicategory Q] (h : Vertical a b) : Subcomplex.range (edgeFamily Q m h) ≤ isom Q := by
  rintro t _ ⟨x,rfl⟩
  let v := path Q m h t x
  have e : (swap Q v).app t (yonedaEquiv (𝟙 (stdSimplex.obj t.unop))) =
      yonedaEquiv (swap Q v) := by
    rw [← SSet.yonedaEquiv_comp,Category.id_comp]
  exact path_range Q v t ⟨_,e⟩

end Masullo.Complete.EInfinity.OperatorDescent
