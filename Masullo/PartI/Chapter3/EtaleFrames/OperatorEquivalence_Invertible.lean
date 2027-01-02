module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Natural

/-!
# The vertical homotopy gives a natural equivalence

The edge is in the functor quasicategory on the entire horizontal domain.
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

/-- Equivalence in the functor quasicategory. -/
@[expose] def Equivalent (f g : S ⟶ Q) : Prop :=
  ∃ e : Edge ((ihomObj₀Equiv S Q).symm f) ((ihomObj₀Equiv S Q).symm g), e.IsEquivalence

theorem family_equiv [Quasicategory Q] (u : S ⟶ (ihom Δ[1]).obj Q)
    (hu : Subcomplex.range u ≤ isom Q) :
    Equivalent Q (u ≫ evalAt v₀ Q) (u ≫ evalAt v₁ Q) := by
  let w : Δ[1] ⟶ (ihom S).obj Q := ihomSwapEquiv Δ[1] S Q u
  have hw : ihomSwapEquiv S Δ[1] Q w = u := by
    rw [← ihomSwapEquiv_symm]
    exact Equiv.symm_apply_apply _ _
  have hv (j : Fin 2) : w.app _ (stdSimplex.obj₀Equiv.symm j) =
      (ihomObj₀Equiv S Q).symm (u ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Q) := by
    rw [Equiv.eq_symm_apply,← ihomSwapEquiv_evalAt,hw]
  have hd (i j : Fin 2) (he : (Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 Δ[1])) =
      stdSimplex.obj₀Equiv.symm j) :
      ((ihom S).obj Q).δ i (SSet.yonedaEquiv w) =
        (ihomObj₀Equiv S Q).symm (u ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Q) := by
    rw [← hv j, ← he, ← Category.id_comp w, SSet.yonedaEquiv_comp, Category.id_comp]
    exact (NatTrans.naturality_apply w (SimplexCategory.δ i).op _).symm
  have hs := hd 1 0 (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  have ht := hd 0 1 (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  let e := Edge.mk (SSet.yonedaEquiv w) hs ht
  exact ⟨e,(Edge.isEquivalence_mk'_edge_iff e).mp
    ((range_ihomSwapEquiv_le_isom_iff w).mp (by rw [hw]; exact hu))⟩

theorem read_equiv [Quasicategory Q] (h : Vertical a b) : Equivalent Q (read Q m a) (read Q m b) := by
  rw [← eval_zero Q m h,← eval_one Q m h]
  exact family_equiv Q _ (edge_range Q m h)

end Masullo.Complete.EInfinity.OperatorDescent
