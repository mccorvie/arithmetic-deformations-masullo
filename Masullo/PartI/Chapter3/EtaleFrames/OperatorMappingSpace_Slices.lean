module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Restriction

/-!
# Transposing a family of functors

After interchanging the two variables, restriction is ordinary precomposition.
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

/-- The map in the other order, forgetting the condition on vertical edges. -/
@[expose] def swap (v : T ⟶ Maps(K,Q)) : K ⟶ (ihom T).obj Q :=
  ihomSwapEquiv K T Q (v ≫ ((ihom K).obj Q).core.ι)

theorem swap_injective : Function.Injective (swap Q (K := K) (T := T)) := by
  intro v w e
  exact (cancel_mono ((ihom K).obj Q).core.ι).mp
    ((ihomSwapEquiv K T Q).injective e)

theorem swap_res (v : T ⟶ Maps(L,Q)) (f : K ⟶ L) :
    swap Q (v ≫ res Q f) = f ≫ swap Q v := by
  rw [swap,Category.assoc,res,core.map_ι,← Category.assoc,ihomSwapEquiv_comp_pre_app]
  rfl

theorem face_eq {n : ℕ} (j : Fin (n+2)) :
    (space Q).δ j = res Q (stdSimplex.δ j) := rfl

theorem boundary_swap_ext {n : ℕ} (a b : T ⟶ Maps((∂Δ[n+1] : SSet),Q))
    (e : ∀ j : Fin (n+2), a ≫ res Q (boundary.ι j) = b ≫ res Q (boundary.ι j)) :
    a = b := by
  apply swap_injective Q
  apply boundary.hom_ext
  intro j
  rw [← swap_res,← swap_res,e]

end Masullo.Complete.EInfinity.OperatorDescent
