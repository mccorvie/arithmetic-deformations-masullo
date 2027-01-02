module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_ArrowDescent

/-!
# Reading the descended comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Turn the diagram of arrows back into a single coherent edge. Pullback comparison is in the quasicategory of entire arrows.
-/

universe u

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory SSet SSet.modelCategoryQuillen
open scoped Simplicial
open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace Strings

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)

variable {K Q : SSet.{u}} (t : K ⟶ (ihom Δ[1]).obj Q)

/-- Read off the coherent edge with its specified endpoints. -/
def edgeOfArrows :
    Edge point(t ≫ evalAt v₀ Q) point(t ≫ evalAt v₁ Q) :=
  (ihomEdgeEquiv _ _).symm
    (SSet.Homotopy.mk' ((β_ K Δ[1]).hom ≫ uncurry t) (by
      conv_rhs => rw [← curry_uncurry t, curry_evalAt]
      rfl) (by
      conv_rhs => rw [← curry_uncurry t, curry_evalAt]
      rfl))

theorem readArrows : arrows (edgeOfArrows t) = t := by
  rw [arrows, edgeOfArrows, Equiv.apply_symm_apply, SSet.Homotopy.mk'_h]
  change curry ((β_ Δ[1] K).hom ≫ (β_ K Δ[1]).hom ≫ uncurry t) = t
  rw [SymmetricCategory.symmetry_assoc, curry_uncurry]

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
variable [Quasicategory Q] {F G : nerve C ⟶ Q}

theorem descend_comparison (hc : ∀ n : ℕ, Nonempty (Contraction P n))
    (e : Edge point(F) point(G)) (hF : Inverts P F) (hG : Inverts P G) :
    ∃ (A B : nerve D ⟶ Q) (z : Edge point(A) point(B)),
      Equivalent _ (arrows e) (nerveMap P ≫ arrows z) := by
  obtain ⟨u, hu⟩ := descend_arrows P hc e hF hG
  refine ⟨_, _, edgeOfArrows u, ?_⟩
  rw [readArrows]
  exact hu

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
