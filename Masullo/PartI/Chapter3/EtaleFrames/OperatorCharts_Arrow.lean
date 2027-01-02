module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Contraction
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness

/-!
# A comparison as a family of arrows

Paper: Complete I.3.5.3.1, pp. 102–103. Pass from a comparison in a functor category to a family in the arrow category, retaining exact endpoint formulas.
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

variable {K Q : SSet.{u}} {F G : K ⟶ Q}

/-- The functor to arrows represented by one edge between two diagrams. -/
@[expose] def arrows (e : Edge point(F) point(G)) :
    K ⟶ (ihom Δ[1]).obj Q :=
  curry ((β_ Δ[1] K).hom ≫ (ihomEdgeEquiv F G e).h)

theorem arrows_source (e : Edge point(F) point(G)) :
    arrows e ≫ evalAt v₀ Q = F := by
  rw [arrows, curry_evalAt]
  exact (ihomEdgeEquiv F G e).h₀

theorem arrows_target (e : Edge point(F) point(G)) :
    arrows e ≫ evalAt v₁ Q = G := by
  rw [arrows, curry_evalAt]
  exact (ihomEdgeEquiv F G e).h₁

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
