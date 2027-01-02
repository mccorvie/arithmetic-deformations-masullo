module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Edges

/-!
# Parameterwise restriction of a path

Paper: Complete I.3.5.3.1, pp. 102–103. Precompose a natural transformation with a varying family of simplicial diagrams. Holding the parameter fixed recovers the usual precomposition of the edge.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {K T Q S : SSet.{u}} (t : K ⊗ T ⟶ S) {F G : S ⟶ Q}

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

/-- Restrict an edge in a functor category using a family of diagrams. -/
@[expose] def restrictedPath (e : Edge point(F) point(G)) :
    T ⊗ Δ[1] ⟶ (ihom K).obj Q :=
  curry ((α_ K T Δ[1]).inv ≫ t ▷ Δ[1] ≫ (ihomEdgeEquiv F G e).h)

theorem restricted_zero (e : Edge point(F) point(G)) :
    ι₀ ≫ restrictedPath t e = curry (t ≫ F) := by
  rw [restrictedPath, ← curry_natural_left]
  conv_rhs => rw [← (ihomEdgeEquiv F G e).h₀]
  rfl

theorem restricted_one (e : Edge point(F) point(G)) :
    ι₁ ≫ restrictedPath t e = curry (t ≫ G) := by
  rw [restrictedPath, ← curry_natural_left]
  conv_rhs => rw [← (ihomEdgeEquiv F G e).h₁]
  rfl

theorem restricted_vertex (e : Edge point(F) point(G)) (x : T _⦋0⦌) :
    lift (SSet.const x) (𝟙 Δ[1]) ≫ restrictedPath t e = SSet.yonedaEquiv.symm e.edge ≫
      (pre (lift (𝟙 K) (SSet.const x) ≫ t)).app Q := by
  rw [restrictedPath, ← curry_natural_left, ihomEdgeEquiv_apply_h]
  conv_rhs =>
    lhs
    rw [← curry_uncurry (SSet.yonedaEquiv.symm e.edge)]
  rw [curry_pre_app]
  rfl

theorem path_horizontal {L U : SSet.{u}} (s : L ⊗ U ⟶ S) (i : L ⟶ K) (j : T ⟶ U)
    (h : L ◁ j ≫ s = i ▷ T ≫ t) (e : Edge point(F) point(G)) :
    j ▷ Δ[1] ≫ restrictedPath s e = restrictedPath t e ≫ (pre i).app Q := by
  rw [restrictedPath, restrictedPath, ← curry_natural_left, curry_pre_app]
  have w := congrArg (fun a => curry ((α_ L T Δ[1]).inv ≫ a ▷ Δ[1] ≫
    (ihomEdgeEquiv F G e).h)) h
  exact w

end Masullo.Complete.EInfinity.OperatorDescent
