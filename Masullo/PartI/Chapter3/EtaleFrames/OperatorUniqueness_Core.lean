module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Paths

/-!
# The entire path in the core

Paper: Complete I.3.5.3.1, pp. 102–103. Precomposition preserves the equivalence at every parameter. The two endpoint diagrams carry all parameter edges to equivalences, which suffices on the whole cylinder.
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

theorem restricted_core [Quasicategory Q] (e : Edge point(F) point(G)) (he : e.IsEquivalence)
    (h₀ : Subcomplex.range (curry (t ≫ F)) ≤ ((ihom K).obj Q).core)
    (h₁ : Subcomplex.range (curry (t ≫ G)) ≤ ((ihom K).obj Q).core) :
    Subcomplex.range (restrictedPath t e) ≤ ((ihom K).obj Q).core := by
  apply core_pair
  · intro a
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · change Subcomplex.range (ι₀ ≫ restrictedPath t e) ≤ _
      rw [restricted_zero]
      exact h₀
    · change Subcomplex.range (ι₁ ≫ restrictedPath t e) ≤ _
      rw [restricted_one]
      exact h₁
  · intro x
    rw [restricted_vertex, range_le_core_iff_isEquivalence_yonedaEquiv, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact (Edge.isEquivalence_mk'_edge_iff _).mpr
      (he.map ((pre (lift (𝟙 K) (SSet.const x) ≫ t)).app Q))

end Masullo.Complete.EInfinity.OperatorDescent
