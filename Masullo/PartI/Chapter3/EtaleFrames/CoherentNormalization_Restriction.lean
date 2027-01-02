module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization

/-!
# Restriction with its cone specified

Paper: Complete II.3.8.2.1, p. 208. To compare two induced maps at a
parameter we need the restriction formula on the entire cone.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory TauCeti Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard uliftCategory

variable {S S' : Type 1} [Category.{0} S] [Category.{0} S'] {R : CommRingCat.{0}}
  {F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R} (T : TotalFamily F)

/-- The construction of `TotalFamily.restrict`, with its cone visible to consumers. -/
@[expose] def restrict (H : S' ⥤ S) : TotalFamily (H ⋙ F) := by
  have := (TotalLoc.derivedAlgebras R).property
  have e (s : S') : (T.cone ≫ (MonoidalClosed.pre (nerveMap H)).app _) ≫
      evalAt (nerveEquiv.symm s) (TotalLoc.derivedAlgebras R).obj =
        T.cone ≫ evalAt (nerveEquiv.symm (H.obj s)) _ :=
    (Category.assoc _ _ _).trans (congrArg (T.cone ≫ ·) ((pre_eval (nerveMap H) _).trans
      (congrArg (fun x : (nerve S) _⦋0⦌ ↦ evalAt x _) (nerveMap_app_nerveEquiv_symm H s))))
  exact {
    cone := T.cone ≫ (MonoidalClosed.pre (nerveMap H)).app _
    over := by
      rw [← Category.assoc, T.over, families_pre]
      rfl
    isLimit := isLimitCone_of_evalAt fun s ↦ by
      rw [e]
      exact T.isLimit_at _
    isLimit_at := fun s ↦ by
      rw [e]
      exact T.isLimit_at _
    underlying_at := fun s ↦ by
      rw [e]
      exact T.underlying_at _ }

/-- Restriction of the parameters restricts the functor of limits. -/
theorem restrict_functor (H : S' ⥤ S) : (restrict T H).functor = nerveMap H ≫ T.functor := by
  refine (Equiv.eq_symm_apply _).1 ((apex_comp T.cone _).trans ?_)
  exact (congrArg _ (apexFunctor_symm T.cone).symm).trans (pre_app_app_ihomObj₀Equiv_symm _ _)

end Masullo.Complete.EInfinity.CoherentNormalization
