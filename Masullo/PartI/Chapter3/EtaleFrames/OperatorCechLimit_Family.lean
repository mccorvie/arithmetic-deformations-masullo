module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Diagram

/-!
# The apex diagram and its geometric limit property

Paper: Complete I.3.5.3.1, pp. 102–103. Taking the cone point gives an actual coherent functor on the parameter category. Forgetting to the singleton fibre preserves its pointwise limit property.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R

namespace Total

variable {A : S × J ⥤ ChainAlgebra R} (T : Total A)

/-- The functor of totalizations. -/
@[expose] def functor : nerve S ⟶ (D₀).obj :=
  ihomObj₀Equiv _ _ (apex T.cone)

theorem at_apex :
    (ihomObj₀Equiv _ _).symm T.functor = apex T.cone := Equiv.symm_apply_apply _ _

theorem functor_vertex (s : S) :
    apex (T.cone ≫ evalAt (nerveEquiv.symm s) (D₀).obj) =
      T.functor.app (.op ⦋0⦌) (nerveEquiv.symm s) := by
  rw [apex_comp, ← T.at_apex]
  exact evalAt_app_ihomObj₀Equiv_symm _ _

theorem entire : IsLimitCone T.cone := by
  have := (D₀).property
  exact isLimitCone_of_evalAt_vertex T.limits

theorem over_row (s : S) :
    join.inr _ _ ≫ T.cone ≫ evalAt (nerveEquiv.symm s) (D₀).obj = realize (row A s) := by
  rw [← Category.assoc, T.along]
  exact family_at A s

theorem over_modules (s : S) :
    IsLimitCone ((T.cone ≫ evalAt (nerveEquiv.symm s) (D₀).obj) ≫ TotalLoc.underlying R) :=
  underlying_limit (row A s) (T.over_row s) (T.limits _)

end Total

end Masullo.Complete.EInfinity.CechLimit
