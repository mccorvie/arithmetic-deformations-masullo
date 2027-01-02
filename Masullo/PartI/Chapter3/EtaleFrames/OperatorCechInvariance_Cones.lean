module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Underlying

/-!
# Pointwise limits of the restricted cones

Paper: Complete I.3.5.3.1, pp. 102–103. The underlying cone still exhibits
the limit after restricting the parameters. A comparison of the bases thus
gives a comparison of the functors on those parameters.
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


open AlgebraTotalization DiscreteResolution
variable {C : Type 1} [Category.{0} C] (W : C ⥤ S)
variable (A : S × J ⥤ ChainAlgebra R)

theorem alike_at_apex {Y : SSet.{1}} [Quasicategory Y]
    {c d : join Δ[0] (nerve (ULift.{1} J)) ⟶ (ihom (nerve C)).obj Y}
    (hc : ∀ s : C, IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) Y))
    (hd : ∀ s : C, IsLimitCone (d ≫ evalAt (nerveEquiv.symm s) Y))
    (a : Alike (join.inr _ _ ≫ c) (join.inr _ _ ≫ d)) :
    Alike (apexFunctor c) (apexFunctor d) := by
  obtain ⟨e, he, hl, hce⟩ := transport_family hc a
  obtain ⟨z, hz, -⟩ := exists_apex_comparison he rfl (isLimitCone_of_evalAt hd)
  apply hce.trans
  exact alike_iff_exists.mpr ⟨z.ofEq (apexFunctor_symm e).symm (apexFunctor_symm d).symm,
    (Edge.isEquivalence_ofEq_iff _ _).mpr (hz (isLimitCone_of_evalAt hl))⟩

variable {A} (T : Total A)

/-- The underlying cone indexed by the smaller parameter category. -/
@[expose] def Total.forgetOver :=
  T.cone ≫ (pre (raiseNerve W)).app (D₀).obj ≫ (ihom (nerve C)).map (TotalLoc.underlying R)

theorem Total.forgetOver_limit (s : C) :
    IsLimitCone (T.forgetOver W ≫ evalAt (nerveEquiv.symm s) _) := by
  erw [forgetOver, Category.assoc, Category.assoc,
    CAlgEndpoint.evalAt_natural (K := nerve C) (nerveEquiv.symm s) (TotalLoc.underlying R),
    ← Category.assoc ((pre (raiseNerve W)).app (D₀).obj), SectionLimit.pre_eval]
  have he : (raiseNerve W).app (op ⦋0⦌) (nerveEquiv.symm s) = nerveEquiv.symm (W.obj s) :=
    ComposableArrows.ext₀ rfl
  rw [he, ← Category.assoc]
  exact T.over_modules _

end Masullo.Complete.EInfinity.CechLimit
