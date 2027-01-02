module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_UnitTransport

/-!
# The unit of completion on sites

Paper: Complete I.3.5.3.1, p. 102. The canonical map to derived completion is natural under the indicated change of sites.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {M N P D : Type 2} [Category.{1} M] [Category.{1} N]
  [Category.{1} P] [Category.{1} D] [Abelian M] [Abelian N] [Abelian P] [Abelian D]

local notation "cc" => ComplexShape.up ℤ
local notation "z" X:max => inDegreeZero X
local notation "mc" F:max => CategoryTheory.Functor.mapCochainComplexPlus F
local notation "s" X:max => CochainComplex.singleFunctor X 0
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F cc 0
local notation "Δ₀" A:max => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
local notation "t" A:max => (ℕᵒᵖ ⥤ A)

attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance] towerLimitAdditive

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K]
  (p : ℕ)

local notation "Dpush" => derivedPush J K A u

theorem completion_factor_model (X : Sheaf J (ModuleCat.{1} A)) :
    haveI := completeTowerInjectives J A
    completionUnit J A p X ≫ eqToHom (completeDerived_eq J A p X) = unitModel p X := by
  haveI := completeTowerInjectives J A
  exact completionUnit_factor J A p X

theorem completion_unit_push
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf K (ModuleCat.{1} A)}
    (a : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj Y) :
    haveI := completeTowerInjectives J A
    haveI := completeTowerInjectives K A
    singlePush (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K) (X := X) (Y := Y) a ≫
        (Dpush).map (completionUnit K A p Y ≫ eqToHom (completeDerived_eq K A p Y)) =
      (completionUnit J A p X ≫ eqToHom (completeDerived_eq J A p X)) ≫
        koszulCompletionPush J K A u p a := by
  haveI := completeTowerInjectives J A
  haveI := completeTowerInjectives K A
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  rw [completion_factor_model, completion_factor_model, koszulCompletionPush_eq]
  exact unit_push _ _ adj a p

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
