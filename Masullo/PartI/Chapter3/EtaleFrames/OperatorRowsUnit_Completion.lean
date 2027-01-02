module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_Square

/-!
# Completed coefficient maps on a diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The derived direct image map compares the full towers defining completion. Its compatibility with the coefficient arrows is the unit square of Koszul completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens

attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck


open FormalLeg.PushComposition

variable {B : Type 1} [Category.{0} B]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology B}
  {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
  {L : DerivedCategory (Sheaf J' (ModuleCat.{1} A))}
  (u : C ⥤ B) [u.IsContinuous J J'] [RepresentablyFlat u]

local notation "ps" j:max => sheafToPresheaf j V
local notation "push" => Functor.sheafPushforwardContinuous u V J J'
local notation "res" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) (Functor.op t)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "fac" F:max => Functor.mapDerivedCategoryFactors F
local notation "der" F:max => Functor.mapDerivedCategory F
local notation "RF" F:max => totalRightDerived F


open DirectComparison.Refinement
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0

variable {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf J' (ModuleCat.{1} A)}
    {M : Cᵒᵖ ⥤ ModuleCat.{1} A} {N : Bᵒᵖ ⥤ ModuleCat.{1} A}
    (c : M ⟶ X.obj) (c' : N ⟶ Y.obj)
    (v : M ⟶ ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj u.op).obj N)
    (ρ : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J J').obj Y)

open FixedCech ConstantsArrow
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

/-- The change of site on the completed coefficient, with the original objects as endpoints. -/
@[expose] def completionAcross (p : ℕ) : completeDerived J A p X ⟶
    (derivedPush J J' A u).obj (completeDerived J' A p Y) := by
  have := completeTowerInjectives J A
  have := completeTowerInjectives J' A
  have := inverseImageLex J J' A u
  exact eqToHom (completeDerived_eq J A p X) ≫ koszulCompletionPush J J' A u p ρ ≫
    (derivedPush J J' A u).map (eqToHom (completeDerived_eq J' A p Y).symm)

theorem completionAcross_unit (p : ℕ) :
    completionUnit J A p X ≫ completionAcross u ρ p =
      singlePush push ρ ≫ (RF push).map (completionUnit J' A p Y) := by
  have := completeTowerInjectives J A
  have := completeTowerInjectives J' A
  have := inverseImageLex J J' A u
  have e := completion_unit_push J J' A u p ρ
  unfold completionAcross
  erw [← Category.assoc, ← Category.assoc, ← e, Category.assoc, ← (RF push).map_comp,
    Category.assoc (completionUnit J' A p Y), eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
