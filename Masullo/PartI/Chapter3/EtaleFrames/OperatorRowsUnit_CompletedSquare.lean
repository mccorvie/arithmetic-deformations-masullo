module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_Completion

/-!
# The completed Čech arrow under pullback

Paper: Complete I.3.5.3.1, pp. 102–103. For arbitrary representatives of the two completion units the square depends only on the given presheaf square.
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

variable (p : ℕ) (I : InjectiveModel (completeDerived J A p X))
    (I' : InjectiveModel (completeDerived J' A p Y))
    (b : Augments P T) (h : CechCovering J T P)
    (h' : CechCovering J' (T ⋙ u) (pushFamily u P))
    (i : (sing _).obj X ⟶ I.complex) (j : (sing _).obj Y ⟶ I'.complex)

theorem mapToSections_completed
    (e : c ≫ ρ.hom = v ≫ (res u).map c')
    (hi : inputMap I i = completionUnit J A p X)
    (hj : inputMap I' j = completionUnit J' A p Y) :
    mapToSections I b h ((sing _).map c ≫ presheafLift i) ≫
        sectionsAcross u T (completionAcross u ρ p) =
      Q.map (siteCochains u v P) ≫
        mapToSections I' (pushAugment u b) h' ((sing _).map c' ≫ presheafLift j) := by
  refine mapToSections_presheaf u c c' v ρ I I' _ b h h' i j e ?_
  rw [hi, hj]
  exact completionAcross_unit u ρ p

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
