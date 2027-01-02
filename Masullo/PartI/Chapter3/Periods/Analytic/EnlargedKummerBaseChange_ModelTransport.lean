module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SectionsUnit
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ModelSquare

/-!
# Change of smooth model

Paper: Complete I.3.5.3.1, p. 102. Change of smooth algebra commutes with the exact completion and transport used after the Čech augmentation.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback PullbackFinal
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance] towerLimitAdditive completeTowerInjectives

section Category

variable {C : Type*} [Category* C] {X Y U V Z W D E : C}
private theorem pasting {f : X ⟶ Y} {g : Z ⟶ W} {h : U ⟶ V} {k : D ⟶ E}
    {c : X ⟶ Z} {d : Y ⟶ W} {i : Z ⟶ D} {j : W ⟶ E}
    {x : X ⟶ U} {y : Y ⟶ V} {m : U ⟶ D} {n : V ⟶ E}
    (h₁ : f ≫ y = x ≫ h) (h₂ : m ≫ k = h ≫ n) (h₃ : g ≫ j = i ≫ k)
    (h₄ : c ≫ i = x ≫ m) (h₅ : d ≫ j = y ≫ n) (hj : IsIso j) :
    f ≫ d = c ≫ g := by
  apply (cancel_mono j).mp
  rw [Category.assoc, h₅, ← Category.assoc, h₁, Category.assoc, ← h₂, Category.assoc c, h₃,
    ← Category.assoc c, h₄, Category.assoc]

end Category

open ProEtale TauCeti GlobalComparison
open AnalyticSite Analytification AnalyticEtale
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Masullo.ADI.Scholze
open PullbackClosure

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c E'
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "hD" => rigid_analytic D
local notation "hD'" => rigid_analytic D'
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hX
local notation "K" => ProEtale.analyticTopology Y hY
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid D) hD
local notation "L'" => ProEtale.analyticTopology (ModelCover.rigid D') hD'
local notation "a" => affineGenericScalars c E
local notation "a'" => affineGenericScalars c E'
local notation "b" => Specialization.scalars D
local notation "b'" => Specialization.scalars D'
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "m'" => Iso.hom (smoothModelRigidIso c E')
local notation "n" => smoothFormalMap c f
local notation "r" => affineGenericMap c f
local notation "hn" => formalMap_scalars c D' D (smoothModelMap c f) (smoothModelMap_over c f)
local notation "u" => proChange r hX hY
local notation "v" => proChange n hD hD'

local notation "X₀" => analyticPeriodModule c a hX
local notation "Y₀" => analyticPeriodModule c a' hY
local notation "W" => CategoryTheory.Functor.sheafPushforwardContinuous u (ModuleCat R : Type 2) J K
local notation "w" => wittModuleChange c r hX hY a a' (affineGenericScalars_natural c f)

@[expose] def singleWittChange :
    (RΓ J R).obj ((DerivedCategory.singleFunctor _ 0).obj X₀) ⟶
      (RΓ K R).obj ((DerivedCategory.singleFunctor _ 0).obj Y₀) :=
  sectionsMap J K R u (singlePush W w)

theorem singleWittChange_completed :
    singleWittChange c f ≫ (RΓ K R).map (unitModel p.val Y₀) =
      (RΓ J R).map (unitModel p.val X₀) ≫
        completedWittMap c r hX hY a a' (affineGenericScalars_natural c f) :=
  sections_completion_unit J K R u p.val w

theorem completeToModel_change :
    singleWittChange c f ≫ completeToModel c E' =
      completeToModel c E ≫ modelPeriodChange c f := by
  have hj : IsIso ((RΓ L' R).map (eqToHom (formalPeriodComplex_completion c D'))) :=
    CategoryTheory.Functor.map_isIso _ _
  exact pasting (singleWittChange_completed c f) (smooth_completion_witt c f)
    (modelPeriodChange_completed c f) (completeToModel_completed_witt c E)
    (completeToModel_completed_witt c E') hj

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
