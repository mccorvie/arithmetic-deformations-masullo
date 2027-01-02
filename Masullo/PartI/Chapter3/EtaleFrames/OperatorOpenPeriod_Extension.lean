module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenPeriod_Top

/-!
# Adjoints on the sheaves of a chart

Paper: Complete I.3.5.3.1, pp. 102–103. The inverse image on modules has extension by zero on its left and a fully faithful direct image on its right.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {L : B ⥤ C} {U : C ⥤ B}

    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] [L.Full] [L.Faithful] [L.IsContinuous K J]
    [U.IsContinuous J K] [RepresentablyFlat U]

/-- Extension by zero on the left of inverse image. -/
def leftAdjoint (a : L ⊣ U) :
    L.sheafPullback (ModuleCat.{1} A) K J ⊣ U.sheafPullback (ModuleCat.{1} A) J K :=
  (L.sheafAdjunctionContinuous (ModuleCat.{1} A) K J).ofNatIsoRight
    ((a.sheafPushforwardContinuous (E := ModuleCat.{1} A) K J).leftAdjointUniq
      (U.sheafAdjunctionContinuous (ModuleCat.{1} A) J K))

/-- On the open the counit of pullback and direct image is invertible. -/
def pushFullyFaithful (a : L ⊣ U) :
    (U.sheafPushforwardContinuous (ModuleCat.{1} A) J K).FullyFaithful := by
  let b := a.sheafPushforwardContinuous (E := ModuleCat.{1} A) K J
  have : IsIso b.counit := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun F => ?_
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf K (ModuleCat.{1} A)) ?_ _
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun Y => ?_
    change IsIso ((𝟙 _ ≫ F.obj.map (a.unit.app Y.unop).op) ≫ 𝟙 _)
    infer_instance
  exact b.fullyFaithfulROfIsIsoCounit

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
