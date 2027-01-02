module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SheafUnit
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittSource
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Periods

/-!
# Composition on sections after completion

Paper: Complete I.3.5.3.1, p. 102. Pass the comparison triangle for completion into the derived global sections functor.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback PullbackFinal
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance] towerLimitAdditive completeTowerInjectives

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (L : GrothendieckTopology T)
    (A : Type 1) [CommRing A] (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T)
    [u.IsContinuous J K] [v.IsContinuous K L] [w.IsContinuous J L]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w]

@[expose] def completedSectionsMap (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf K (ModuleCat.{1} A)}
    (a : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj Y) :
    (RΓ J A).obj (koszulCompletion p X) ⟶ (RΓ K A).obj (koszulCompletion p Y) :=
  sectionsMap J K A u (koszulCompletionPush J K A u p a)

theorem completedSectionsMap_comp (e : u ⋙ v ≅ w) (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    [PreservesFiniteLimits (v.sheafPullback (ModuleCat.{1} A) K L)]
    [PreservesFiniteLimits (w.sheafPullback (ModuleCat.{1} A) J L)]
    {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf K (ModuleCat.{1} A)}
    {Z : Sheaf L (ModuleCat.{1} A)}
    (a : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj Y)
    (b : Y ⟶ (v.sheafPushforwardContinuous (ModuleCat.{1} A) K L).obj Z)
    (c : X ⟶ (w.sheafPushforwardContinuous (ModuleCat.{1} A) J L).obj Z)
    (h : c ≫ (Functor.sheafPushforwardContinuousComp' e (ModuleCat.{1} A) J K L).inv.app Z =
      a ≫ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).map b) :
    completedSectionsMap J L A w p c =
      completedSectionsMap J K A u p a ≫ completedSectionsMap K L A v p b := by
  have he : koszulCompletionPush J L A w p c ≫
        (derivedPushTriangle J K L A u v w e).hom.app (koszulCompletion p Z) =
      koszulCompletionPush J K A u p a ≫
        (derivedPush J K A u).map (koszulCompletionPush K L A v p b) :=
    koszulCompletionPush_comp J K L A u v w e p a b c h
  unfold completedSectionsMap
  rw [← sectionsMap_comp J K L A u v w e, ← Category.assoc, ← he, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
