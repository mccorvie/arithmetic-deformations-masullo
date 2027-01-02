module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SectionComp

/-!
# The completion unit on sections

Paper: Complete I.3.5.3.1, p. 102. Take derived sections of the diagram comparing the degree zero map with the pullback on completions.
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

theorem sections_completion_unit (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf K (ModuleCat.{1} A)}
    (a : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj Y) :
    sectionsMap J K A u (singlePush (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
        (X := X) (Y := Y) a) ≫ (RΓ K A).map (unitModel p Y) =
      (RΓ J A).map (unitModel p X) ≫ completedSectionsMap J K A u p a := by
  have e := completion_unit_push J K A u p a
  rw [completion_factor_model, completion_factor_model] at e
  have n := (sectionsPush J K A u).inv.naturality (unitModel p Y)
  rw [CategoryTheory.Functor.comp_map] at n
  unfold completedSectionsMap sectionsMap
  erw [Category.assoc, ← n, ← Category.assoc, ← (RΓ J A).map_comp, e,
    (RΓ J A).map_comp, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
