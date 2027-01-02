module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CompletedWitt

/-!
# Transport of the sections formula

Paper: Complete I.3.5.3.1, p. 102. The named maps on completed periods can be computed in either model of completion.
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


theorem completedSectionsMap_transport (p : ℕ)
    [PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K)]
    {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf K (ModuleCat.{1} A)}
    (a : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj Y)
    {X' : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y' : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (hX : X' = koszulCompletion p X) (hY : Y' = koszulCompletion p Y)
    (f : X' ⟶ (derivedPush J K A u).obj Y')
    (hf : HEq f (koszulCompletionPush J K A u p a)) :
    sectionsMap J K A u f ≫ (RΓ K A).map (eqToHom hY) =
      (RΓ J A).map (eqToHom hX) ≫ completedSectionsMap J K A u p a := by
  subst X' Y'
  rw [eq_of_heq hf, eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
