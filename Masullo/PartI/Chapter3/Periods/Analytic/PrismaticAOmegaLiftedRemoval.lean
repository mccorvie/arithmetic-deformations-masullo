module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaUniverseCancellation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison

/-!
# Localization after raising the coefficient universe

Paper: Complete, I.3.5.3.1, p. 102. Express the removal map on the
actual lifted décalage through the comparison with the pair model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory DerivedCategory Masullo.ADI.Scholze Masullo.Complete.EInfinity.BEDecalage
open GlobalComparison InvertMu
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (μ : R)

local notation "x" => largeUp R μ
local notation "S₀" => Localization.Away (largeUp R μ)
local notation "L" => localizeModules x S₀
local notation "M" => Functor.mapDerivedCategory (ModuleCat.restrictScalars (largeUp R))
local notation "N" => Functor.mapDerivedCategory (ModuleCat.restrictScalars (largeDown R))
local notation "P" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor R)
local notation "U" => largeModD R

/-- Transport the localized target back to modules over the lifted ring. -/
def localizedLower (Y : DerivedCategory (ModuleCat.{0} R)) :
    (invertMu (ULift.up.{1} μ)).obj ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj Y) ≅
      (L).obj ((U).obj Y) :=
  (L).mapIso (lower (U) (M) (N) (P) (cancelLift R) (scalarCancellation R) Y)

theorem localizedLower_natural {Y Z : DerivedCategory (ModuleCat.{0} R)} (g : Y ⟶ Z) :
    (invertMu (ULift.up.{1} μ)).map ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map g) ≫
      (localizedLower μ Z).hom =
    (localizedLower μ Y).hom ≫ (L).map ((U).map g) := by
  have he := lower_natural (U) (M) (N) (P) (cancelLift R) (scalarCancellation R) g
  exact ((L).map_comp _ _).symm.trans ((congrArg (L).map he).trans ((L).map_comp _ _))

theorem lifted_remove (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    (invertMu (ULift.up.{1} μ)).map (liftDecalage μ K).hom ≫
      (removeEta (ULift.up.{1} μ)).hom.app
        ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj (Q.obj K)) ≫
      (localizedLower μ (Q.obj K)).hom =
    (localizedLower μ (Q.obj ((leta μ).obj K))).hom ≫ (L).map (pairsViaLarge μ K).hom ≫
      (moduleRemoveEta x S₀).hom.app ((U).obj (Q.obj K)) := by
  have h := remove (U) (M) (N) (P) (cancelLift R) (scalarCancellation R)
    (moduleLEta x) (L) (moduleRemoveEta x S₀) (pairsViaLarge μ K).hom
  erw [removeEta_hom_app, Category.assoc _ _ (localizedLower μ (Q.obj K)).hom]
  have e : (liftDecalage μ K).hom =
      (cancelLift R).inv.app (Q.obj ((leta μ).obj K)) ≫
        (M).map (pairsViaLarge μ K).hom ≫
        (largeModuleLEtaIso R x).inv.app ((U).obj (Q.obj K)) ≫
        (largeModuleLEta R μ).map ((cancelLift R).hom.app (Q.obj K)) := liftDecalage_hom μ K
  rw [largeModuleLEtaIso_inv_app] at e
  erw [e]
  exact h

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
