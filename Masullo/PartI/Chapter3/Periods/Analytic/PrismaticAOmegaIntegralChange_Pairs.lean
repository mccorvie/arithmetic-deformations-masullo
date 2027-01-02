module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLiftedNaturality

/-!
# Naturality of the change of universe on divided cochains

Paper: Complete I.3.5.3.1–2, pp. 102–104. Change of complex commutes with the passage
from the integral pair model to derived décalage in the larger universe.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory DerivedCategory Masullo.ADI.Scholze GlobalComparison
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (x : R)

theorem raisePair_natural {A B : CochainComplex (ModuleCat.{0} R) ℤ} (g : A ⟶ B) :
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map ((etaComplex x).map g)) ≫ (raisePair x B).hom =
      (raisePair x A).hom ≫ (largeModuleLEta R x).map ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map g)) := by
  let K := moduleLEtaResolve x ≪≫ moduleLEtaFactors x
  have h : Q.map ((etaComplex x).map g) ≫ K.inv.app B =
      K.inv.app A ≫ Q.map ((leta x).map g) := K.inv.naturality g
  change (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map _ ≫ (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (K.inv.app B) ≫ (liftDecalage x B).hom =
    ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (K.inv.app A) ≫ (liftDecalage x A).hom) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    DirectComparison.UniverseChange.liftDecalage_natural, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
