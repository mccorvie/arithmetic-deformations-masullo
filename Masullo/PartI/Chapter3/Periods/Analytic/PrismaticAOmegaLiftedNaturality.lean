module

public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison

/-!
# Naturality of the change of universe for décalage

Paper: Complete, I.3.5.3.1, p. 102. Both transports commute
with actual cochain maps, including the comparison with Koszul cochains.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory DerivedCategory Masullo.ADI.Scholze Masullo.Complete.EInfinity.BEDecalage
open GlobalComparison
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (μ : R)

local notation "x" => largeUp R μ
local notation "U" => largeModD R
local notation "E" => enlarge R
local notation "H" => moduleLEta x
local notation "m" => moduleLEtaFactors x


private theorem across {C : Type*} [Category* C] {A B D A' B' D' : C}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'}
    {u : A ⟶ B} {v : B ⟶ D} {u' : A' ⟶ B'} {v' : B' ⟶ D'}
    (hu : f ≫ u' = u ≫ g) (hv : g ≫ v' = v ≫ h) :
    f ≫ u' ≫ v' = (u ≫ v) ≫ h := by
  rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc]

private theorem mapped {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B A' B' : C} {f : A ⟶ A'} {g : B ⟶ B'} {u : A ⟶ B} {u' : A' ⟶ B'}
    (hu : f ≫ u' = u ≫ g) : F.map f ≫ F.map u' = F.map u ≫ F.map g := by
  rw [← F.map_comp, hu, F.map_comp]

variable {A B : CochainComplex (ModuleCat.{0} R) ℤ} (g : A ⟶ B)

theorem liftPairs_natural :
    (U).map (Q.map ((leta μ).map g)) ≫ (pairsViaLarge μ B).hom =
      (pairsViaLarge μ A).hom ≫ (H).map ((U).map (Q.map g)) := by
  let K := moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ
  have a : Q.map ((leta μ).map g) ≫ K.hom.app B =
      K.hom.app A ≫ Q.map ((etaComplex μ).map g) := K.hom.naturality g
  have b := (largeMod R).mapDerivedCategoryFactors.hom.naturality ((etaComplex μ).map g)
  have d := (enlargeEtaIso μ).hom.naturality g
  have e := (m).inv.naturality ((E).map g)
  have f := (largeMod R).mapDerivedCategoryFactors.inv.naturality g
  rw [pairsViaLarge_hom, pairsViaLarge_hom]
  exact across (mapped (U) a) (across b (across (mapped Q d) (across e (mapped (H) f))))

local notation "M" => Functor.mapDerivedCategory (ModuleCat.restrictScalars (largeUp R))

theorem liftDecalage_natural :
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map ((leta μ).map g)) ≫
      (liftDecalage μ B).hom =
    (liftDecalage μ A).hom ≫
      (largeModuleLEta R μ).map ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map
        (Q.map g)) := by
  have a := (cancelLift R).inv.naturality (Q.map ((leta μ).map g))
  have b := liftPairs_natural μ g
  have d := (largeModuleLEtaIso R x).inv.naturality ((U).map (Q.map g))
  have e := (cancelLift R).hom.naturality (Q.map g)
  rw [liftDecalage_hom, liftDecalage_hom]
  exact across a (across (mapped (M) b) (across d (mapped (largeModuleLEta R μ) e)))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
