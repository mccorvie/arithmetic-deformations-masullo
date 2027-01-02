module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDerivedPairs
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLiftedRemoval

/-!
# Compatibility of the derived pair presentation and coefficient change

Paper: Complete, I.3.5.3.1, p. 102. The weighted identity on cochains
determines the localized arrow between the actual derived objects.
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
local notation "U" => largeModD R
local notation "E" => enlarge R
local notation "H" => moduleLEta x
local notation "m" => moduleLEtaFactors x

variable {A D : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ (etaComplex μ).obj D) (g : A ⟶ D)


local notation "ρ" => (moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ)

theorem pair_comparison (u : Q.obj A ⟶ Q.obj ((leta μ).obj D))
    (hu : u ≫ (ρ).hom.app D = Q.map f)
    (hn : ∀ i : ℤ, i < 0 → Subsingleton (A.X i))
    (hs : ∀ (i : ℤ) (z : A.X i), μ ^ i.toNat • ((f.f i).hom z).val.1 = (g.f i).hom z) :
    (L).map ((U).map u) ≫ (L).map (pairsViaLarge μ D).hom ≫
      (moduleRemoveEta x S₀).hom.app ((U).obj (Q.obj D)) = (L).map ((U).map (Q.map g)) := by
  rw [pairsViaLarge_hom]
  refine pair_transport (H) (L) (moduleRemoveEta x S₀)
    ((largeMod R).mapDerivedCategoryFactors.app A) ((largeMod R).mapDerivedCategoryFactors.app D) ((largeMod R).mapDerivedCategoryFactors.app ((etaComplex μ).obj D)) ((m).app ((E).obj D))
    ((U).map u) ((U).map ((ρ).hom.app D)) (Q.map ((enlargeEtaIso μ).hom.app D))
    (Q.map ((E).map f ≫ (enlargeEtaIso μ).hom.app D)) ((U).map (Q.map g)) (Q.map ((E).map g))
    ?_ ((largeMod R).mapDerivedCategoryFactors.hom.naturality g) (strict_remove μ f g hn hs)
  have e : (U).map (Q.map f) ≫ (largeMod R).mapDerivedCategoryFactors.hom.app ((etaComplex μ).obj D) =
      (largeMod R).mapDerivedCategoryFactors.hom.app A ≫ Q.map ((E).map f) :=
    (largeMod R).mapDerivedCategoryFactors.hom.naturality f
  erw [← Category.assoc, ← (U).map_comp, hu, ← Category.assoc, Iso.app_hom, e,
    Category.assoc, ← Q.map_comp]
  rfl

private theorem cancel {C : Type*} [Category* C] {X Y Z : C} (e : Y ≅ Z)
    {a b : X ⟶ Y} (h : a ≫ e.hom = b ≫ e.hom) : a = b := (cancel_mono e.hom).mp h

theorem lifted_comparison (u : Q.obj A ⟶ Q.obj ((leta μ).obj D))
    (hu : u ≫ (ρ).hom.app D = Q.map f)
    (hn : ∀ i : ℤ, i < 0 → Subsingleton (A.X i))
    (hs : ∀ (i : ℤ) (z : A.X i), μ ^ i.toNat • ((f.f i).hom z).val.1 = (g.f i).hom z) :
    (invertMu (ULift.up.{1} μ)).map ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map u ≫ (liftDecalage μ D).hom) ≫
      (removeEta (ULift.up.{1} μ)).hom.app ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj (Q.obj D)) =
      (invertMu (ULift.up.{1} μ)).map
        ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map g)) := by
  refine cancel (localizedLower μ (Q.obj D)) ?_
  erw [(invertMu (ULift.up.{1} μ)).map_comp, Category.assoc, Category.assoc, lifted_remove, ← Category.assoc,
    localizedLower_natural, Category.assoc, pair_comparison μ f g u hu hn hs, localizedLower_natural]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
