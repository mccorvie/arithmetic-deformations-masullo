module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaTransportPairs
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLiftedNaturality

/-!
# Testing the localized comparison on a strict cochain map

Paper: Complete I.3.5.3.1, p. 102. It suffices to identify the pair
representative after applying the cochain map to the Koszul complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory DerivedCategory Masullo.ADI.Scholze Masullo.Complete.EInfinity.BEDecalage
open GlobalComparison InvertMu
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (μ : R)

private theorem test {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (P : C ⥤ D) (H : D ⥤ D) (I : D ⥤ T) (d : H ⋙ I ≅ I)
    {X A B A' B' : C} (u : X ⟶ A) (e : A ⟶ B) (g : A' ⟶ B')
    (a : P.obj A ⟶ H.obj (P.obj A')) (b : P.obj B ⟶ H.obj (P.obj B'))
    (hn : P.map e ≫ b = a ≫ H.map (P.map g)) :
    I.map (P.map u ≫ a) ≫ d.hom.app (P.obj A') ≫ I.map (P.map g) =
      I.map (P.map (u ≫ e) ≫ b) ≫ d.hom.app (P.obj B') := by
  have hd : I.map (H.map (P.map g)) ≫ d.hom.app (P.obj B') =
      d.hom.app (P.obj A') ≫ I.map (P.map g) := d.hom.naturality _
  rw [← hd, ← Category.assoc, ← I.map_comp, P.map_comp, Category.assoc, Category.assoc, hn]

variable {A D B : CochainComplex (ModuleCat.{0} R) ℤ}
local notation "ρ" => (moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ)

theorem localized_test (f : A ⟶ (etaComplex μ).obj B) (g : A ⟶ B)
    (u : Q.obj A ⟶ Q.obj ((leta μ).obj D)) (e : D ⟶ B)
    (hu : (u ≫ Q.map ((leta μ).map e)) ≫ (ρ).hom.app B = Q.map f)
    (hn : ∀ i : ℤ, i < 0 → Subsingleton (A.X i))
    (hs : ∀ (i : ℤ) (z : A.X i), μ ^ i.toNat • ((f.f i).hom z).val.1 = (g.f i).hom z) :
    (invertMu (ULift.up.{1} μ)).map
      ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map u ≫ (liftDecalage μ D).hom) ≫
      (removeEta (ULift.up.{1} μ)).hom.app
        ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj (Q.obj D)) ≫
      (invertMu (ULift.up.{1} μ)).map
        ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map e)) =
    (invertMu (ULift.up.{1} μ)).map
      ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map g)) := by
  exact (test (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory (largeModuleLEta R μ)
    (invertMu (ULift.up.{1} μ)) (removeEta (ULift.up.{1} μ))
    u (Q.map ((leta μ).map e)) (Q.map e) (liftDecalage μ D).hom (liftDecalage μ B).hom
    (liftDecalage_natural μ e)).trans (lifted_comparison μ f g _ hu hn hs)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
