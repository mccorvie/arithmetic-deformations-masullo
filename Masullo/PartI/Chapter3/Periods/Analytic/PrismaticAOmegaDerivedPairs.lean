module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPairsCancellation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLocalizedPairs
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison

/-!
# Removal of the pair model after localization

Paper: Complete, I.3.5.3.1, p. 102. Weighting the first projection in
degree n computes the actual map on the localized derived category.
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

theorem strict_remove
    (hn : ∀ i : ℤ, i < 0 → Subsingleton (A.X i))
    (hs : ∀ (i : ℤ) (z : A.X i), μ ^ i.toNat • ((f.f i).hom z).val.1 = (g.f i).hom z) :
    (L).map (Q.map ((E).map f ≫ (enlargeEtaIso μ).hom.app D)) ≫
      (L).map ((m).inv.app ((E).obj D)) ≫
        (moduleRemoveEta x S₀).hom.app (Q.obj ((E).obj D)) =
    (L).map (Q.map ((E).map g)) := by
  let Q₁' := (DerivedCategory.Q : CochainComplex (ModuleCat.{1} (LargeRing R)) ℤ ⥤ _)
  let Q₂' := (DerivedCategory.Q : CochainComplex (ModuleCat.{1} S₀) ℤ ⥤ _)
  letI : (ModuleCat.extendScalars.{1,1,1} (algebraMap (LargeRing R) S₀)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap (LargeRing R) S₀)).left_adjoint_additive
  let p : CochainComplex (ModuleCat.{1} (LargeRing R)) ℤ ⥤ CochainComplex (ModuleCat.{1} S₀) ℤ :=
    (ModuleCat.extendScalars.{1,1,1} (algebraMap (LargeRing R) S₀)).mapHomologicalComplex (.up ℤ)
  let h := (etaIso x S₀).hom.app ((E).obj D)
  have e := localized_pairs μ S₀ f g hn hs
  refine strict_transport Q₁' (L) (p ⋙ Q₂') (localizeFactors x S₀) ((m).app ((E).obj D))
    ((E).map f ≫ (enlargeEtaIso μ).hom.app D) ((E).map g) (Q.map h) _ ?_
    (moduleRemoveEta_hom_app_Q x S₀ ((E).obj D))
  exact (Q₂'.map_comp (p.map ((E).map f ≫ (enlargeEtaIso μ).hom.app D)) h).symm.trans
    (congrArg Q₂'.map e)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
