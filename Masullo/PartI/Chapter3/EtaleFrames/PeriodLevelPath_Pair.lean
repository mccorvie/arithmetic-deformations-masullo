module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Arrows
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Naturality

/-!
# Unscaling a level in the divided algebra

Paper: Complete I.3.5.3.1, pp. 102–103. The inverse to the pair isomorphism is natural, and multiplication by the prescribed power recovers the inclusion.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

open Masullo.ADI.Scholze BEDecalage

open Masullo.Foundations.PrismaticSite.AOmega

local notation "pt" => FintypeCat.of (Fin 1)

/-- The inverse to scaling on each level. -/
@[expose] def unscale (h : Ready μ A) (I : FintypeCat.{0}) :
    (eta μ h).level I ⟶ etaObj μ (A.level I) := by
  have := pair_iso μ h I
  let e := asIso (pairMap μ h I)
  exact e.inv

theorem unscale_pair (h : Ready μ A) (I : FintypeCat.{0}) :
    unscale μ h I ≫ pairMap μ h I = 𝟙 _ := by
  have := pair_iso μ h I
  exact IsIso.inv_hom_id (pairMap μ h I)

theorem unscale_iso (h : Ready μ A) (I : FintypeCat.{0}) : IsIso (unscale μ h I) := by
  have := pair_iso μ h I
  exact (asIso (pairMap μ h I)).isIso_inv

theorem unscale_scaled (h : Ready μ A) (I : FintypeCat.{0}) :
    unscale μ h I ≫ scaled μ (A.level I) (h I) = (etaInclusion μ h).app I := by
  have e : pairMap μ h I ≫ (etaInclusion μ h).app I = scaled μ _ (h I) := rfl
  erw [← e,← Category.assoc,unscale_pair,Category.id_comp]

theorem unscale_natural (h : Ready μ A) (k : Ready μ B) (f : A ⟶ B) (I : FintypeCat.{0}) :
    unscale μ h I ≫ (etaComplex μ).map (f.app I) =
      (etaMap μ h k f).app I ≫ unscale μ k I := by
  have := pair_iso μ k I
  apply (cancel_mono (pairMap μ k I)).mp
  erw [Category.assoc,pair_natural,← Category.assoc,unscale_pair,Category.id_comp,
    Category.assoc,unscale_pair,Category.comp_id]

end Masullo.Complete.EInfinity.Levels
