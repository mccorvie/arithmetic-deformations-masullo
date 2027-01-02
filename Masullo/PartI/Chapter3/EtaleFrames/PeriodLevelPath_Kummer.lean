module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Factor
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Roof

/-!
# Agreement with the Barratt–Eccles span at the singleton

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the integral arrows in the derived category for all maps meeting the stated cochain conditions.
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

open BEDecalage.Residue
variable (f : A ⟶ B)
local notation "Real" => realizationBEFunctor R

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

/-- The change of target to the divided bar. -/
@[expose] def targetPath (h : Ready μ B) :
    (eta μ h).level pt ⟶ etaObj μ (((Real).obj B).X) :=
  unscale μ h pt ≫ (etaComplex μ).map (RealizationBE.singleton B)

theorem targetPath_quasiIso (h : Ready μ B) : QuasiIso (targetPath μ h) := by
  have h1 := unscale_iso μ h pt
  have h2 := eta_quasiIso μ _ (RealizationBE.singleton_quasiIso B)
  exact quasiIso_comp (unscale μ h pt) _ (hφ' := h2)

theorem roof_bar (hp : (source μ f).Positive) (h : Ready μ B)
    (hr : Regular μ ((Real).obj B))
    (hn : ∀ i : ℤ, i < 0 → Subsingleton ((A.level pt).X i))
    (hl : QuasiIso (Integral.forget hr ((Real).map f)).map)
    (hu : QuasiIso ((forget μ f hp).app pt)) :
    Q.map (RealizationBE.singleton A) ≫
        roof (Integral.forget hr ((Real).map f)).map (Integral.lift hr ((Real).map f)).map hl =
      roof ((forget μ f hp).app pt) ((lift μ f hp h).app pt) hu ≫ Q.map (targetPath μ h) := by
  apply roof_square
  obtain ⟨t,ht,he⟩ := singleton_triangle μ f hp h hr hn
  exact ⟨t,ht,he.trans (Category.assoc ((lift μ f hp h).app pt) (unscale μ h pt) _)⟩

end Masullo.Complete.EInfinity.Levels
