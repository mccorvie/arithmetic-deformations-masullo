module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Singleton

/-!
# The two inverse images have the same path in cochains

Paper: Complete I.3.5.3.1, pp. 102–103. Both projections go to the specified singleton arrow, and both lifts recover the same cochain in the pair model.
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

theorem singleton_triangle (hp : (source μ f).Positive) (h : Ready μ B)
    (hr : Regular μ ((Real).obj B))
    (hn : ∀ i : ℤ, i < 0 → Subsingleton ((A.level pt).X i)) :
    ∃ l : (integral μ f hp).level pt ⟶ (Integral.source hr ((Real).map f)).X,
      l ≫ (Integral.forget hr ((Real).map f)).map =
        (forget μ f hp).app pt ≫ RealizationBE.singleton A ∧
      l ≫ (Integral.lift hr ((Real).map f)).map =
        levelLift μ f hp h pt ≫ (etaComplex μ).map (RealizationBE.singleton B) :=
  integral_factor hr ((Real).map f) (integral_nonnegative μ f hp pt hn)
    _ _ (singleton_realizes μ f hp h)

end Masullo.Complete.EInfinity.Levels
