module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Lift
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Identification

/-!
# Changing the target to the injection bar

Paper: Complete I.3.5.3.1, pp. 102–103. The square of singleton maps identifies the algebra morphism followed by the evaluation on cochains.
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

theorem singleton_realizes (hp : (source μ f).Positive) (h : Ready μ B) :
    IntegralLift.Realizes μ
      (levelLift μ f hp h pt ≫ (etaComplex μ).map (RealizationBE.singleton B))
      (((forget μ f hp).app pt ≫ RealizationBE.singleton A) ≫ ((Real).map f).map) := by
  have e : RealizationBE.singleton A ≫ ((Real).map f).map =
      f.app pt ≫ RealizationBE.singleton B := RealizationBE.singleton_natural A f
  let a := (forget μ f hp).app pt
  have eq : (a ≫ RealizationBE.singleton A) ≫ ((Real).map f).map =
      (a ≫ f.app pt) ≫ RealizationBE.singleton B :=
    (Category.assoc a _ _).trans
      ((congrArg (a ≫ ·) e).trans (Category.assoc a _ _).symm)
  refine Eq.mpr (congrArg (IntegralLift.Realizes μ _) eq) ?_
  exact (levelLift_realizes μ f hp h pt).post (RealizationBE.singleton B)

end Masullo.Complete.EInfinity.Levels
