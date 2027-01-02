module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Pair

/-!
# Recognition of the divided comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Verify the classifying equation for the actual level map, on every cochain.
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

variable (f : A ⟶ B)

/-- The strict lift with target expressed in divided pairs. -/
@[expose] def levelLift (hp : (source μ f).Positive) (h : Ready μ B)
    (I : FintypeCat.{0}) :
    (integral μ f hp).level I ⟶ etaObj μ (B.level I) :=
  (lift μ f hp h).app I ≫ unscale μ h I

theorem levelLift_scaled (hp : (source μ f).Positive) (h : Ready μ B)
    (I : FintypeCat.{0}) :
    levelLift μ f hp h I ≫ scaled μ (B.level I) (h I) =
      (forget μ f hp).app I ≫ f.app I := by
  let g := (lift μ f hp h).app I
  exact (Category.assoc g (unscale μ h I) (scaled μ _ (h I))).trans
    (congrArg (g ≫ ·) (unscale_scaled μ h I))

theorem levelLift_realizes (hp : (source μ f).Positive) (h : Ready μ B)
    (I : FintypeCat.{0}) :
    IntegralLift.Realizes μ (levelLift μ f hp h I) ((forget μ f hp).app I ≫ f.app I) :=
  fun i x => ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (levelLift_scaled μ f hp h I) i) x

theorem integral_nonnegative (hp : (source μ f).Positive) (I : FintypeCat.{0})
    (hn : ∀ i : ℤ, i < 0 → Subsingleton ((A.level I).X i))
    (i : ℤ) (hi : i < 0) : Subsingleton (((integral μ f hp).level I).X i) := by
  have := hn i hi
  exact ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

end Masullo.Complete.EInfinity.Levels
