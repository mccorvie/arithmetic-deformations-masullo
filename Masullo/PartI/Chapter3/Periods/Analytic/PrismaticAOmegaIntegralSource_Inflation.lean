module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Cochains
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison

/-!
# Fixed-frame restriction and all enlargements

Paper: Complete I.3.5.3.1, p. 102. The continuous evaluation on an
enlarged generating list factors through the geometric Witt tests on
the original coordinates. No small-envelope data for the coordinate
list are required.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison InvertMu
open scoped NormedField Valued Simplicial TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "W₀" => Ainf c
local notation "PC" => coefficients (diagram c F)
local notation "PM" => levelModules (coefficients (diagram c F))
local notation "CC" => continuousCochains c b U
local notation "μ" => periodMu c

/-- Direct restriction to the geometric Witt tests of the original frame. -/
@[expose] def directFrame : (qSections (.period c)).obj E ⟶ (liftComplex W₀).obj CC :=
  restrict (diagram c F) ≫ (normalizationLimit PC).inv ≫
    (liftComplex W₀).map (inclusion PM ≫ frameComplex c F)

private theorem evaluation_normalization {R : Type} [CommRing R]
    {X Y : SimplexCategory ⥤ CommAlgCat.{0} R} (f : X ⟶ Y)
    {L : CochainComplex (ModuleCat.{0} R) ℕ}
    (a : (alternatingCofaceMapComplex _).obj (levelModules Y) ⟶ L)
    (z : (alternatingCofaceMapComplex _).obj (levelModules X) ⟶ L)
    (h : (alternatingCofaceMapComplex _).map (nerveModulesMap f) ≫ a = z) :
    nerveTotalMap f ≫ (normalizationLimit Y).inv ≫
        (liftComplex R).map (inclusion (levelModules Y) ≫ a) =
      (normalizationLimit X).inv ≫ (liftComplex R).map (inclusion (levelModules X) ≫ z) := by
  apply (cancel_epi (normalizationLimit X).hom).mp
  erw [Iso.hom_inv_id_assoc, ← Category.assoc, ← normalizationLimit_natural,
    Category.assoc, Iso.hom_inv_id_assoc, liftNormalizedMap, ← Functor.map_comp,
    ← Category.assoc, inclusion_natural, Category.assoc, h]

variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

theorem restrict_reindex :
    restrict (diagram c F) ≫ nerveTotalMap (reindex c F s) = toNerve c F s :=
  restrict_change (toEnlargement c F s)

/-- Paper: Complete I.3.5.3.1, p. 102. The restriction to the
enlargement is inflation of the original restriction, integrally. -/
theorem directFrame_inflate :
    directFrame c F ≫ (liftComplex W₀).map (frameInflate c F s) =
      directContinuous c F s := by
  unfold directFrame directContinuous
  erw [← restrict_reindex, nerveToContinuous_eq, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, Category.assoc]
  exact congrArg (restrict (diagram c F) ≫ ·)
    (evaluation_normalization _ _ _ (reindex_complex c F s)).symm

/-- It suffices to verify a single equation at the frame itself.
This gives the equality required in all enlarged charts. -/
theorem source_localized_of_frame
    (e : (qSections (.period c)).obj E ≅ frameDecalage c E F)
    (h : (invertMu μ).map (e.hom ≫ (GlobalComparison.frameDecalageIso c E F).hom) ≫
        (removeEta μ).hom.app (frameCochains c E F) =
      (invertMu μ).map (directFrame c F)) :
    (invertMu μ).map (e.hom ≫ (GlobalComparison.frameDecalageIso c E F).hom) ≫
        (removeEta μ).hom.app (frameCochains c E F) ≫
          (invertMu μ).map ((liftComplex W₀).map (frameInflate c F s)) =
      (invertMu μ).map (directContinuous c F s) := by
  erw [← Category.assoc, h, ← Functor.map_comp, directFrame_inflate]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve
