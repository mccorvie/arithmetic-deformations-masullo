module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready

/-!
# Refining the canonical morphism before décalage

Paper: Complete I.3.5.3.1, p. 102. It suffices to compare the two ordinary Witt Čech
complexes before extension of the grading and restriction of scalars.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued Simplicial
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticPlus X
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance limitInstance : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

open AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow ConstantsAssembly FixedCech
open Masullo.Foundations.ChartSite.NormalizedLimit
open DerivedCategory HomologicalComplex ComplexShape

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "a" => affineGenericScalars c E
local notation "M" => analyticPeriodModule c a hn
local notation "L" => largeMod (Ainf c)
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "I" => integralPresheaf S Γ


theorem via_witt (t : frameWittCech c E F ⟶ PeriodCech.wittCech c F s)
    (h : ∀ hf hs, ((L).mapHomologicalComplex (.up ℕ)).map (frameInflate c F s) ≫
        PeriodCech.toWittCech c F s hs = toFrameWittCech c E F hf ≫ t)
    (ht : Q.map (extendMap t embeddingUpNat) ≫ PeriodCech.cechToSections c F s R M =
      frameCechToSections c E F R M) :
    (liftComplex (Ainf c)).map (frameInflate c F s) ≫ periodCechToModel c F s =
      canonicalFixedFrameCechArrow c E F := by
  let D := (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory
  let hf := preservesConstants c E F
  let hs := PeriodCech.preservesConstants_of_integral c F s (periodNormalization c F s)
  have hu := congrArg (fun g => Q.map (extendMap g embeddingUpNat)) (h hf hs)
  erw [extendMap_comp, extendMap_comp, Q.map_comp, Q.map_comp] at hu
  rw [periodCechToModel_eq, periodCechToModelOfIntegral_eq,
    PeriodCech.periodCechToModelOfConstants_eq, PeriodCech.wittCechToModel_eq,
    canonicalFixedFrameCechArrow_eq, fixedFrameCechArrowOfConstants_eq, frameWittCechToModel_eq]
  erw [← Category.assoc, PeriodCech.liftCochains_natural, Category.assoc]
  have e : PeriodCech.liftCochains (Ainf c) (continuousCochains c b U) =
      liftFrame (Ainf c) (continuousCochains c b U) := rfl
  rw [e]
  refine congrArg (_ ≫ ·) ?_
  erw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← Category.assoc, hu,
    Category.assoc, ← Category.assoc (Q.map (extendMap t embeddingUpNat)), ht]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
