module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLocalizedTesting
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaJacksonRepresentative
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Frame
public import Masullo.Foundations.ChartSite.NormalizedLimit

/-!
# The fixed-frame comparison after localization

Paper: Complete I.3.5.3.1, p. 102. Identify the map into Koszul
cochains after the actual décalage has been removed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit GlobalComparison InvertMu
open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze
open Ideal TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open PeriodChart JacksonLog FrameLift
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise
open FixedAssembly DerivedCategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F

variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

local notation "j₀" => ComplexShape.embeddingUpNat
local notation "J" => ComplexShape.Embedding.extendFunctor j₀ (ModuleCat W₀)
local notation "e₀" => towerCochainMap c b U
local notation "u₀" => CategoryTheory.Functor.map Q (CategoryTheory.Functor.map J (Iso.hom (completionComparison c F))) ≫ Iso.hom (qOmegaTowerIso c F)

local notation "π₀" => periodMu c
local notation "L" => liftComplex W₀ ⋙ invertMu π₀

theorem jackson_localized :
    (invertMu π₀).map
      ((ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.map (u₀) ≫
        (GlobalComparison.frameDecalageIso c E F).hom) ≫
      (removeEta π₀).hom.app (frameCochains c E F) ≫ (L).map (e₀) =
    (L).map (jacksonToTower c F) := by
  rw [GlobalComparison.frameDecalageIso_hom]
  obtain ⟨f, hf, hs⟩ := jackson_representative c F
  exact localized_test (periodMu c).down f ((J).map (jacksonToTower c F))
    (u₀) ((J).map (e₀)) hf (extend_negative (periodJackson c F)) hs

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
