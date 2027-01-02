module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaJacksonLocalized
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLocalizedPasting
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredSource

/-!
# Testing the specified source comparison after inverting μ

Paper: Complete I.3.5.3.1, p. 102 and BS §17. Pasting the integral and
localized formulas identifies the actual map on the labelled Koszul complex.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison InvertMu
open IntegralSource IntegralSource.FrameNerve
open scoped NormedField Valued Simplicial

open JacksonLog FixedAssembly
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => Ainf c
local notation "μ" => periodMu c
local notation "L" => liftComplex W₀ ⋙ invertMu μ
local notation "K" => towerCochainMap c b U
local notation "K'" => towerCochainMap c b V

local notation "j₀" => ComplexShape.embeddingUpNat
local notation "J" => ComplexShape.Embedding.extendFunctor j₀ (ModuleCat W₀)

theorem source_koszul_of_integral
    (h : (taylorQ c).inv.app E ≫ (taylorJacksonIso c F).hom ≫
      (liftComplex W₀).map (jacksonToTower c F ≫ liftKoszul c F) =
      directFrame c F ≫ (liftComplex W₀).map (inflate c F ≫ (K'))) :
    ((invertMu μ).map ((source c E F).hom ≫ (GlobalComparison.frameDecalageIso c E F).hom) ≫
        (removeEta μ).hom.app (frameCochains c E F)) ≫ (L).map ((K) ≫ liftKoszul c F) =
      (invertMu μ).map (directFrame c F) ≫ (L).map (inflate c F ≫ (K')) := by
  rw [IntegralSource.source_hom]
  let u := DerivedCategory.Q.map ((J).map (completionComparison c F).hom) ≫ (qOmegaTowerIso c F).hom
  exact UniverseChange.paste (liftComplex W₀) (invertMu μ)
    (jacksonToTower c F) (K) (liftKoszul c F) (inflate c F ≫ (K'))
    ((taylorQ c).inv.app E) (taylorJacksonIso c F).hom
    ((ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory.map u)
    (GlobalComparison.frameDecalageIso c E F).hom ((removeEta μ).hom.app (frameCochains c E F))
    (directFrame c F) (UniverseChange.jackson_localized c F) h

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
