module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedPasting_Lift

/-!
# Divided Jackson edge on the small Kummer tower

Paper: Complete I.3.5.3.1, pp. 102–103. Use the integral pair representative of the existing Jackson isomorphism and the actual comparison with the small tower.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.FixedAssembly

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze
open Ideal TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open PeriodChart JacksonLog FrameLift
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "I" => JacksonLog.periodIdeal c
local notation "V" => JacksonLog.coefficients p (periodScalars c) I R
local notation "hδ" => divided_commute p (periodScalars c) I (frame F)
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "L" => decalage (QBase.period c)

variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]
local notation "e" => ComplexShape.embeddingUpNat
local notation "ext₀" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat W₀)
local notation "K" => towerKoszul c b U

theorem local_realizes :
    IntegralLift.Realizes μ (dividedLocal c F).hom
      (HomologicalComplex.extendMap (scaleMap μ hδ) e) :=
  dividedLocal_scaled c F

/-- The strict representative of the Jackson comparison in the raw décalage. -/
@[expose] def dividedJackson :
    (periodJackson c F).extend e ⟶ etaObj μ ((K).extend e) :=
  (ext₀).map (jacksonIso c F).hom ≫
    (dividedLocal c F).hom ≫ (etaComplex μ).map ((ext₀).map (rawMap c F))

theorem dividedJackson_realizes :
    IntegralLift.Realizes μ (dividedJackson c F)
      (HomologicalComplex.extendMap (jacksonToTower c F) e) := by
  rw [jacksonToTower_fac]
  exact ((local_realizes c F).postNat (rawMap c F)).preNat (jacksonIso c F).hom

end Masullo.Foundations.PrismaticSite.AOmega.FixedAssembly
