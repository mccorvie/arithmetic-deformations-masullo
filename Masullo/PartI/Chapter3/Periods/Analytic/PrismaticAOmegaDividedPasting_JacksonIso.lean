module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedPasting_Jackson

/-!
# The divided Jackson map is an equivalence

Paper: Complete I.3.5.3.1, pp. 102–103. This identifies the strict lift of the small-frame Jackson arrow with the existing continuous comparison followed by the canonical Koszul isomorphism.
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

open DerivedCategory
local notation "φ" => (moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ)

/-- Compatibility with the specified fixed-frame comparison in the derived category. -/
theorem dividedJackson_eq :
    Q.map (dividedJackson c F) =
      jacksonComparison c F ≫ (towerDecalageIso c b U).hom ≫
        (φ).hom.app ((K).extend e) := by
  have hn :
      Q.map ((L).map (rawMap c F)) ≫ (φ).hom.app ((K).extend e) =
        (φ).hom.app ((raw c F).extend e) ≫
          Q.map ((etaComplex μ).map ((ext₀).map (rawMap c F))) :=
    (φ).hom.naturality ((ext₀).map (rawMap c F))
  erw [← Category.assoc, jacksonComparison_fac, Category.assoc, hn, jacksonDecalageIso_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  unfold dividedJackson
  erw [Functor.map_comp, Functor.map_comp]
  rfl

theorem dividedJackson_isIso : IsIso (Q.map (dividedJackson c F)) := by
  rw [dividedJackson_eq]
  exact IsIso.comp_isIso' (jacksonComparison_isIso c F) (IsIso.comp_isIso'
    (towerDecalageIso c b U).isIso_hom ((φ).app ((K).extend e)).isIso_hom)

theorem dividedJackson_quasiIso : QuasiIso (dividedJackson c F) :=
  (isIso_Q_map_iff_quasiIso _ _).mp (dividedJackson_isIso c F)

end Masullo.Foundations.PrismaticSite.AOmega.FixedAssembly
