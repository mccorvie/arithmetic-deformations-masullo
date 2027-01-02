module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaWeightedJackson

/-!
# The normalized pair for the actual comparison on a frame

Paper: Complete I.3.5.3.1, p. 102 and BMS §9. The tower arrow,
after applying the continuous Koszul comparison, has a strict
representative whose weighted first projection is the Jackson map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze
open Ideal TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open PeriodChart JacksonLog FrameLift
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise
open FixedAssembly DerivedCategory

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

local notation "j₀" => ComplexShape.embeddingUpNat
local notation "J" => ComplexShape.Embedding.extendFunctor j₀ (ModuleCat W₀)
local notation "K" => towerKoszul c b U
local notation "e₀" => towerCochainMap c b U
local notation "u₀" => CategoryTheory.Functor.map Q (CategoryTheory.Functor.map J (Iso.hom (completionComparison c F))) ≫ Iso.hom (qOmegaTowerIso c F)
local notation "ρ" => (moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ)

private theorem strip {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {X Y : C} {Z T D₀ : D} (e : X ≅ Y) (u : G.obj Y ⟶ Z) (v : Z ⟶ T)
    (a : G.obj X ⟶ D₀) (r : D₀ ⟶ T)
    (h : u ≫ v = (G.map e.inv ≫ a) ≫ r) :
    (G.map e.hom ≫ u) ≫ v = a ≫ r := by
  rw [Category.assoc, h, Category.assoc, ← Category.assoc, ← G.map_comp, e.hom_inv_id,
    G.map_id, Category.id_comp]

theorem raw_square :
    (u₀) ≫ Q.map ((L).map (e₀)) =
      (jacksonDecalageIso c F).hom ≫ Q.map ((L).map (rawMap c F)) := by
  have e := qOmegaToTower_fac c F
  rw [towerDecalageIso_hom, sourceIso_hom] at e
  rw [qOmegaTowerIso_hom]
  exact strip ((J) ⋙ Q) (completionComparison c F) (qOmegaToTower c F)
    (Q.map ((L).map (e₀))) (jacksonDecalageIso c F).hom (Q.map ((L).map (rawMap c F))) e

theorem jackson_representative :
    ∃ f : (J).obj (periodJackson c F) ⟶ (etaComplex μ).obj ((J).obj K),
      ((u₀) ≫ Q.map ((L).map (e₀))) ≫ (ρ).hom.app ((J).obj K) = Q.map f ∧
      ∀ (i : ℤ) (z : ((J).obj (periodJackson c F)).X i),
        μ ^ i.toNat • ((f.f i).hom z).val.1 = (((J).map (jacksonToTower c F)).f i).hom z := by
  let d := (dividedLocal c F).hom
  refine ⟨(J).map (jacksonIso c F).hom ≫ d ≫ (etaComplex μ).map ((J).map (rawMap c F)), ?_, ?_⟩
  · rw [raw_square, jacksonDecalageIso_hom]
    exact representative μ (jacksonIso c F).hom d (rawMap c F)
  · rw [jacksonToTower_fac]
    exact weighted μ (jacksonIso c F).hom d (scaleMap μ hδ) (rawMap c F)
      (dividedLocal_scaled c F)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
