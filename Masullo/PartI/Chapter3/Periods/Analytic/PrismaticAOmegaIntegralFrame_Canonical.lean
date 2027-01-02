module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Refinement
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaAffineIntegral_Envelopes

/-!
# The marked source of the canonical fixed-frame comparison

Paper: Complete I.3.5.3.1, pp. 102–103. On the actual affine integral arrow, the only invertibility left is that of the analytic comparison for the small tower.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory DerivedCategory Masullo.ADI.Scholze
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit GlobalComparison IntegralLift
attribute [local instance] HasDerivedCategory.standard

open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open JacksonLog PeriodChart ToricPresentation PeriodChange
open IntegralSource FixedAssembly FixedCech IntegralQPeriod
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid
  nComplete nerve_nonunit perfectoid_nerve frameNerve_nonunit framePower_perfectoid labelledBase
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable (D : Stabilized F)
local notation "φ" => JacksonLog.fibre E
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => WittVector p.val (PreTilt 𝒪[c.C] p.val)
local notation "μ" => (WittVector.teichmuller p.val (Cyclo.ε c) - (1 : W₀))
local notation "η" => largeModuleLEta W₀ μ
local notation "Lat" => liftComplex W₀
local notation "e" => ComplexShape.embeddingUpNat
local notation "K" => towerKoszul c b V
local notation "leg" => towerCochainMap c b U
local notation "leg'" => towerCochainMap c b V
local notation "LE" => (Lat) ⋙ (η)

local notation "M" => smoothModel c E
local notation "g₀" => canonicalFixedFrameCechArrow c E F
local notation "a₀" => NatTrans.app (Iso.hom (taylorQ c)) E
local notation "Qb" => QBase.period c
open SplitEnvelope
attribute [local instance] IntegralQPeriod.modelNonunit

/-- The source identification including the named Taylor-to-site map. -/
@[expose] def frameSource :
    (qSections Qb).obj E ≅ frameDecalage c E F :=
  ((taylorQ c).app E).symm ≪≫ fixedEta c F ≪≫ (GlobalComparison.frameDecalageIso c E F).symm

private theorem canonical_fac {C₀ : Type*} [Category* C₀] {A B T₀ X Y Z : C₀}
    (i : A ≅ B) (j : A ≅ T₀) (k : X ≅ T₀) (g : T₀ ⟶ Y) (r : Y ⟶ Z)
    {a : B ⟶ Z} {z : X ⟶ Z} (ha : i.hom ≫ a = j.hom ≫ g ≫ r)
    (hz : z = (k.hom ≫ g) ≫ r) :
    a = (i.symm ≪≫ j ≪≫ k.symm).hom ≫ z := by
  rw [hz, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← ha, Iso.inv_hom_id_assoc]

variable [Nontrivial ((qTarget (.period c)).obj E)]

theorem chartMap_canonical :
    IntegralLift.chartMap c F = (frameSource c F).hom ≫ canonicalFixedFrameToFormal c E F := by
  have hc : (a₀) ≫ IntegralLift.chartMap c F =
      (fixedEta c F).hom ≫ (η).map (g₀) ≫ proEtaleToFormalSections c M :=
    (congrArg ((a₀) ≫ ·) (chartMap_eq c F ⊥)).trans
      (fixed_formal c F ⊥ (d₀ := frameEnvelopes c F))
  exact canonical_fac ((taylorQ c).app E) (fixedEta c F) (GlobalComparison.frameDecalageIso c E F)
    ((η).map (g₀)) (proEtaleToFormalSections c M) hc (canonicalFixedFrameToFormal_eq c E F)

theorem chartMap_isIso_iff :
    IsIso (IntegralLift.chartMap c F) ↔ IsIso (canonicalFixedFrameToFormal c E F) := by
  rw [chartMap_canonical]
  have := (frameSource c F).isIso_hom
  exact isIso_comp_left_iff _ _
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
