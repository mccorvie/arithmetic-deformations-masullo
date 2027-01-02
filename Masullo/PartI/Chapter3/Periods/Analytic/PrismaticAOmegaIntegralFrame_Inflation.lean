module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralFrame_Square

/-!
# Identifying the map on labelled cochains by cancellation

Paper: Complete I.3.5.3.1, pp. 102–103. Only the continuous-to-Koszul maps are cancelled. The enlargement of the tower need not be an equivalence.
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

theorem leg_isIso : IsIso ((LE).map (leg)) :=
  after_eta_isIso μ _ (towerCochainMap_quasiIso c b U)

theorem legEnlarged_isIso : IsIso ((LE).map (leg')) :=
  after_eta_isIso μ _ (towerCochainMap_quasiIso c b V)

/-- The small Jackson comparison in the continuous-cochain model. -/
@[expose] def fixedEta :
    (taylorOverPeriod c).obj E ≅ (η).obj (frameCochains c E F) := by
  have := leg_isIso c F
  have := smallEta_isIso c F
  exact asIso (smallEta c F) ≪≫ (asIso ((LE).map (leg))).symm

private theorem asIso_leg {C₀ : Type*} [Category* C₀] {X Y Z : C₀} (r : X ⟶ Y) (u : Z ⟶ Y)
    (hr : IsIso r) (hu : IsIso u) : (asIso r ≪≫ (asIso u).symm).hom ≫ u = r := by
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_hom, asIso_inv,
    IsIso.inv_hom_id, Category.comp_id]

theorem fixedEta_leg : (fixedEta c F).hom ≫ (LE).map (leg) = smallEta c F :=
  asIso_leg _ _ (smallEta_isIso c F) (leg_isIso c F)

private theorem along_square {C₀ C₁ : Type*} [Category* C₀] [Category* C₁]
    (J : C₀ ⥤ C₁) {X Y Z W : C₀} {A : C₁}
    {i : X ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ W} {k : Z ⟶ W}
    {r : A ⟶ J.obj X} {t : A ⟶ J.obj Z} {s : A ⟶ J.obj Y}
    (eq : i ≫ v = u ≫ k) (h₀ : r ≫ J.map u = t)
    (h₁ : t ≫ J.map k = s ≫ J.map v) (hv : IsIso (J.map v)) :
    s = r ≫ J.map i := by
  apply (cancel_mono (J.map v)).mp
  rw [Category.assoc, ← J.map_comp, eq, J.map_comp, ← Category.assoc, h₀, h₁]

theorem labelledEta_inflation :
    labelledEta c F D = (fixedEta c F).hom ≫ (LE).map (inflate c F) :=
  along_square (LE) (Frame.continuous_square c F) (fixedEta_leg c F)
    (integral_square c F D) (legEnlarged_isIso c F)
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
