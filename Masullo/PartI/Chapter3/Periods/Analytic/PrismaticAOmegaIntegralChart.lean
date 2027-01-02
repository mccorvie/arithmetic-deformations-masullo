module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodEquality

/-!
# Integral fixed-frame formula on the labelled tower

Paper: Complete, I.3.5.3.1, p. 102. Before inversion of μ, the
Jackson map with its actual factors of μ and the restriction
to the tower give the same arrow into its Koszul complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open JacksonLog Masullo.ADI.Primewise PeriodChart ToricPresentation PeriodChange
open IntegralSource
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid

local notation "S" => Polynomial ℤ
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "b" => coeff c F
local notation "U" => presentation F
local notation "V" => units c F
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "W₀" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "a₀" => towerBase c b V
local notation "K" => towerKoszul c b V
local notation "D₀" => Frame.point c F
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "H" => Functor.mapHomologicalComplex hCompletion (ComplexShape.up ℕ)
local notation "L" => Functor.mapHomologicalComplex (ModuleCat.extendScalars PB) (ComplexShape.up ℕ)


open FixedCech GlobalComparison
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit IntegralQPeriod
attribute [local instance] nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid labelledBase HasDerivedCategory.standard

local notation "Lat" => liftComplex W₀

private theorem combine {C A : Type*} [Category* C] [Category* A] (L₀ : C ⥤ A)
    {X T₀ J : A} {M N O Y : C}
    (e : X ≅ T₀) (a : X ⟶ J) (b₀ : X ⟶ L₀.obj M) (r : T₀ ⟶ L₀.obj O)
    (g : M ⟶ N) (i : O ⟶ N) (k : N ⟶ Y) (p₀ : J ⟶ L₀.obj Y)
    (h₁ : e.hom ≫ r ≫ L₀.map i = b₀ ≫ L₀.map g)
    (h₂ : a ≫ p₀ = b₀ ≫ L₀.map (g ≫ k)) :
    e.inv ≫ a ≫ p₀ = r ≫ L₀.map (i ≫ k) := by
  rw [h₂, L₀.map_comp, L₀.map_comp, ← Category.assoc b₀, ← h₁]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem chart_integral :
    (taylorQ c).inv.app E ≫ (taylorJacksonIso c F).hom ≫
      (Lat).map (jacksonToTower c F ≫ liftKoszul c F) =
    FrameNerve.directFrame c F ≫ (Lat).map (inflate c F ≫ towerCochainMap c b V) := by
  let D := stabilize F
  exact combine (Lat) ((taylorQ c).app E) (taylorJacksonIso c F).hom
    (labelledComparison c D.q E (JacksonLog.fibre E)).hom (FrameNerve.directFrame c F)
    (blockMap c F D) (inflate c F) (towerCochainMap c b V)
    ((Lat).map (jacksonToTower c F ≫ liftKoszul c F))
    (period_geometric c F D) (integral_labelled c F D)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
