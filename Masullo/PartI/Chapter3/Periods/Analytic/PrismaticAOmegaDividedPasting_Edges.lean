module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedPasting_Jackson
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedEdges_Blocks
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Period
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodEdges

/-!
# The two strict divided squares

Paper: Complete I.3.5.3.1, pp. 102–103. The period total and the two normalized lifts have the same value on each edge before multiplication by an inverse of μ. Termwise regularity suffices for strict uniqueness.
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

open Masullo.ADII.Hab.TaylorNatural BlockEvaluation FixedCech GlobalComparison
open CochainComplex.DerivedExtensionScalars DerivedCompletion
attribute [local instance] nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid labelledBase
  HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
variable (D : Stabilized F)
open scoped Simplicial
local notation "PCT" => Functor.obj (periodCochains p c.C c.ε c.roots) (ToricNerve.cech (Stabilized.q D))
local notation "Dₙ" k:max => Functor.obj (ToricNerve.cech (Stabilized.q D)) (SimplexCategory.mk k)
local notation "a" => ModuleCat.extendRestrictScalarsAdj PB
local notation "φ" => JacksonLog.fibre E
local notation "L₀" => EtaleFrame.L (JacksonLog.frame F)
local notation "cmp" => FramedPresentation.comparison (framed F)
local notation "j₀" => jacksonToTower c F
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "QW" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat W₀) ⋙ DerivedCategory.Q
local notation "N" => Affine.normalize (Affine.finiteCech (Stabilized.T D))
local notation "ι₀" => nonnegativeExtensionIso PB (periodBase_flat p.val c.C c.ε c.roots)
local notation "p₀" => jacksonToTower c F ≫ liftKoszul c F
local notation "q₀" => blockMap c F D ≫ towerCochainMap c b V
open Masullo.ADI.Scholze FixedAssembly
local notation "μ" => (WittVector.teichmuller p.val (Cyclo.ε c) - (1 : WittVector p.val (PreTilt 𝒪[c.C] p.val)))
local notation "e" => ComplexShape.embeddingUpNat
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat W₀)
local notation "CC" => continuousCochains c b V

/-- Integral Jackson edge from the given Taylor frame to the enlarged tower. -/
@[expose] def dividedLeft :
    (periodJackson c F).extend e ⟶ etaObj μ ((K).extend e) :=
  dividedJackson c F ≫ (etaComplex μ).map ((Ext).map (liftKoszul c F))

/-- Integral evaluation of the given period blocks followed by the continuous comparison. -/
@[expose] def dividedRight :
    (PCT).extend e ⟶ etaObj μ ((K).extend e) :=
  dividedBlocks c F D ≫ (etaComplex μ).map ((Ext).map (towerCochainMap c b V))

theorem dividedLeft_realizes :
    IntegralLift.Realizes μ (dividedLeft c F) (HomologicalComplex.extendMap (p₀) e) :=
  (dividedJackson_realizes c F).postNat (liftKoszul c F)

theorem dividedRight_realizes :
    IntegralLift.Realizes μ (dividedRight c F D) (HomologicalComplex.extendMap (q₀) e) :=
  (dividedBlocks_realizes c F D).postNat (towerCochainMap c b V)

theorem divided_jackson :
    (Ext).map ((L).map ((H).map (cmp ≫ (U).eta))) ≫ dividedTotal c F =
      (Ext).map (jacksonFromFlat c F) ≫ dividedLeft c F :=
  (dividedTotal_realizes c F).paste (dividedLeft_realizes c F)
    (fun n => (towerTerms_regular c b V n).1) _ _ (periodTotal_jackson c F)

theorem divided_cech (v₀ : (L).obj N ⟶ PCT)
    (hv : ∀ (n : ℕ) (z : Affine.normalizedTerm (Affine.finiteCech D.T) n),
      ((v₀.f n).hom (((a).unit.app ((N).X n)).hom z)).val = BlockEvaluation.specialize c (Dₙ n) z.val) :
    (Ext).map ((L).map ((H).map (U).iota)) ≫ dividedTotal c F =
      (Ext).map ((L).map D.normalizedInclusion) ≫ (Ext).map v₀ ≫ dividedRight c F D := by
  have hh := (periodTotal_cech c F D v₀ hv).trans
    (Category.assoc ((L).map D.normalizedInclusion) v₀ (q₀)).symm
  erw [← Category.assoc, ← Functor.map_comp]
  exact (dividedTotal_realizes c F).paste (dividedRight_realizes c F D)
    (fun n => (towerTerms_regular c b V n).1) _ _ hh

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
