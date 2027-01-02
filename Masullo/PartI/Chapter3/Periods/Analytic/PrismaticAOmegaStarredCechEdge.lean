module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodExtension
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodTotal

/-!
# Čech edge of the integral comparison

Paper: Complete, I.3.5.3.1, p. 102. On the Čech edge the scalar
extension of the total map factors through the geometric period
blocks and the continuous comparison.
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

open scoped Simplicial
open Masullo.ADII.Hab.TaylorNatural BlockEvaluation FixedCech GlobalComparison
attribute [local instance] nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid labelledBase
variable (D : Stabilized F)
local notation "N" => normalizedCochains (ToricPresentation.cech U)
local notation "hI" => Ideal.span (Set.singleton h)
local notation "PCT" => Functor.obj (periodCochains p c.C c.ε c.roots) (ToricNerve.cech (Stabilized.q D))
local notation "CC" => continuousCochains c b V
local notation "G" => gamma p.val (d + m) 𝒪[Cyclo.C c]
local notation "Hₛ" k:max => (Fin k → G)
local notation "a" => ModuleCat.extendRestrictScalarsAdj PB

local notation "NY" => Affine.normalize (Affine.finiteCech (Stabilized.T D))
local notation "Dₙ" k:max => Functor.obj (ToricNerve.cech (Stabilized.q D)) (SimplexCategory.mk k)

private theorem cechEdge_element
    (v₀ : (L).obj NY ⟶ PCT)
    (hv : ∀ (n : ℕ) (z : Affine.normalizedTerm (Affine.finiteCech D.T) n),
      ((v₀.f n).hom (((a).unit.app ((NY).X n)).hom z)).val = BlockEvaluation.specialize c (Dₙ n) z.val) (n : ℕ) (x : normalizedCoeff (U).cech n) :
    (((L).map D.normalizedInclusion ≫ v₀ ≫ blockMap c F D).f n).hom
      (element PB ((N).X n) x) = (show (CC).X n from ((D₀).ordinary.f n) x) := by
  let y := AdicCompletion.of hI ((N).X n) x
  let z := D.normalizedInclusion.f n y
  have h₀ := ConcreteCategory.congr_hom ((a).unit.naturality (D.normalizedInclusion.f n)) y
  let v := v₀.f n ≫ (blockMap c F D).f n
  refine (congrArg v.hom h₀.symm).trans ?_
  apply ContinuousMap.ext
  intro g
  refine (blockMap_val c F D _ g).trans ?_
  exact (congrArg (sample c F D g) (hv n z)).trans
    (evaluation_val c F D x g)

/-- Equality of the extended maps on the entire Čech edge. -/
theorem periodTotal_cech
    (v₀ : (L).obj NY ⟶ PCT)
    (hv : ∀ (n : ℕ) (z : Affine.normalizedTerm (Affine.finiteCech D.T) n),
      ((v₀.f n).hom (((a).unit.app ((NY).X n)).hom z)).val = BlockEvaluation.specialize c (Dₙ n) z.val) :
    (L).map ((H).map (U).iota) ≫ periodTotal c F =
      (L).map D.normalizedInclusion ≫ v₀ ≫
        (blockMap c F D ≫ towerCochainMap c b V) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply element_ext PB ((U).termwise_h_complete _ (Or.inl rfl) n).surjective
  intro x
  refine (congrArg ((periodTotal c F).f n).hom
    (element_natural PB ((U).iota.f n) x)).trans ?_
  refine (periodTotal_element c F n _).trans ?_
  refine (ConcreteCategory.congr_hom (congrArg (fun f => f.f n) (D₀).towerTotal_iota) x).trans ?_
  exact (congrArg ((towerCochainMap c b V).f n).hom (cechEdge_element c F D v₀ hv n x)).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
